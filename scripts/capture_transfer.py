#!/usr/bin/env python3
"""Record numeric and text ordering of public CSV fragments in local SQLite."""
import argparse
from contextlib import closing
import csv
import hashlib
import io
from itertools import groupby
import json
from pathlib import Path
import sqlite3
import sys

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
PUBLIC = {
    44: "8861fdba45a3309c0696c114808ce26bb76f39b2265b7f1e4c5002ba7e9e7d57",
    65: "0783d7eb3793facda99111be8ff7a3ea92b7a1e64ace1a014de3c470683a8c85",
    87: "ec2cbcfe303f68d158a2e643c9ddfcf7fb86582129ee91c509ece9de1e45f938",
}


def public_row(level):
    raw = (EXAMPLES / f"signature{level}.txt").read_bytes()
    if hashlib.sha256(raw).hexdigest() != PUBLIC[level]:
        raise ValueError(f"unexpected source file for level {level}")
    _, label, case, data = raw.split()
    return dict(level=int(label), testId=int(case), hex=data.decode("ascii"))


def transfer(source, width, numeric):
    # CSV has no column types. Keep the textual offset as imported, then
    # execute the two ORDER BY policies on the same values.
    buf = io.StringIO(newline="")
    writer = csv.writer(buf)
    for index, row in enumerate(source):
        raw = bytes.fromhex(row["hex"])
        for base in range(0, len(raw), width):
            writer.writerow((index, row["level"], row["testId"], base, raw[base:base+width].hex()))
    buf.seek(0)
    with closing(sqlite3.connect(":memory:")) as db:
        db.execute("CREATE TABLE fragments (seq INTEGER, level INTEGER, test_id INTEGER, "
                   "base TEXT, octets TEXT)")
        db.executemany("INSERT INTO fragments VALUES (?, ?, ?, ?, ?)", csv.reader(buf))
        order = "CAST(base AS INTEGER)" if numeric else "base"
        cursor = db.execute("SELECT seq, level, test_id, base, octets FROM fragments "
                            "ORDER BY seq, " + order)
        stream = [[dict(level=level, testId=case, offset=int(base), hex=data)
                   for _, level, case, base, data in group]
                  for _, group in groupby(cursor, key=lambda record: record[0])]
    restored = [b"".join(bytes.fromhex(p["hex"]) for p in group) for group in stream]
    original = [bytes.fromhex(row["hex"]) for row in source]
    if (restored == original) != numeric or list(map(len, original)) != list(map(len, restored)):
        raise ValueError("unexpected SQLite transfer outcome")
    return dict(format="public-transfer-v1", source=source, stream=stream)


def capture(out):
    if out.exists() and any(out.iterdir()):
        raise ValueError("expected an empty or absent output directory")
    out.mkdir(parents=True, exist_ok=True)
    source = [public_row(level) for level in PUBLIC]
    for name, rows, width, numeric in (
        ("ordered", source, 512, True),
        ("alternate", source[::-1], 997, True),
        ("lexical", source, 512, False),
    ):
        trace = transfer(rows, width, numeric)
        with (out / f"{name}.json").open("xb") as f:
            f.write((json.dumps(trace, indent=2, sort_keys=True) + "\n").encode("ascii"))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    try:
        capture(args.out)
    except (OSError, ValueError, csv.Error, sqlite3.Error) as e:
        print(e, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
