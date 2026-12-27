#!/usr/bin/env python3
"""Negative controls for the differential checker using only public fixtures."""

import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ORACLE = ROOT / "interop/target/release/mldsa-oracle"
CHECKER = ROOT / ".lake/build/bin/compare"


def reject(lines, diagnostic):
    result = subprocess.run(
        [CHECKER], input="\n".join(lines) + "\n", text=True, capture_output=True, timeout=45
    )
    output = result.stdout + result.stderr
    if result.returncode != 1 or diagnostic not in output:
        raise RuntimeError(f"expected rejection at {diagnostic!r}, got {result.returncode}: {output}")
    print(f"Rejected at {diagnostic}")


def main():
    data = (ROOT / "tests/acvp.txt").read_text()
    lines = subprocess.check_output([ORACLE], input=data, text=True, timeout=45).splitlines()
    pk, sk, w1 = lines[:3]
    reject([pk], "missing 44/keyGen-1/sk")
    # Same number of records, one repeated label in place of another.
    reject([pk, sk, w1, pk] + lines[4:], "unexpected or repeated 44/keyGen-1/pk")
    reject([pk.replace("keyGen-1 ", "keyGen-2 ")], "unexpected or repeated 44/keyGen-2/pk")
    reject([pk.rsplit(" ", 1)[0] + " reject"], "wrong outcome for 44/keyGen-1/pk")
    reject(["44 short sig 256 reject"], "wire contains a non-byte")
    for row, kind, index in [(pk, "pk", 32), (sk, "sk", 128), (w1, "w1", 17)]:
        header, values = row.rsplit(" ", 1)
        fields = values.split(",")
        fields[index] = str(int(fields[index]) + 1)
        reject([header + " " + ",".join(fields)], f"44 keyGen-1/{kind} coefficient[{index}]")
    sig = next(row for row in lines if row.startswith("44 sigGen-1 sig "))
    fields = sig.split()
    fields[3] = fields[3].rsplit(",", 1)[0]
    reject([" ".join(fields)], "44 sigGen-1/sig unexpectedly rejected")


if __name__ == "__main__":
    main()
