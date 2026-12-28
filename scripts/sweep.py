#!/usr/bin/env python3
"""Check all one-byte edits to three synthetic hints with public ACVP prefixes."""

import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ORACLE = ROOT / "interop/target/release/mldsa-oracle"
CHECKER = ROOT / ".lake/build/bin/sweep"
LEVELS = {"44": ("1", 32, 80, 4), "65": ("31", 48, 55, 6), "87": ("61", 64, 75, 8)}


def csv(data):
    return ",".join(map(str, data))


def bind_prefixes(fixtures, rows):
    """Independently reconstruct each Rust header from the committed input."""
    signatures = [line.split() for line in fixtures.splitlines() if line.startswith("signature ")]
    cursor = 0
    for (level, (case, c, cap, k)), tokens in zip(LEVELS.items(), signatures, strict=True):
        if tokens[:3] != ["signature", level, case]:
            raise ValueError(f"unexpected sample for ML-DSA-{level}")
        wire = bytes.fromhex(tokens[3])
        z = wire[c:-(cap + k)]
        baseline = bytes([7, 7]) + bytes(cap - 2) + bytes([1]) + bytes([2]) * (k - 1)
        header = f"{level} prefix {csv(wire[:c])} {csv(z)} {csv(baseline)}"
        if rows[cursor] != header:
            raise ValueError(f"prefix does not match ACVP sigGen-{case} and expected hint")
        cursor += 1 + cap + k
    if len(rows) != cursor:
        raise ValueError("unexpected sweep size")


def check(rows, error=None):
    result = subprocess.run([CHECKER], input="\n".join(rows) + "\n", capture_output=True,
                            text=True, timeout=90)
    if error is None:
        result.check_returncode()
        return result.stdout
    if result.returncode != 1 or error not in result.stdout + result.stderr:
        raise RuntimeError(f"expected {error!r}, got {result!r}")


def controls(fixtures, rows):
    prefix, first, second = rows[:3]
    try:
        bind_prefixes(fixtures, [prefix.replace("prefix ", "prefix 0,", 1), *rows[1:]])
    except ValueError as err:
        if "does not match ACVP" not in str(err):
            raise
    else:
        raise AssertionError("accepted changed prefix")
    check([prefix, first, first], "expected position 44/1")
    check([prefix, first[:-1]], "incomplete decisions for 44/0")
    check([prefix, first[:-1] + "x"], "invalid decision")
    check([prefix, first[:-1] + "0"], "Rust disagrees at 44/0/255")
    check([prefix, first, second, rows[3][:-1] + "1"], "Rust disagrees at 44/2/255")
    check(rows[:-1], "missing decisions for 87/82")
    check([*rows, first], "unexpected trailing records")


def main():
    fixtures = (ROOT / "tests/acvp.txt").read_text()
    rows = subprocess.check_output([ORACLE, "--sweep"], input=fixtures, text=True,
                                   timeout=180).splitlines()
    bind_prefixes(fixtures, rows)
    output = check(rows)
    print(output, end="")
    if output != (ROOT / "docs/sweep.txt").read_text():
        raise ValueError("review changed sweep counts in docs/sweep.txt")
    controls(fixtures, rows)
    print("Checked all 58,140 edits and eight negative controls.")


if __name__ == "__main__":
    main()
