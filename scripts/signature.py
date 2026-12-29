#!/usr/bin/env python3
"""Recheck the codec on one public ACVP-format signature record."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def lean(source):
    p = subprocess.run(["lake", "env", "lean", "-s64000", "-DwarningAsError=true", "--stdin"],
                       input=source, capture_output=True, cwd=ROOT, text=True,
                       env=dict(os.environ, LEAN_NUM_THREADS="4"))
    if p.returncode:
        raise ValueError("Lean error: " + (p.stdout + p.stderr)[-1400:])
    return p.stdout.strip()


def render(raw):
    match = re.fullmatch(rb"signature (44|65|87) ([1-9][0-9]{0,8}) ((?:[A-Fa-f0-9]{2}){1,4628})\s*", raw)
    if not match:
        raise ValueError("expected one signature LEVEL TEST_ID HEX line (1 to 4628 bytes)")
    level, case, data = match.groups()
    wire = bytes.fromhex(data.decode("ascii"))
    chunks = [list(wire[i:i+64]) for i in range(0, len(wire), 64)]
    header = f"""import MlDsa
-- input-sha256 {hashlib.sha256(raw).hexdigest()}
namespace Recorded
open MlDsa
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def level : Level := .dsa{int(level)}
def wire : Bytes := List.flatten {chunks}
"""
    # Evaluation selects the branch. The kernel independently proves that verdict.
    answer = lean(header + "#eval (Rust.decode level wire).isSome\nend Recorded\n")
    if answer not in ("true", "false"):
        raise ValueError("unexpected evaluator response")
    proof = header + f"""theorem verdict : (Rust.decode level wire).isSome = {answer} := by decide +kernel
"""
    if answer == "true":
        proof += """theorem result : ∃ fields, Rust.decode level wire = some fields ∧
    Rust.encode level fields = wire := by
  obtain ⟨fields, h⟩ := Option.isSome_iff_exists.mp verdict
  exact ⟨fields, h, Rust.canonical level h⟩
"""
    else:
        proof += """theorem result :
    ¬ ∃ sig, level.rustSignature.valid sig ∧ level.rustSignature.encode sig = wire := by
  rw [← Codec.rejects_iff]
  simpa [Rust.decode_exact] using verdict
"""
    proof += "end Recorded\n"
    return proof.encode(), dict(level=int(level), case=int(case), bytes=len(wire),
                                decoded=answer == "true")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("record", type=Path)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--write", type=Path)
    group.add_argument("--verify", type=Path)
    args = cli.parse_args()
    try:
        raw = args.record.read_bytes()
        if len(raw) > 16384:
            raise ValueError("record exceeds 16 KiB")
        source, result = render(raw)
        if args.verify and args.verify.read_bytes() != source:
            raise ValueError("certificate mismatch")
        lean(source.decode())
        if args.write:
            with args.write.open("xb") as output:
                output.write(source)
        print(json.dumps(result, sort_keys=True))
        return int(not result["decoded"])
    except (OSError, ValueError) as e:
        print(e, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
