#!/usr/bin/env python3
"""Check an observed transfer of opaque public records and replay its Lean proof."""
import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MAX_FILE = 128 * 1024
MAX_BYTES = 16 * 1024
MAX_ROWS = 16
MAX_PARTS = 128


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON field")
    return obj


def reject_number(_):
    raise ValueError("expected unsigned integer")


def number(text):
    if not text.isdigit() or len(text) > 9:
        raise ValueError("expected 1 to 9 decimal digits")
    return int(text)


def fields(obj, expected):
    if type(obj) is not dict or obj.keys() != expected:
        raise ValueError("expected exactly " + ", ".join(sorted(expected)))


def array(value, bound):
    if type(value) is not list or len(value) > bound:
        raise ValueError(f"expected array of at most {bound} entries")
    return value


@dataclass(frozen=True)
class Entry:
    label: tuple[int, int]
    data: bytes
    offset: int | None

    def lean(self):
        # Only validated numbers and hex regenerated from bytes enter the proof.
        level, case = self.label
        base = "" if self.offset is None else f"{self.offset}, "
        word = self.data[::-1].hex() or "0"
        return (f"⟨⟨{level}, {case}⟩, {base}"
                f"⟨{len(self.data)}, 0x{word}, by decide +kernel⟩⟩")


def entry(obj, part=False):
    fields(obj, {"level", "testId", "hex"} | ({"offset"} if part else set()))
    level, case, data = obj["level"], obj["testId"], obj["hex"]
    if type(level) is not int or level not in (44, 65, 87) or type(case) is not int or case < 1:
        raise ValueError("invalid public record label")
    if part and type(obj["offset"]) is not int:
        raise ValueError("invalid fragment offset")
    if type(data) is not str or len(data) % 2 or not re.fullmatch("[0-9a-fA-F]*", data):
        raise ValueError("expected complete hexadecimal bytes without spaces")
    return Entry((level, case), bytes.fromhex(data), obj.get("offset"))


def parse(raw):
    if len(raw) > MAX_FILE:
        raise ValueError("record exceeds 128 KiB")
    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_int=number,
                     parse_float=reject_number, parse_constant=reject_number)
    fields(obj, {"format", "source", "stream"})
    if obj["format"] != "public-transfer-v1":
        raise ValueError("unsupported format")
    source = [entry(r) for r in array(obj["source"], MAX_ROWS)]
    stream = [[entry(p, part=True) for p in array(ps, MAX_PARTS)]
              for ps in array(obj["stream"], MAX_ROWS)]
    if sum(map(len, stream)) > MAX_PARTS:
        raise ValueError("more than 128 fragments")
    if (sum(len(r.data) for r in source) > MAX_BYTES
            or sum(len(p.data) for ps in stream for p in ps) > MAX_BYTES):
        raise ValueError("more than 16 KiB of source or observed data")
    return source, stream


def diagnose(source, stream):
    # Python chooses the proof statement. The Lean kernel checks the exact
    # verdict and coordinates, including on a failed transfer.
    if not source:
        return "emptyBatch", {}
    if len({r.label for r in source}) != len(source):
        return "duplicateLabel", {}
    for i, (r, parts) in enumerate(zip(source, stream)):
        if not parts:
            return "emptyRow", dict(row=i)
        base = 0
        for j, p in enumerate(parts):
            if p.label != r.label:
                return "wrongLabel", dict(row=i, part=j)
            if p.offset != base:
                return "badOffset", dict(row=i, part=j, expected=base, actual=p.offset)
            if not p.data:
                return "emptyPart", dict(row=i, part=j)
            base += len(p.data)
        if base != len(r.data):
            return "byteCount", dict(row=i, expected=len(r.data), actual=base)
        if b"".join(p.data for p in parts) != r.data:
            return "content", dict(row=i)
    if len(source) != len(stream):
        if len(source) > len(stream):
            return "missingRow", dict(row=len(stream))
        return "extraRow", dict(row=len(source))
    return "ok", {}


def render(raw):
    source, stream = parse(raw)
    reason, detail = diagnose(source, stream)
    original = [row.data for row in source]
    restored = [b"".join(p.data for p in group) for group in stream]
    counts = dict(rows=len(source), groups=len(stream), fragments=sum(map(len, stream)),
                  sourceBytes=sum(map(len, original)), observedBytes=sum(map(len, restored)),
                  bytesMatch=original == restored)
    stats = ", ".join(str(n).lower() for n in counts.values())
    rows = ",\n  ".join(r.lean() for r in source)
    groups = ",\n  ".join("[" + ",\n   ".join(p.lean() for p in group) + "]" for group in stream)
    proof = f"""import MlDsa.Transfer
-- input-sha256 {hashlib.sha256(raw).hexdigest()}
namespace TransferReplay
open MlDsa.Transfer
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def sample : Batch := ⟨
  [{rows}],
  [{groups}]⟩

theorem observed : counts sample = ⟨{stats}⟩ := by decide +kernel
"""
    if reason == "ok":
        proof += """theorem checked : inspect sample = none := by decide +kernel
theorem result : Lossless sample := MlDsa.Transfer.sound checked
"""
    else:
        fault = " ".join(["." + reason, *map(str, detail.values())])
        proof += f"""theorem rejected : inspect sample = some ({fault}) := by decide +kernel
theorem refusal : ¬Lossless sample := MlDsa.Transfer.refused rejected
"""
        if not counts["bytesMatch"]:
            proof += """theorem changedBytes :
    sample.stream.map payload ≠ sample.source.map (·.data.bytes) :=
  MlDsa.Transfer.bytes_differ (congrArg Counts.bytesMatch observed)
"""
    proof += "end TransferReplay\n"
    verdict = dict(accepted=reason == "ok", reason=reason, **detail, **counts)
    return proof.encode("utf-8"), verdict, stream


def restore(stream, path):
    # Use only the received groups. Never repair the output from source data.
    with path.open("xb") as out:
        for parts in stream:
            level, case = parts[0].label
            out.write(f"signature {level} {case} ".encode("ascii"))
            for part in parts:
                out.write(part.data.hex().upper().encode("ascii"))
            out.write(b"\n")


def replay(proof):
    result = subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000",
                             "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT, input=proof, capture_output=True, timeout=180,
                            env=dict(os.environ, LEAN_NUM_THREADS="4"))
    if result.returncode:
        output = (result.stdout + result.stderr)[-1200:].decode(errors="replace")
        raise ValueError("Lean error: " + output)


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("record", type=Path)
    action = cli.add_mutually_exclusive_group()
    action.add_argument("--write", type=Path, help="issue a fresh certificate, including refusals")
    action.add_argument("--verify", type=Path, help="compare and replay a regenerated certificate")
    action.add_argument("--restore", type=Path, help="write accepted groups as public signature lines")
    args = cli.parse_args()
    try:
        with args.record.open("rb") as f:
            proof, verdict, stream = render(f.read(MAX_FILE + 1))
        if args.verify:
            with args.verify.open("rb") as f:
                if f.read(len(proof) + 1) != proof:
                    raise ValueError("certificate mismatch")
        replay(proof)
        if args.write:
            with args.write.open("xb") as f:
                f.write(proof)
        if args.restore and verdict["accepted"]:
            restore(stream, args.restore)
        print(json.dumps(verdict, sort_keys=True))
        return int(not verdict["accepted"])
    except (OSError, ValueError, RecursionError, subprocess.TimeoutExpired) as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
