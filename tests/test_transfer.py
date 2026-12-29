"""End-to-end public transfer checks, all offline."""
import copy
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "examples" / "transfer"
CASES = {
    "ordered": dict(accepted=True, reason="ok", fragments=22, bytesMatch=True),
    "alternate": dict(accepted=True, reason="ok", fragments=12, bytesMatch=True),
    "lexical": dict(accepted=False, reason="badOffset", fragments=22, bytesMatch=False,
                    row=0, part=1, expected=512, actual=1024),
}


class Transfer(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.tmp = Path(temp.name)

    def run_tool(self, tool, *args, status=0, **kwargs):
        cmd = [sys.executable, "-S", ROOT / "scripts" / tool, *args]
        p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, **kwargs)
        self.assertEqual(p.returncode, status, (p.stdout + p.stderr)[-1000:])
        return p.stderr if status == 2 else p.stdout

    def cli(self, *args, status=0, **kwargs):
        output = self.run_tool("transfer.py", *args, status=status, **kwargs)
        return output if status == 2 else json.loads(output)

    def test_sqlite_recapture_and_restore(self):
        fresh = self.tmp / "fresh"
        self.run_tool("capture_transfer.py", fresh)
        self.assertEqual(sorted(p.stem for p in fresh.iterdir()), sorted(CASES))
        self.run_tool("capture_transfer.py", fresh, status=2)
        for name, case in CASES.items():
            actual = fresh / f"{name}.json"
            self.assertEqual(actual.read_bytes(), (DATA / actual.name).read_bytes())
            dest = self.tmp / f"{name}.txt"
            status = int(not case["accepted"])
            report = self.cli(actual, "--restore", dest, status=status)
            self.assertEqual(report, dict(case, rows=3, groups=3, sourceBytes=10356, observedBytes=10356))
            if status:
                self.assertFalse(dest.exists())
            else:
                order = [87, 65, 44] if name == "alternate" else [44, 65, 87]
                lines = [(DATA.parent / f"signature{lv}.txt").read_bytes() for lv in order]
                self.assertEqual(dest.read_bytes(), b"".join(lines))
                self.cli(actual, "--restore", dest, status=2)
                self.assertEqual(dest.read_bytes(), b"".join(lines))
        good, bad = [json.loads((DATA / f"{n}.json").read_bytes()) for n in ("ordered", "lexical")]
        self.assertEqual(good["source"], bad["source"])
        self.assertEqual([p["offset"] for p in bad["stream"][0]], [0, 1024, 1536, 2048, 512])
        for src, obs in zip(good["stream"], bad["stream"], strict=True):
            self.assertEqual(src, sorted(obs, key=lambda p: p["offset"]))

    def test_proof_binding(self):
        originals, proofs = {}, {}
        for name, case in CASES.items():
            original = originals[name] = DATA / f"{name}.json"
            proof = proofs[name] = self.tmp / f"{name}.lean"
            status = int(not case["accepted"])
            expected = dict(case, rows=3, groups=3, sourceBytes=10356, observedBytes=10356)
            self.assertEqual(self.cli(original, status=status), expected)
            self.assertEqual(self.cli(original, "--write", proof, status=status), expected)
            raw = original.read_bytes()
            generated = proof.read_bytes()
            self.assertIn(hashlib.sha256(raw).hexdigest().encode(), generated)
            moved = self.tmp / f"{name}.json"
            moved.write_bytes(raw)
            self.assertEqual(self.cli(moved, "--verify", proof, status=status), expected)
            moved.write_bytes(raw + b"\n")
            other = self.tmp / f"{name}2.lean"
            self.assertEqual(self.cli(moved, "--write", other, status=status), expected)
            self.assertEqual(self.cli(moved, "--verify", other, status=status), expected)
            self.assertNotEqual(other.read_bytes(), generated)
            for trace, candidate in [(moved, proof), (original, other)]:
                self.assertIn("certificate mismatch", self.cli(trace, "--verify", candidate, status=2))
            marker = self.tmp / "executed"
            for changed in (generated[:-1], generated + f'\n#eval IO.FS.writeFile "{marker}" "bad"\n'.encode()):
                other.write_bytes(changed)
                self.assertIn("certificate mismatch", self.cli(original, "--verify", other, status=2))
                self.assertEqual(other.read_bytes(), changed)
                self.assertFalse(marker.exists())
            self.cli(original, "--write", proof, status=2)
            self.assertEqual(proof.read_bytes(), generated)
        for a, b in itertools.permutations(CASES, 2):
            error = self.cli(originals[a], "--verify", proofs[b], status=2)
            self.assertIn("certificate mismatch", error)

        # An exact proof still requires a working Lean. A stale one fails before invoking Lean.
        env = dict(os.environ, PATH=str(self.tmp))
        error = self.cli(originals["ordered"], "--verify", proofs["ordered"], status=2, env=env)
        self.assertIn("lake", error)
        error = self.cli(originals["ordered"], "--verify", proofs["alternate"], status=2, env=env)
        self.assertIn("certificate mismatch", error)

    def test_typed_edit(self):
        proof = self.tmp / "record.lean"
        self.cli(DATA / "ordered.json", "--write", proof)
        control = (ROOT / "tests/TransferEdit.lean.in").read_bytes()
        # Only this fresh output and the pinned, local test enter Lean.
        replay = subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000",
                                 "-DwarningAsError=true", "--stdin"], cwd=ROOT,
                                input=proof.read_bytes() + control, capture_output=True)
        self.assertEqual(replay.returncode, 0, (replay.stdout + replay.stderr)[-1000:])

    def test_domain_faults(self):
        sample = json.loads((DATA / "ordered.json").read_bytes())
        trial = self.tmp / "trial.json"

        def check(fault, change, same=False):
            with self.subTest(fault=fault):
                record = copy.deepcopy(sample)
                change(record["source"], record["stream"])
                trial.write_text(json.dumps(record))
                report = self.cli(trial, status=1)
                self.assertEqual(report["reason"], fault)
                self.assertEqual(report["bytesMatch"], same)

        def wrong_content(_, groups):
            first, second = groups[0][:2]
            first["hex"], second["hex"] = second["hex"], first["hex"]

        check("content", wrong_content)
        check("emptyBatch", lambda rows, _: rows.clear())
        check("duplicateLabel", lambda rows, _: rows[1].update(testId=1, level=44), True)
        check("wrongLabel", lambda _, groups: groups[1][1].update(testId=1), True)
        check("badOffset", lambda _, groups: groups[0][2].update(offset=512), True)
        check("emptyRow", lambda _, groups: groups[1].clear())
        check("emptyPart", lambda _, groups: groups[0][-1].update(hex=""))
        check("missingRow", lambda _, groups: groups.pop())
        check("extraRow", lambda _, groups: groups.append(groups[0]))
        check("byteCount", lambda _, groups: groups[0][-1].update(hex=groups[0][-1]["hex"][:-2]))

    def test_refragment_and_preserve_zeroes(self):
        trace = json.loads((DATA / "ordered.json").read_bytes())
        row = trace["source"][0]
        data = bytes.fromhex(row["hex"])
        # A public prefix ending in zero and the same prefix one byte shorter
        # have equal little-endian words. The explicit width distinguishes them.
        data = data[:data.rindex(0)+1]
        row.update(hex=data.hex())
        parts = [dict(row, offset=i, hex=data[i:i+1].hex()) for i in range(127)]
        parts.append(dict(row, offset=127, hex=data[127:].hex()))
        trace.update(source=[row], stream=[parts])
        path = self.tmp / "split.json"
        path.write_text(json.dumps(trace))
        self.assertEqual(self.cli(path)["fragments"], 128)
        parts[-1].update(hex=parts[-1]["hex"][:-2])
        path.write_text(json.dumps(trace))
        result = self.cli(path, status=1)
        self.assertEqual((result["reason"], result["expected"], result["actual"]),
                         ("byteCount", len(data), len(data)-1))

    def test_malformed(self):
        raw = (DATA / "ordered.json").read_bytes()
        path = self.tmp / "bad.json"
        proof = self.tmp / "bad.lean"
        for wrong in (b"\xff", b"{}", raw + raw, b"[" * 2000, b" " * (128*1024 + 1),
                      b'{"format":"duplicate",' + raw[1:], b'{"unknown":1,' + raw[1:],
                      raw.replace(b"public-transfer-v1", b"public-transfer-v2"),
                      raw.replace(b'"testId": 1', b'"testId": true', 1),
                      raw.replace(b'"level": 44', b'"level": 45', 1),
                      raw.replace(b'"offset": 0', b'"offset": 0.0', 1),
                      raw.replace(b'"offset": 0', b'"offset": -1', 1),
                      raw.replace(b'"offset": 0', b'"offset": 1000000000', 1),
                      raw.replace(b'"offset": 0', b'"offset": NaN', 1),
                      raw.replace(b'"hex": "', b'"hex": "a', 1),
                      raw.replace(b'"hex": "', b'"hex": "  ', 1),
                      raw.replace(b'"hex": "', b'"hex": "#eval ', 1)):
            path.write_bytes(wrong)
            self.cli(path, "--write", proof, status=2)
            self.assertFalse(proof.exists())
        for key in ("source", "stream", "parts", "observed"):
            trace = json.loads(raw)
            if key in ("source", "stream"):
                trace[key] = [[]] * 17
            elif key == "parts":
                trace["stream"] = [[dict(trace["stream"][0][0], hex="")] * 129]
            else:
                trace["stream"] *= 2
            path.write_text(json.dumps(trace))
            self.cli(path, status=2)


if __name__ == "__main__":
    unittest.main()
