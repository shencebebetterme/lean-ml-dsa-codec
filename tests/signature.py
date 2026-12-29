"""Reproduce the public fixtures and exercise the exact-byte verifier."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "examples"


class Replay(unittest.TestCase):
    def cli(self, *args, status=0):
        result = subprocess.run([sys.executable, ROOT / "scripts/signature.py", *args],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        return result.stderr if status == 2 else json.loads(result.stdout)

    def test_format_and_binding(self):
        lines = {line.split()[1]: line for line in (ROOT / "tests/acvp.txt").read_bytes().splitlines()
                 if line.startswith(b"signature ")}
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for level, size in [(44, 2420), (65, 3309), (87, 4627)]:
                record = DATA / f"signature{level}.txt"
                self.assertEqual(record.read_bytes(), lines[str(level).encode()] + b"\n")
                proof = folder / f"Example{level}.lean"
                out = self.cli(record, "--write", proof)
                self.assertTrue(out["decoded"])
                self.assertEqual((out["level"], out["bytes"]), (level, size))
            full = DATA / "signature44.txt"
            short = DATA / "truncated.txt"
            self.assertEqual(short.read_bytes(), lines[b"44"][:-2] + b"\n")
            self.assertFalse(self.cli(short, status=1)["decoded"])
            self.assertIn("certificate mismatch", self.cli(full, "--verify", proof, status=2))
            proof = folder / "Example44.lean"
            self.cli(full, "--verify", proof)
            extra = folder / "other.txt"
            extra.write_bytes(full.read_bytes() + b"\n")
            self.assertIn("certificate mismatch", self.cli(extra, "--verify", proof, status=2))
            proof.write_bytes(proof.read_bytes() + b"-- unrelated\n")
            self.assertIn("certificate mismatch", self.cli(full, "--verify", proof, status=2))
            for bad in [b"signature 44 1 A", b"signature 45 0 00", b"signature 44 1 00\n#eval 1",
                        b"keys 44 1 0011", full.read_bytes() * 2]:
                extra.write_bytes(bad)
                self.cli(extra, status=2)


if __name__ == "__main__":
    unittest.main()
