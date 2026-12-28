#!/usr/bin/env python3
"""Generate the Lean codec expressions from verified, unmodified crate archives."""

import argparse
import difflib
import hashlib
import os
import subprocess
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "MlDsa/Source/Generated.lean"
BIN = ROOT / "lift/target/debug/mldsa-codec-lift"
CARGO_HOME = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
ARCHIVES = [
    ("module-lattice", "0.2.6", "src/encoding.rs",
     "fd2d44726fa99101900dbaee1ee3821fecffe3eac435ac75ffa18be3a538e8aa"),
    ("ml-dsa", "0.1.3", "src/lib.rs",
     "38e28827319205698f363692c269e81a627ed8a4817b0e2e94e26a062c39614f"),
]


def read(name, version, source, digest):
    label = f"{name}-{version}"
    pin = f'name = "{name}"\nversion = "{version}"\n'
    lock = (ROOT / "interop/Cargo.lock").read_text()
    entry = next((e for e in lock.split("[[package]]") if e.strip().startswith(pin)), "")
    if f'checksum = "{digest}"' not in entry:
        raise ValueError(f"{label} does not match the oracle lockfile")
    archives = sorted((CARGO_HOME / "registry/cache").glob(f"*/{label}.crate"))
    for archive in archives:
        if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
            continue
        with tarfile.open(archive) as tar:
            original = tar.extractfile(f"{label}/{source}").read()
            license_text = tar.extractfile(f"{label}/LICENSE-MIT").read()
        return original, license_text
    raise RuntimeError(f"no hash-matching {label}.crate in the Cargo registry cache")


def run(directory, files, reject=None):
    paths = [directory / "encoding.rs", directory / "lib.rs", directory / "hint.rs"]
    for path, contents in zip(paths, files, strict=True):
        path.write_bytes(contents)
    result = subprocess.run([BIN, *paths], capture_output=True, text=True, timeout=30)
    if reject is not None:
        if result.returncode != 1 or reject not in result.stderr or result.stdout:
            raise RuntimeError(f"expected rejection at {reject!r}, got {result.stderr!r}")
        return None
    if result.returncode:
        raise RuntimeError(result.stderr)
    return result.stdout


def check_refinement(generated, failure=None):
    """Compile a fresh definition and the unchanged theorems in one isolated file."""
    proofs = (OUTPUT.parent / "Refinement.lean").read_text()
    proofs = proofs.removeprefix("import MlDsa.Source.Generated\n")
    reflexivity = failure in {"cutOK_eq", "rowOK_eq", "tooLong_eq", "nonzero_eq", "write_eq"}
    if failure:
        # Stop at the guarded theorem. The guard rolls the declaration back,
        # so later proofs must not assume the rejected declaration exists.
        header = f"theorem {failure} "
        if proofs.count(header) != 1:
            raise ValueError(f"ambiguous proof target: {failure}")
        name = proofs.index(header)
        start = proofs.rindex("/--", 0, name) if proofs[:name].rstrip().endswith("-/") else name
        end = proofs.index("\n\n", name)
        mode = "reflexivity" if reflexivity else "unsolved"
        proofs = proofs[:start] + f"#crypto_reject {mode} in\n" + proofs[start:end] + "\n"
    contents = "import CryptoAutomation.Negative\n" + generated + "\n" + proofs
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT,
        input=contents, text=True, capture_output=True, timeout=90
    )
    report = result.stdout + result.stderr
    if result.returncode:
        raise RuntimeError(f"unexpected error checking {failure or 'baseline'}:\n{report}")
    if failure:
        diagnostic = "failed reflexivity" if reflexivity else "unsolved goals"
        if report.count(f"Checked expected failure ({diagnostic}).") != 1:
            raise RuntimeError(f"missing Lean diagnostic for {failure}:\n{report}")
        print(f"Changed source rejected by {failure}.")


def controls(directory, files, expected, proof_tests):
    """A changed operation must be reflected in the terms or rejected."""
    if proof_tests:
        check_refinement(expected)
    for index, before, after, rejection, theorem in [
        (0, b"x |= vj", b"x ^= vj", "bitwise OR", None),
        (0, b"&xb[..byte_step]", b"&xb[..val_step]", "copy_from_slice", None),
        (1, b"z.infinity_norm() >=", b"z.infinity_norm() >", "unsupported codec expression", None),
        (0, b"truncate(x >>", b"truncate(x <<", None, "unpackStep_eq"),
        (0, b"D::USIZE == 12", b"D::USIZE == 13", None, "unpackStep_eq"),
        (1, b"z.infinity_norm() >=", b"z.infinity_norm() ==", None, "norm_iff"),
        (2, b"cuts.windows(2)", b"cuts.windows(3)", "windows", None),
        (2, b"indices[start..end]", b"indices[..end]", "start", None),
        (2, b"h.0[i][j] = true", b"h.0[j][i] = true", "expected", None),
        (2, b"w[0] <= w[1]", b"w[0] < w[1]", None, "cutOK_eq"),
        (2, b"w[0] < w[1]", b"w[0] <= w[1]", None, "rowOK_eq"),
        (2, b"max_cut > indices.len()", b"max_cut >= indices.len()", None, "tooLong_eq"),
        (2, b".unwrap_or(0) > 0", b".unwrap_or(0) >= 0", None, "nonzero_eq"),
        (2, b"h.0[i][j] = true", b"h.0[i][j] = false", None, "write_eq"),
    ]:
        changed = list(files)
        if changed[index].count(before) != 1:
            raise ValueError(f"ambiguous negative control {before!r}")
        changed[index] = changed[index].replace(before, after)
        actual = run(directory, changed, reject=rejection)
        if rejection is None and actual == expected:
            raise ValueError(f"ignored a changed source expression {before!r}")
        if proof_tests and theorem:
            check_refinement(actual, failure=theorem)
    print("Checked fourteen changes to the input Rust syntax.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check drift and source controls")
    parser.add_argument("--proof-tests", action="store_true", help="also check rejected Lean proofs")
    args = parser.parse_args()
    if args.proof_tests and not args.check:
        parser.error("--proof-tests requires --check")
    subprocess.run(["cargo", "fetch", "--locked", "--manifest-path", ROOT / "interop/Cargo.toml"],
                   check=True)
    subprocess.run(["cargo", "build", "--locked", "--manifest-path", ROOT / "lift/Cargo.toml",
                    "--target-dir", ROOT / "lift/target"], check=True)
    files = []
    notices = {}
    for package in ARCHIVES:
        original, license_text = read(*package)
        notices[ROOT / "third_party" / f"{package[0]}-MIT.txt"] = license_text
        files.append(original)
    name, version, _, digest = ARCHIVES[1]
    files.append(read(name, version, "src/hint.rs", digest)[0])
    with tempfile.TemporaryDirectory() as td:
        generated = run(Path(td), files)
        if args.check:
            controls(Path(td), files, generated, args.proof_tests)
    if args.check:
        for path, content in notices.items():
            if path.read_bytes() != content:
                raise ValueError(f"upstream notice differs in {path}")
        old = OUTPUT.read_text()
        if generated != old:
            print("".join(difflib.unified_diff(old.splitlines(True), generated.splitlines(True),
                                               "checked in", "regenerated")))
            raise SystemExit("Lean source model is out of date")
        print("Source expressions and both notices match the locked RustCrypto releases.")
    else:
        for path, content in notices.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        OUTPUT.write_text(generated)
        print(f"Wrote {OUTPUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
