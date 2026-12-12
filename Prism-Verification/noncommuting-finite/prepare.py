#!/usr/bin/env python3
"""Assemble the verified release over the exact noncommuting-binary baseline."""
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys

if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 prepare.py NEW_OUTPUT_DIRECTORY")
here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
if out.exists() or out == here.parent or here.parent in out.parents:
    raise SystemExit("Choose a new output directory outside the verification tree.")
release = here / "release"
expected = {}
for line in (release / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    p = Path(name)
    if p.is_absolute() or ".." in p.parts or name in expected:
        raise SystemExit("Unsafe or duplicate manifest entry: " + name)
    expected[name] = digest
for p in release.rglob("*"):
    if p.is_symlink():
        raise SystemExit("Unexpected symlink: " + str(p))
    if p.is_file():
        name = p.relative_to(release).as_posix()
        if name != "SHA256SUMS" and name not in expected:
            raise SystemExit("Unexpected overlay file: " + name)

baseline = here.parent / "noncommuting-binary" / "prepare.py"
subprocess.run([sys.executable, str(baseline), str(out)], cwd=baseline.parent, check=True)
for p in sorted(release.rglob("*")):
    if p.is_file():
        dst = out / p.relative_to(release)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, dst)
for name, digest in expected.items():
    if sha256((out / name).read_bytes()).hexdigest() != digest:
        raise SystemExit("Checksum mismatch: " + name)
print(f"Assembled and checked {len(expected)} files")
