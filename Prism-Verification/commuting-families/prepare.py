#!/usr/bin/env python3
"""Assemble the exact commuting release from the pinned bounded-power release."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys

if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 prepare.py NEW_OUTPUT_DIRECTORY")
here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
if out.exists() or here == out or here in out.parents:
    raise SystemExit("Choose a new output directory outside this package.")
baseline = here.parent / "bounded-powers" / "prepare.py"
subprocess.run([sys.executable, str(baseline), str(out)], cwd=baseline.parent, check=True)
overlay = here / "release"
catalog = (overlay / "SHA256SUMS").read_text().splitlines()
expected = {}
for row in catalog:
    sha, name = row.split("  ", 1)
    p = Path(name)
    if p.is_absolute() or ".." in p.parts or name in expected:
        raise SystemExit("Unsafe or duplicate manifest path: " + name)
    expected[name] = sha
for source in sorted(overlay.rglob("*")):
    if not source.is_file():
        continue
    name = source.relative_to(overlay).as_posix()
    if name != "SHA256SUMS" and name not in expected:
        raise SystemExit("Unexpected overlay file: " + name)
    dest = out / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, dest)
for name, sha in expected.items():
    if hashlib.sha256((out / name).read_bytes()).hexdigest() != sha:
        raise SystemExit("Checksum mismatch: " + name)
print(f"Assembled and checked {len(expected)} files")
