#!/usr/bin/env python3
"""Assemble the checked noncommuting binary release on the pinned PR #6 layout."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys

if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 prepare.py NEW_OUTPUT_DIRECTORY")
here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
if out.exists() or here.parent == out or here.parent in out.parents:
    raise SystemExit("Choose a new output directory outside the verification tree.")

overlay = here / "release"
catalog = overlay / "SHA256SUMS"
expected = {}
for line in catalog.read_text().splitlines():
    sha, name = line.split("  ", 1)
    path = Path(name)
    if path.is_absolute() or ".." in path.parts or name in expected:
        raise SystemExit("Unsafe or duplicate manifest entry: " + name)
    expected[name] = sha

baseline = here.parent / "commuting-families" / "prepare.py"
subprocess.run([sys.executable, str(baseline), str(out)], cwd=baseline.parent, check=True)

for source in sorted(overlay.rglob("*")):
    if source.is_symlink():
        raise SystemExit("Unexpected symlink: " + str(source))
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
