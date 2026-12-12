#!/usr/bin/env python3
"""Assemble the exact bounded-powers repro package from this checkout."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re
import sys

HERE = Path(__file__).resolve().parent
RELEASE = HERE / "release"
BASE = HERE.parent / "project"
BASE_DIRS = {"CommonMatrix", "Nonunit", "PaperLib", "Price"}
BASE_FILES = {"LICENSE", "lean-toolchain", "lake-manifest.json"}

def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 prepare.py NEW_DIRECTORY")
    output = Path(sys.argv[1]).resolve()
    if HERE.parent.parent in (output, *output.parents):
        raise SystemExit("Choose a new directory outside this checkout.")
    manifest = (RELEASE / "SHA256SUMS").read_bytes()
    verified = {}
    for line in manifest.decode().splitlines():
        digest, sep, rel = line.partition("  ")
        p = PurePosixPath(rel)
        if not sep or not re.fullmatch(r"[0-9a-f]{64}", digest) or p.is_absolute() or not p.parts or ".." in p.parts or p.as_posix() != rel or p in verified or rel == "SHA256SUMS":
            raise SystemExit(f"Invalid manifest entry: {line}")
        inherited = rel in BASE_FILES or (p.parts[0] in BASE_DIRS and p.suffix == ".lean")
        origin = BASE if inherited else RELEASE
        source = origin.joinpath(*p.parts)
        if not source.is_file() or not source.resolve().is_relative_to(origin.resolve()):
            raise SystemExit(f"Missing or invalid source: {rel}")
        body = source.read_bytes()
        if sha256(body).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch: {rel}")
        verified[p] = body
    if len(verified) != 257:
        raise SystemExit("Expected 257 release entries.")
    output.mkdir(parents=False, exist_ok=False)
    for p, body in verified.items():
        path = output.joinpath(*p.parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(body)
    (output / "SHA256SUMS").write_bytes(manifest)
    print(f"Prepared {len(verified)} verified files in {output}")

if __name__ == "__main__":
    main()
