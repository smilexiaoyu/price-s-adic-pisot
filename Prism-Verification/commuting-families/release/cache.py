#!/usr/bin/env python3
"""Check git revisions and print a path-free cache receipt."""
import json, os, subprocess
from pathlib import Path
lock = {e['name']: e['rev'] for e in json.loads(Path("lake-manifest.json").read_text())["packages"]}
seen = {}
for token in os.environ["LEAN_PATH"].split(os.pathsep):
    if not token or "/packages/" not in str(Path(token).resolve()):
        continue
    p = Path(token).resolve()
    root = p.parents[3]
    if p.relative_to(root).as_posix() != ".lake/build/lib/lean":
        raise SystemExit("Expected a package's .lake/build/lib/lean: " + str(p))
    rev = subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
    if lock.get(root.name) != rev:
        raise SystemExit("Unexpected revision of " + root.name)
    if not p.is_dir():
        print("No built library directory for",root.name,"(checking checkout revision only)")
    seen[root.name] = rev
if seen != lock:
    raise SystemExit("Missing git checkouts: " + repr(set(lock)-set(seen)))
for k,v in sorted(seen.items()):
    print(k,v)
print("MATCH",len(seen),"package revisions")
