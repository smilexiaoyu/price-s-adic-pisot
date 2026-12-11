#!/usr/bin/env python3
"""Rebuild or inspect this release from its root. Python 3.10 or later."""
import argparse
from pathlib import Path
import hashlib
import graphlib
import json
import os
import re
import subprocess

if not __debug__:
    raise SystemExit("Run without Python optimization so the checks are enabled.")

root = Path(__file__).resolve().parents[1]
os.chdir(root)
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--source-only", action="store_true")
p.add_argument("--paranoid", action="store_true", help="use Lake's external kernels")
args = p.parse_args()
files = {}
for part in ["prior", "adic", "full", "examples"]:
    for line in (root / "verification" / (part + ".sha256")).read_text().splitlines():
        val, name = line.split("  ", 1)
        assert name not in files and not Path(name).is_absolute() and ".." not in Path(name).parts
        assert hashlib.sha256(Path(name).read_bytes()).hexdigest() == val, name
        files[name] = val
mods = {path[:-5].replace("/", "."):path for path in files if path.endswith(".lean")}
dag = graphlib.TopologicalSorter()
for m, path in mods.items():
    src = Path(path).read_text()
    for pat in (r"(?m)^\s*(?:axiom|unsafe|opaque|partial def)\s",r"\b(?:sorry|admit|native_decide)\b"):
        assert not re.search(pat, src),path
    deps = re.findall(r"^(?:public )?(?:meta )?import\s+(?:all )?([A-Za-z0-9_.]+)", src, re.M)
    assert all(dep in mods or dep.startswith("Mathlib.") for dep in deps), (m,deps)
    dag.add(m, *(dep for dep in deps if dep in mods))
assert len(tuple(dag.static_order())) == len(mods)
manifest = json.loads(Path("lake-manifest.json").read_text())
assert next(x for x in manifest["packages"] if x["name"] == "mathlib")["rev"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
print("Verified",len(mods),"Lean source hashes and acyclic local imports")
if args.source_only:
    raise SystemExit
def run(*cmd, **options):
    print("+", *cmd, flush=True)
    return subprocess.run(cmd,check=True,**options)
ver=run("lean","--version",capture_output=True,text=True).stdout
assert "4.36.0" in ver,ver
print(ver.strip())
run("lake","build","Adic","Adic.Full","Adic.TwoPrimes")
log=run("lake","env","lean","-DwarningAsError=true","Audit.lean",capture_output=True,text=True).stdout
extra=run("lake","env","lean","-DwarningAsError=true","AuditFull.lean",capture_output=True,text=True).stdout
log += "\n" + extra
log += "\n" + run("lake","env","lean","-DwarningAsError=true","AuditExamples.lean",capture_output=True,text=True).stdout
out = Path(".lake") / "audit"
out.mkdir(parents=True,exist_ok=True)
(out/"axioms.log").write_text(log)
lines = [s for s in log.splitlines() if "depends on axioms" in s]
assert len(lines)==19, lines
for s in lines:
    assert set(s.split("[")[-1].split("]")[0].split(", "))<={"propext","Classical.choice","Quot.sound"},s
    print(s)
if args.paranoid:
    names = ["Prism.explicit_real_padic", "Prism.all_directives", "Prism.Frame.realPadic",
             "Prism.determinant_two", "Prism.unary_obstruction"]
    target=out/"explicit.ndjson"
    with target.open("wb") as f:
        run("lake","env","leanexport","Adic","--",*names,stdout=f)
    with target.open("rb") as reader:
        digest=hashlib.sha256()
        for block in iter(lambda: reader.read(1<<20), b""):
            digest.update(block)
        print("Export SHA256",digest.hexdigest())
    run("lake","check","--paranoid","--json","--from-export="+str(target.resolve()))
    full=out/"full.ndjson"
    with full.open("wb") as f:
        run("lake","env","leanexport","Adic.Full","--","Prism.full","Prism.Frame.mass_formula",stdout=f)
    run("lake","check","--paranoid","--json","--from-export="+str(full.resolve()))
