#!/usr/bin/env python3
"""Verify the packaged checksums, source lists and recorded validation results.
This command checks the evidence bundle. Run review.py to compile and replay.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import re

if not __debug__:
    raise SystemExit("Run without Python optimization so the checks are enabled.")

root = Path(__file__).resolve().parents[1]
v = root / "verification"
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def lines(p):
    return p.read_text().splitlines()
def entries(p):
    return [row.split("  ",1) for row in lines(p)]
if (root/"SHA256SUMS").exists():
    for digest, path in entries(root/"SHA256SUMS"):
        assert sha(root/path)==digest, path
subprocess.run([sys.executable, str(root/"scripts/review.py"), "--source-only"],check=True)
for name in ["final","full","replay","examples","examples-replay"]:
    assert (v/(name+".exit")).read_text().strip()=="0", name
for name in ["first","second","final"]:
    assert "SUCCESS" in (v/(name+".log")).read_text(),name
audit=(v/"package-test.log").read_text()
assert "SUCCESS" in audit
for pkg in json.loads((root/"lake-manifest.json").read_text())["packages"]:
    assert pkg["name"]+" "+pkg["rev"] in audit.splitlines(), pkg["name"]
for name,n,src in [("axioms",10,"Audit"),("full-axioms",5,"AuditFull"),("examples-axioms",4,"AuditExamples")]:
    assert "MATCH "+name+".log" in audit.splitlines()
    data=[line for line in lines(v/(name+".log")) if "depends on axioms" in line]
    assert len(data)==n
    names=re.findall(r"^#print axioms (\S+)",(root/(src+".lean")).read_text(),re.M)
    assert names==[line.split("'")[1] for line in data]
    for item in data:
        assert set(item.split("[")[-1].split("]")[0].split(", "))<={"propext","Classical.choice","Quot.sound"},item
replay=(v/"paranoid.log").read_text()
for kernel in ("Lean paranoid","lean4lean","nanoda","con-leche","con-ron","Lean default"):
    assert (kernel+" kernel accepts the solution") in replay,kernel
rows=[json.loads(line) for line in lines(v/"replay.log")]
expected={"default","paranoid","lean4lean","leche","ron","nanoda"}
assert len(rows)==len(expected)
assert {x["name"] for x in rows if x["exit"]==0}==expected
assert "NANODA SUCCESS" in (v/"examples-replay.log").read_text()
assert "Lean default kernel accepts the solution" in (v/"full-default.log").read_text()
assert "checked 62507 declarations" in (v/"full-lean4lean.log").read_text()
for name in ["ron","leche"]:
    assert "accepted 62506 declarations (--verified)" in (v/("full-"+name+".log")).read_text()
for name in ["export","full-export","examples-export"]:
    ds=entries(v/(name+".sha256"))
    assert len(ds)==1
    assert re.fullmatch(r"[0-9a-f]{64}",ds[0][0])
    print("Recorded",ds[0][1],ds[0][0])
print("Evidence checks passed")
