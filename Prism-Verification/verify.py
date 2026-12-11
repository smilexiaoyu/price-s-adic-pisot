#!/usr/bin/env python3
"""Check the published files and recorded outputs. Does not execute a Lean checker."""
import argparse, datetime, json, os, re, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode = True
from rebuild import ROOT, PROJ, NAMES, AUDITS, plan, require, sha, replay_checks

LINUX=ROOT/"linux"
E=LINUX/"evidence"
ORIG="bb4eae9cae3e2f299ea3fb9eb9d2d65d32f083232d8bf9842675eb2fad5e075a"
def entries(file):
    ans={}
    for line in file.read_text().splitlines():
        digest,name=line.split("  ",1)
        require(re.fullmatch("[0-9a-f]{64}",digest) and name not in ans,"Bad manifest entry "+name)
        ans[name]=digest
    return ans

def check_manifest():
    files=entries(ROOT/"SHA256SUMS")
    for name,digest in files.items():
        path=ROOT/name
        require(not path.is_symlink() and path.resolve().is_relative_to(ROOT) and path.is_file(),name)
        require(sha(path)==digest,"Changed file "+name)
    all_files={p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_file()
               and "__pycache__" not in p.parts and p.name!=".DS_Store" and p!=ROOT/"SHA256SUMS"}
    require(all_files==files.keys(),"File set mismatch: "+str(all_files ^ files.keys()))
    print("Bundle manifest matched",len(files),"files",flush=True)
    historical=E/"original-project.sha256"
    require(sha(historical)==ORIG,"Wrong historical manifest")
    old,new=entries(historical),entries(PROJ/"SHA256SUMS")
    require(len(old)==315 and old.keys()==new.keys(),"Original file set")
    require({name for name in old if old[name]!=new[name]}=={"PROVENANCE.md"},"Unexpected change to frozen project files")
    print("Historical manifest comparison: 314 unchanged entries; editorial provenance revision only")
    subprocess.run([sys.executable,str(PROJ/"scripts/check_evidence.py")],cwd=PROJ,check=True)

def audit_build():
    graph=plan()
    require(len(graph)==265,"Source count")
    log=(E/"build.log").read_text()
    require((E/"build.exit").read_text().strip()=="0" and "BUILD PASS seconds=705" in log,"Build status")
    require("No project olean or IR." in log and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in log,"Toolchain")
    ok=set()
    for idx,elapsed,m in re.findall(r"^OK (\d+) (\d+) (\S+)$",log,re.M):
        require(int(idx)==1+len(ok) and m not in ok and m in graph and set(graph[m])<=ok,"Build order "+m)
        ok.add(m)
    require(ok==graph.keys(),"Build incomplete")
    objects=entries(E/"objects.sha256")
    require(set(objects)=={"./"+m+".olean" for m in graph},"Object set")
    locked={p["name"]:p["rev"] for p in json.loads((PROJ/"lake-manifest.json").read_text())["packages"]}
    require(locked==dict(r.split() for r in (E/"deps.lock").read_text().splitlines()) and len(locked)==9,"Locked packages")
    require(sha(E/"external.sha256")==entries(E/"external-list.sha256")["evidence/external.sha256"],"Dependency list")
    cache=entries(E/"external.sha256")
    require(len(cache)==19100 and sum(k.endswith(".olean") for k in cache)==3820,"Cache inventory")
    local_roots={m.split("/")[0] for m in graph}
    require(all(k.startswith("deps/") and k[5:].split("/")[0].split(".")[0] not in local_roots for k in cache),"Unexpected local module in cache")
    n=0
    for name,ref in AUDITS.items():
        audit=LINUX/"logs"/(name+".log")
        require(audit.read_bytes()==(PROJ/"verification"/(ref+".log")).read_bytes(),"Audit mismatch "+name)
        n+=audit.read_text().count(" depends on axioms:")
    require(n==19,"Audit count")
    print("Linux evidence: 265 local modules, 9 dependencies, 3 matching audits, 19 axiom reports")

def audit_replays(exports):
    log=(E/"export.log").read_text()
    require((E/"export.exit").read_text().strip()=="0" and "EXPORT PASS seconds=246" in log,"Export status")
    require(len(entries(E/"checkers.sha256"))==10,"Checker inventory")
    bwrap=(E/"bubblewrap-observation.txt").read_text().splitlines()
    require({"--unshare-all","--ro-bind","--clearenv","--from-export"}<=set(bwrap),"Sandbox sample")
    for name,(module,roots,ref) in NAMES.items():
        filename=name+".ndjson"
        def get(ext):
            return (E/(name+"."+ext)).read_text().strip()
        require("MATCH "+name in log.splitlines() and "leanexport "+module+" -- "+roots in log,"Export log "+name)
        require(get("sha256")== (PROJ/"verification"/(ref+".sha256")).read_text().strip(),"Export mismatch "+name)
        digest=entries(E/(name+".sha256"))[filename]
        require(digest+"  "+filename in log.splitlines(),"Export digest "+name)
        if exports is not None:
            require(sha(exports/filename)==digest,"Raw bytes "+name)
        require(get("exit")=="0","Replay exit "+name)
        accepted=replay_checks(get("stdout")+"\n"+get("stderr"))
        start,end=[datetime.datetime.fromisoformat(get(k)) for k in ("start","end")]
        require(end>start and start.tzinfo and end.tzinfo,"Time "+name)
        before,after=[dict(line.split() for line in get(k).splitlines()) for k in ("before","after")]
        require(before["oom_kill"]==after["oom_kill"],"OOM counter "+name)
        print(name, len(accepted),"acceptances,",int((end-start).total_seconds()),"s,",digest)
    print("Evidence verified. Use rebuild.py for a fresh proof check.")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--exports",type=Path,help="Also hash the raw full, explicit and examples .ndjson files in this external directory.")
    args=ap.parse_args()
    require(__debug__ and sys.version_info>=(3,10),"Use normal Python 3.10+")
    check_manifest()
    audit_build()
    audit_replays(args.exports)
