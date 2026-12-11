#!/usr/bin/env python3
"""Fresh source build. Usage: python3 rebuild.py NEW_DIRECTORY [--paranoid]."""
from __future__ import annotations
import argparse, concurrent.futures as futures, graphlib, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROJ = ROOT / "project"
NAMES = {"full":("Adic.Full","Prism.full Prism.Frame.mass_formula","full-export"),
         "explicit":("Adic","Prism.explicit_real_padic Prism.all_directives Prism.Frame.realPadic Prism.determinant_two Prism.unary_obstruction","export"),
         "examples":("Adic.TwoPrimes","Prism.Frame.infinite_component Prism.TwoPrimes.two_places Prism.TwoPrimes.different Prism.TwoPrimes.all_orders","examples-export")}
AUDITS = {"Audit":"axioms", "AuditFull":"full-axioms", "AuditExamples":"examples-axioms"}

def sha(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1<<20),b""): h.update(chunk)
    return h.hexdigest()

def require(flag,why):
    if not flag: raise SystemExit(why)

def replay_checks(output):
    kernels=("Lean paranoid","lean4lean","nanoda","con-leche","con-ron","Lean default")
    require("sandbox disabled" not in output.lower(),"Sandbox warning detected")
    accepted=re.findall(r"^(.+?) kernel accepts the solution$",output,re.M)
    require(sorted(accepted)==sorted(kernels),"Missing or unexpected acceptances: "+str(accepted))
    seen=re.findall(r"^Uses axioms: (.*)$",output,re.M)
    require(len(seen)==1 and set(seen[0].split(", "))=={"Quot.sound","Classical.choice","propext"},
            "Unexpected or missing replay axioms: "+repr(seen))
    return accepted

def plan():
    raw=subprocess.check_output([sys.executable,str(ROOT/"linux/order.py")],cwd=PROJ)
    require(raw==(ROOT/"linux/dag").read_bytes(),"Local dependency graph differs")
    return {t[0]:t[1:] for t in (r.split() for r in raw.decode().splitlines())}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("new_directory",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    ap.add_argument("--paranoid",action="store_true",help="Run all six bundled checkers using Linux bubblewrap for each export")
    ap.add_argument("--cache",type=Path,help="Existing Lake packages directory with the exact pinned revisions and compiled Mathlib, in place of a download")
    args=ap.parse_args()
    require(__debug__ and args.jobs>=1,"Use normal Python mode and at least one job")
    require(sys.platform.startswith("linux"),"Use Linux for this reproduction")
    if args.paranoid:
        require(shutil.which("bwrap"),"bubblewrap is needed for sandboxed replay")
    subprocess.run([sys.executable,str(ROOT/"verify.py")],check=True)
    graph=plan()
    base=args.new_directory.resolve()
    require(not base.is_relative_to(ROOT),"Choose a path outside the bundle")
    base.mkdir(parents=True,exist_ok=False)
    src=base/"src"
    shutil.copytree(PROJ,src,ignore=shutil.ignore_patterns(".lake","__pycache__","*.olean","*.ir"))
    out=base/"objects"; logs=base/"logs"
    out.mkdir(); logs.mkdir()
    env={k:v for k,v in os.environ.items() if k not in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_TOOLCHAIN","ELAN_TOOLCHAIN","LAKE_PACKAGES_DIR","LEAN_OPTIONS","COMPARATOR_BWRAP","MATHLIB_USE_LAKE_CACHE")}
    env["LEAN_NUM_THREADS"]="2"
    if args.paranoid:
        env["COMPARATOR_BWRAP"]=str(Path(shutil.which("bwrap")).resolve())
    def run(*command,**kw):
        return subprocess.run(command,cwd=src,env=env,check=True,**kw)
    def output(*command):
        return run(*command,stdout=subprocess.PIPE,text=True).stdout.strip()
    prefix=Path(output("lean","--print-prefix"))
    env["PATH"]=str(prefix/"bin")+os.pathsep+env["PATH"]
    ver=output("lean","--version")
    require("4.36.0" in ver and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in ver,ver)
    print(ver,flush=True)
    if not args.cache:
        imports=set()
        for name in graph:
            imports.update(re.findall(r"^(?:public )?(?:meta )?import\s+(?:all )?(Mathlib\.[A-Za-z0-9_.]+)",(src/(name+".lean")).read_text(),re.M))
        run("lake","exe","cache","get",*sorted(imports))
        packages=src/".lake/packages"
    else: packages=args.cache.resolve()
    require(sha(src/"lake-manifest.json")==sha(PROJ/"lake-manifest.json"),"Lockfile changed")
    roots=[]
    for p in json.loads((PROJ/"lake-manifest.json").read_text())["packages"]:
        folder=packages/p["name"]
        require(output("git","-C",str(folder),"rev-parse","HEAD")==p["rev"],"Wrong revision for "+p["name"])
        lib=folder/".lake/build/lib/lean"
        if lib.is_dir(): roots.append(lib)
    for lib in roots:
        for top in {m.split('/')[0] for m in graph}:
            require(not (lib/top).exists() and not (lib/(top+".olean")).exists(),"Local module present in external cache")
    # Direct Lean invocation from an empty local object tree. Only manifest dependencies are visible.
    env["LEAN_PATH"]=os.pathsep.join(map(str,[out]+roots))
    priority={m:i for i,m in enumerate(graph)}
    def compile_file(name):
        target=out/(name+".olean")
        target.parent.mkdir(exist_ok=True,parents=True)
        opts=["-DwarningAsError=true"] if name.startswith(("Adic","Audit")) else []
        with (logs/(name.replace('/','.')+".log")).open("wb") as f:
            run("lean","-j2",*opts,"-o",str(target),name+".lean",stdout=f,stderr=subprocess.STDOUT)
        require(target.is_file(),f"Missing object {name}")
    dag=graphlib.TopologicalSorter(graph)
    dag.prepare()
    todo=[]; active={}; n=0
    with futures.ThreadPoolExecutor(args.jobs) as pool:
        while dag.is_active():
            todo.extend(dag.get_ready())
            todo.sort(key=priority.get,reverse=True)
            while todo and len(active)<args.jobs:
                m=todo.pop()
                active[pool.submit(compile_file,m)]=m
            done,_=futures.wait(active,return_when=futures.FIRST_COMPLETED)
            for job in done:
                job.result()
                m=active.pop(job)
                dag.done(m); n+=1
                print(f"OK {n}/265 {m}",flush=True)
    require(n==265,"Incomplete source build")
    for m,r in AUDITS.items():
        require((logs/(m+".log")).read_bytes()==(PROJ/"verification"/(r+".log")).read_bytes(),"Audit mismatch: "+m)
        print("AUDIT MATCH",m,flush=True)
    for name,(module,roots,ref) in NAMES.items():
        f=base/(name+".ndjson")
        with f.open("wb") as w: run("leanexport",module,"--",*roots.split(),stdout=w)
        digest=sha(f)
        expected=(PROJ/"verification"/(ref+".sha256")).read_text().split()[0]
        print("EXPORT",name,digest,flush=True)
        require(digest==expected,"Export bytes differ. Preserve both files for comparison.")
        if args.paranoid:
            with (logs/(name+".replay.log")).open("wb") as w:
                check_env=env.copy()
                check_env.pop("LEAN_PATH",None)
                subprocess.run([str(prefix/"bin/lake"),"check","--paranoid","--json","--from-export="+str(f)],
                               cwd=base,env=check_env,check=True,stdout=w,stderr=subprocess.STDOUT)
            require(sha(f)==digest,"Export changed")
            replay_checks((logs/(name+".replay.log")).read_text())
            print("REPLAY PASS",name,flush=True)
    print("Source build and byte comparisons passed.",flush=True)
if __name__=="__main__": main()
