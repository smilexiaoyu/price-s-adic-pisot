#!/usr/bin/env python3
"""Run under lake env from the root of this project. Python 3.9+."""
from pathlib import Path
import subprocess,sys,os,hashlib
if not __debug__:
    raise RuntimeError('Do not use python -O')
if len(sys.argv)!=2:
    raise SystemExit('Use lake env python3 verify.py NEW_DIRECTORY')
if 'LEAN_PATH' not in os.environ:
    raise SystemExit('Run under lake env')
root=Path(sys.argv[1]).resolve()
root.mkdir(parents=True,exist_ok=False)
out=root/'olean'
log=root/'base.log'
def call(args,dest):
    print('Running',*args,'->',dest,flush=True)
    with dest.open('w') as f:
        subprocess.run([sys.executable]+[str(a) for a in args],check=True,
            stdout=f,stderr=subprocess.STDOUT)
b=subprocess.check_output([sys.executable,'regression/overlap.py'])
if b!=Path('regression/overlap.txt').read_bytes():
    raise RuntimeError('Numerical certificate changed')
print('Exact overlap regression reproduced')
call(['fresh.py',out,'Nonunit.Directive'],log)
call(['finish.py',out,log],root/'audit.log')
print((root/'audit.log').read_text())
