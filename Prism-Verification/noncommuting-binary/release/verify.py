#!/usr/bin/env python3
"""Python 3.10+. Rebuild in a new directory using locked external dependency caches."""
from pathlib import Path
import subprocess,sys,os
if not __debug__:
    raise RuntimeError('Keep Python assertions enabled')
if len(sys.argv) not in (2,3):
    raise SystemExit('Use python3 verify.py NEW_DIRECTORY [PACKAGES_DIRECTORY]')
if len(sys.argv)==3:
    import json
    packages=Path(sys.argv[2]).resolve()
    entries=json.loads(Path('lake-manifest.json').read_text())['packages']
    os.environ['LEAN_PATH']=':'.join(str(packages/p['name']/'.lake/build/lib/lean') for p in entries)
if 'LEAN_PATH' not in os.environ:
    raise SystemExit('Use lake env, or supply the existing packages directory')
root=Path(sys.argv[1]).resolve()
root.mkdir(parents=True,exist_ok=False)
def call(args,name):
    dest=root/name
    print('Running',*args,'->',dest,flush=True)
    with dest.open('w') as f:
        subprocess.run([sys.executable]+[str(a) for a in args],check=True,
            stdout=f,stderr=subprocess.STDOUT)
call(['cache.py'],'cache.log')
actual=subprocess.check_output([sys.executable,'-B','regression/overlap.py'])
if actual!=Path('regression/overlap.txt').read_bytes():
    raise RuntimeError('Exact certificate changed')
print('Exact 58-rule regression reproduced',flush=True)
call(['fresh.py',root/'olean','Commute.Audit','Powers.Audit'],'base.log')
call(['finish.py',root/'olean',root/'base.log'],'audit.log')
print((root/'audit.log').read_text())
