#!/usr/bin/env python3
"""Python 3.10+. Rebuild from source in a new directory; reuse only locked external caches."""
from pathlib import Path
import subprocess,sys,os,json
from validation import preflight,build_receipt,require
if len(sys.argv) not in (2,3):
    raise SystemExit('Use python3 verify.py NEW_DIRECTORY [LOCKED_PACKAGES_DIRECTORY]')
if len(sys.argv)==3:
    p=Path(sys.argv[2]).resolve()
    entries=json.loads(Path('lake-manifest.json').read_text())['packages']
    os.environ['LEAN_PATH']=':'.join(str(p/e['name']/'.lake/build/lib/lean') for e in entries)
if 'LEAN_PATH' not in os.environ:
    raise SystemExit('Use lake env or supply the existing locked packages directory.')
preflight()
root=Path(sys.argv[1]).resolve()
root.mkdir(parents=True,exist_ok=False)
def call(args,name):
    target=root/name
    print('Running',*args,'->',target,flush=True)
    with target.open('w') as f:
        subprocess.run([sys.executable]+[str(a) for a in args],check=True,
                       stdout=f,stderr=subprocess.STDOUT)
call(['cache.py'],'cache.log')
actual=subprocess.check_output([sys.executable,'-B','regression/matrices.py'])
require(actual==Path('regression/matrices.json').read_bytes(),'Exact regression differs')
print('Exact integer matrix regression reproduced',flush=True)
call(['fresh.py',root/'olean','Higher.Audit','Moving.Audit','Commute.Audit','Powers.Audit'],'clean.log')
result=build_receipt(root/'clean.log',root/'olean')
(root/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS',flush=True)

