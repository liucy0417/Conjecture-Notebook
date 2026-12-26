"""Independent checks. --full also needs a C++20 compiler and is slower."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,subprocess,os
def call(cwd,*cmd):
    print(' '.join(cmd),flush=True)
    subprocess.run(cmd,cwd=cwd,check=True)
here=Path(__file__).resolve().parent
def py(d,*args): call(d,sys.executable,'-B',*args)
for s in ('verify.py','orbits.py','scoring.py'):
    py(here,s)
release=here.parent
py(release,'-m','unittest','-v','test_counts')
for name in ('witness.json','counterexample.json'):
    py(release,'check.py',name)
if '--full' in sys.argv:
    for name in ('witness.json','counterexample.json'):
        py(release,'audit.py',name)
    py(here,'direct.py')
    with TemporaryDirectory() as d:
        for name in ('class','rigidity'):
            call(here,os.environ.get('CXX','g++'),'-O3','-std=c++20',name+'.cpp','-o',str(Path(d)/name))
        call(here,str(Path(d)/'rigidity'))
        py(here,'classes.py',str(Path(d)/'class'))
print('All requested checks passed.')
