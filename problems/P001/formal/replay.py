"""Run inside a Lean 4.36.0 / mathlib v4.36.0 environment, e.g. lake env python3 replay.py"""
import os, subprocess, sys, tempfile, shutil
from pathlib import Path
modules = """Scoring ParityBounds Core Counting Graph Budget Inc Pairs Holes
LowBasics LowMarked Low High Attain Shape HighRigid GroupLoss Combined Bounds Optimum Ordinary""".split()
root = Path(__file__).resolve().parent
def run():
    with tempfile.TemporaryDirectory(prefix='p001_') as work:
        dep=[str(Path(p).absolute()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([work]+dep))
        def check(*cmd):
            print(' '.join(cmd),flush=True)
            subprocess.run(cmd,check=True,cwd=work,env=env)
        check('lean','--version')
        for m in modules:
            shutil.copyfile(root/(m+'.lean'),Path(work)/(m+'.lean'))
            check('lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean')
        print('All modules compiled from source.',flush=True)
        if '--fresh' in sys.argv:
            check('leanchecker','--fresh','-v',modules[-1])
            print('Kernel replay passed.',flush=True)
if __name__=='__main__': run()
