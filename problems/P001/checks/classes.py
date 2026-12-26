from math import factorial as fact, prod
import itertools as it
from collections import Counter
import subprocess,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import check
shared=[tuple(m) for n in (2,3,4) for m in it.combinations(range(4),n)]
def valid(p):
    return all(n==1 for n in Counter(pair for m in p for pair in it.combinations(m,2)).values())
def canonical(p):
    return min(tuple(sorted(tuple(sorted(perm[v] for v in m)) for m in p))
               for perm in it.permutations(range(4)) if perm[0]==0)
patterns=[p for n in range(7) for p in it.combinations(shared,n) if valid(p)]
assert len(patterns)==97 and len(set(canonical(p) for p in patterns))==31
print(len(patterns),len(set(canonical(p) for p in patterns)),Counter(max(map(len,p),default=2) for p in patterns),flush=True)
def representative(p):
    sets=[[] for _ in range(4)]
    for i,m in enumerate(p,1):
        for j in m: sets[j].append(i)
    count=len(p);denom=1
    for s,size in zip(sets,(7,6,6,6)):
        d=size-len(s); denom*=fact(d)
        s.extend(range(count+1,count+d+1));count+=d
    denom*=fact(33-count)
    rows=[list(row) for row in it.combinations(sets[0],6)]+[s[:] for s in sets[1:] for _ in range(3)]
    return rows,fact(33)//denom
cases=[representative(p) for p in patterns]
count=sum(c for x,c in cases)
print('number unindexed (ground set labelled)',count//6,'indexed',count//6*(fact(16)//216),flush=True)
data = "\n".join(" ".join(str(sum(1<<(i-1) for i in row)) for row in rows) for rows,_ in cases)+"\n"
subprocess.run([sys.argv[1]],input=data,text=True,check=True)

for rows,_ in cases:
    score,hist=check.evaluate(rows)
    assert score==451392 and hist==Counter({0:1079356,16:28212})
print("Python scorer agrees on every pattern",flush=True)
