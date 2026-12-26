"""Independent count by the largest shared group. Only stdlib needed."""
from itertools import combinations,permutations
from math import factorial as fac,prod
import json
from pathlib import Path
groups = frozenset(range(4))
links = list(map(frozenset,combinations(range(4),2)))
def subsets(E):
    for bit in range(1<<len(E)):
        yield frozenset(e for i,e in enumerate(E) if (bit>>i)&1)
def all_patterns():
    yield from subsets(links)
    for i in range(4):
        for star in subsets([e for e in links if i in e]):
            yield star | {groups-{i}}
    yield frozenset({groups})
def move(P,perm):
    return frozenset(frozenset(perm[j] for j in e) for e in P)
def key(P):
    return tuple(sorted(''.join('UXYZ'[j] for j in sorted(e)) for e in P))
def weight(P):
    private=[size-sum(i in e for e in P) for i,size in enumerate([7,6,6,6])]
    unused=33-sum(private)-len(P)
    assert min(private)>=0 and unused>=0
    return fac(33)//(fac(unused)*prod(map(fac,private)))
def main():
    perms=[(0,)+p for p in permutations((1,2,3))]
    cases=set(all_patterns())
    for p in cases:
        assert all(sum(e<=s for s in p)<=1 for e in links)
    fixed=[sum(move(p,x)==p for p in cases) for x in perms]
    representatives={min(key(move(p,x)) for x in perms) for p in cases}
    assert len(cases)==97 and sum(fixed)==6*len(representatives)==186
    count=sum(map(weight,cases))
    assert count%6==0
    out={'group_labels_fixed':len(cases),'S3_fixed':fixed,'orbits':len(representatives),
         'red_multisets':count//6,'blue_indexed':count//6*(fac(16)//(fac(3)**3))}
    print(out)
    out['representatives']=sorted(representatives)
    Path(__file__).with_name('orbits.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__': main()
