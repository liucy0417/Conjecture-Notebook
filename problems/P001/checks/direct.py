"""Independent exact incidence maximization over graphs and all 6-point deletion sets. Run from any folder via python3 -B direct.py."""
from itertools import combinations
from math import comb
from collections import Counter
from fractions import Fraction

def masks(n,b):
    return [sum(1<<i for i in cc) for cc in combinations(range(n),b)]

def pairdraw(d,b):
    # Core hits are 6-d, need d-2 outside hits from b exterior points of an index.
    return sum(comb(b,u)*comb(27-b,2-u) for u in range(max(0,d-2),3))

def exhaustive():
    sizes=range(4,17,3)
    inf=10**8
    totals=Counter()
    minima={(s,h):inf for s in sizes for h in ('no_heavy_bonus','sorted_cap')}
    argmins={key:Counter() for key in minima}
    countG=0
    countR=0
    for n in range(7):
        a=6-n
        V=(1<<n)-1
        P=masks(n,2)
        rmax=len(P)
        R=[u for b in (1,2,3,4,5,6) for u in masks(6,b)]
        wt={R0:[pairdraw((p|R0).bit_count(),R0.bit_count()) for p in P] for R0 in R}
        for z in range(1<<rmax):
            countG+=1
            edges=[P[i] for i in range(rmax) if z>>i&1]
            missing=[i for i in range(rmax) if not z>>i&1]
            k=len(missing)
            r=len(edges)
            candidates=[u for u in R if not(u&~V==0 and u.bit_count()<=2 and u not in edges)]
            contrib={u:sum(wt[u][i] for i in missing) for u in candidates}
            countR+=len(candidates)
            x=sum(contrib[u] for u in edges)
            # Independently verify the published estimates and the parity variant
            # against all realizable incidence vectors of a fixed deletion pattern.
            d=[sum(1 for edge in edges if edge>>i&1) for i in range(n)]
            T=sum(di*(n-1-di) for di in d)
            J=min(k*r,(2*r*n*(n-1)-4*r*r)//n) if n else 0
            Je=2*(2*r*k//n) if n else 0
            assert T%2==0 and T<=J and T<=Je
            assert x==50*T+r*k
            assert x<=51*J+r*min(k,6)
            for u,f in contrib.items():
                b=u.bit_count()
                if b==1:assert f==26*k
                if b==2:
                    t=sum((u&P[i]).bit_count()==1 for i in missing)
                    assert t<=(2*n-4 if u in edges else max(0,n-1))
                    assert f==50*t+k and f<=51*t+min(k,6)
                if b==3:assert f<=75*min(k,3)+3*min(k,9) and f<=72*min(k,3)+3*k
                if b==4:assert f<=6*min(k,6)
                if b>=5:assert f==0
            repeat=sorted([contrib[u] for u in edges],reverse=True)
            extra=max(contrib[u] for u in candidates if u not in edges)
            general=max(contrib.values())
            common=max(26*k,75*min(k,3)+3*min(k,9),6*min(k,6))
            U=max(common,51*min(k,max(0,n-1,2*n-4))+min(k,6))
            U0=max(common,51*min(k,max(0,n-1))+min(k,6))
            Upar=max(26*k,50*min(k,max(0,n-1,2*n-4))+k,72*min(k,3)+3*k)
            assert general<=U and extra<=U0 and general<=Upar
            for w in range(a+1):
                g=a+w
                for s in sizes:
                    q=s-1-r-g
                    if q<0:continue
                    totals[s]+=1
                    baseline=(648*a + 24*bool(a) + n*((a-w)*728+416*w)
                              + 416*comb(a-w,2)+1716*(comb(a,2)-comb(a-w,2))
                              + 816*r + 120*(a==6 and w==0))
                    pref=26*k*g+x
                    raw=pref+q*general
                    limited=pref+sum(sorted([extra]*q+repeat,reverse=True)[:q])
                    assert limited<=26*k*g+51*J+r*min(k,6)+min(q,r)*U+max(q-r,0)*U0
                    assert raw<=26*k*g+51*J+r*min(k,6)+q*U
                    assert raw<=26*k*g+50*Je+r*k+q*Upar
                    b1=13*max(0,702*k-raw)
                    b2=13*max(0,702*k-limited)
                    for mode,pen in [('no_heavy_bonus',b1),('sorted_cap',min(2400+b1,b2))]:
                        value=2*baseline+pen
                        key=(s,mode)
                        if value<minima[key]:
                            minima[key]=value
                            argmins[key].clear()
                        if value==minima[key]:
                            argmins[key][a,w,r]+=1
    print('graphs',countG,'admitted non-empty deletion patterns across graphs',countR)
    for key,L in minima.items():
        print('s,mode',key,'lower',Fraction(L,2),'number graph profiles',totals[key[0]],'argmin',dict(argmins[key]))
if __name__=='__main__':exhaustive()
