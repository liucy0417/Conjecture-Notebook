"""Standalone shorter arithmetic proof variant. Run with python3 -B verify.py."""
from math import comb
from fractions import Fraction
def C(n):return comb(n,2)
def marked(v,s):
    return min(16*(351-C(v))+13*max(0,C(x)-6*(s-2))+4*C(v-x) for x in range(v+1))
def single(s,a,w,r):
    n=6-a
    k=C(n)-r
    g=a+w
    q=s-1-g-r
    J=2*(2*r*k//n) if n else 0
    M=max(26*k,50*min(k,max(0,n-1,2*n-4))+k,72*min(k,3)+3*k)
    I=26*k*g+50*J+r*k+q*M
    fixed=(648*a+24*bool(a)+n*((a-w)*728+w*416)+416*C(a-w)+1716*(C(a)-C(a-w))+816*r+120*(a==6 and not w))
    return fixed+Fraction(13*max(0,702*k-I),2)
def double(s,a):
    d=min(816,marked(27,s),364 if s>=10 else 10000)
    return 3912+216*a+8*bool(a)+C(6-a)*d+416*a*(6-a)+1716*C(a)
if __name__=='__main__':
    assert marked(26,16)==728
    for h in range(5):
        s=16-3*h
        vals=sorted((single(s,a,w,r),a,w,r) for a in range(7) for w in range(a+1) for r in range(C(6-a)+1) if a+w+r<s)
        d=min(double(s,a) for a in range(7))
        m=vals[0][0]
        cap=86848*h+s*(92064-min(m,d))//3
        print(s,len(vals),'single',m,'double',d,'cap',cap,'best/next',vals[:2])
        assert cap<=451392 and (cap==451392)==(s==7)
        if s==7:assert vals[0]==(10272,6,0,0) and vals[1][0]>10272
    assert 5*86848+7873<451392
