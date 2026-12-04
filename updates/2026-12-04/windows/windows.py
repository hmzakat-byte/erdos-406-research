"""Finite certificate for forbidden patterns across separated scales."""
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache
import sys
if not __debug__: raise RuntimeError('enable assertions')
K=140
M=3**K
U=(pow(-2,M,3*M*M)-1)//(3*M)
def errors(hs):
    gaps=[b-a for a,b in zip(hs,hs[1:])]
    L=[(3**d-1)//2 for d in gaps]
    # If six open intervals have a common point in (-1/2,1/2),
    # their closures contain the maximum of the left endpoints.
    radii=[Fraction(3**h+1,2*3**h) for h in hs[:-1]]
    cuts={Fraction(-1,2)}
    for f,r in zip(L,radii):
        for k in range(-f,f+1):
            x=(k-r)/f
            if -Fraction(1,2)<x<Fraction(1,2):cuts.add(x)
    for x in cuts:
        # Take the right-hand limit, avoiding spurious zero-length intersections.
        choices=[range((f*x-r)//1+1,(f*x+r)//1+1) for f,r in zip(L,radii)]
        for es in product(*choices):
            total=0
            v=[]
            for h,e in zip(hs,es):
                total+=3**h*e
                v.append(total)
            yield tuple(v)
def solve(c,hs,cap=1500000):
    assert hs[0]==0
    P=[3**h-1 for h in hs[1:]]
    Q=[9**h-1 for h in hs[1:]]
    D=c*U%M
    E=(D*D*pow(2,-1,M))%M
    @lru_cache(40000)
    def advance(v,e,w):
        pos=neg=False
        out=[]
        for a,b,f in zip(v,P,Q):
            q,t=divmod(a+b*w+f*e+1,3)
            if t==2: pos=True
            if t==0: neg=True
            if pos and neg:return None
            out.append(q)
        return tuple(out)
    rows=[(0,(0,)*len(P),set(errors(hs)))]
    for i in range(K):
        p=3**i
        new=[]
        for a,low,high in rows:
            for A in ((a,a+p) if i else (1,)):
                nxt=advance(low,0,(D*A//p)%3)
                if nxt is None: continue
                e=(E*A//p)%3
                options={advance(v,e,w) for v in high for w in range(3)}
                options.discard(None)
                if options:new.append((A,nxt,options))
        if not new:return i+1
        if sum(len(t) for a,v,t in new)>cap:return 0
        rows=new
    return 0
def patterns(n):
    for m in range(7,n+1):
        for mid in combinations(range(1,m-1),5):
            yield (0,*mid,m-1)
def evaluate(case):
    c,hs=case
    return c,hs,solve(c,hs)
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    from math import comb
    n=int(sys.argv[1]) if len(sys.argv)>1 else 12
    assert 7<=n<=12
    cases=[(c,hs) for hs in patterns(n) for c in (1,2)]
    assert len(set(cases))==len(cases)==2*comb(n-1,6)
    results=[]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for c,hs,k in pool.map(evaluate,cases,chunksize=1):
            print(c,','.join(map(str,hs)),k,flush=True)
            results.append((c,hs,k))
    assert all(k>0 for c,hs,k in results)
    for m in range(7,n+1):
        for center in (1,2):
            depths=[k for c,hs,k in results if c==center and hs[-1]<m]
            assert len(depths)==comb(m-1,6)
            print('PASS length',m,'center',center,'patterns',len(depths),'max depth',max(depths))
