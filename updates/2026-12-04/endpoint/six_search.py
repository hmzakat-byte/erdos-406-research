"""Reproduce the literal-coefficient search. Verification only needs six.py.

Run with Python 3.12 and these arguments to recreate the hexadecimal files.

    python six_search.py 2 8 14 12.6 13
    python six_search.py 1 11 16 14.85 13

The larger run stores about half a gigabyte of parent indices. Each run
replaces the corresponding certificate on success.

Write p=3**s and take X=low+p*t+p*p*z. The small templates below give the
desired suffix x of low and the desired quotient v of c*U*X divided by p
modulo 3**k. We seek free clean digits of low such that c*U*X mod 3**(s+k)
is very close to p*(v+1/1024). For h<=5 this keeps the carry into the
quadratic window at zero. The search divides the free digit positions into
groups, lists all subset sums within each group, and repeatedly matches
neighboring lists to bring their sums progressively closer to zero. The
random shifts of the lists add up to the negative target. Matching uses
rounded integers, then the result is checked in exact modular arithmetic.
No search heuristic is used by the independent verifier.
"""
import argparse, bisect, random, time
from array import array
from pathlib import Path

CASES = {
 2:(63,572280367540636152444189387136,367261337219193492336347513847,
    529365323910871827487136088064,4712552551413161666589235609),
 1:(105,2087312996375335169073829577546412693392594602606,
    54618802007853882697470889724713618063343440319005,
    2080862997074380019093662697175853364388193126335,
    18613246498545451192032839030280906903458532913275)
}

def logu(k):
    def split(a,b):
        if a+1==b:
            return 1,a
        m=(a+b)//2
        x,y=split(a,m)
        z,w=split(m,b)
        return x*w+3**(m-a)*z*y,y*w
    # log(1-3)/3 = -sum 3^(i-1)/i. Strip the common power of 3.
    n=k+2*k.bit_length()+10
    a,b=split(1,n+1)
    d=n
    v=0
    while d:
        d//=3
        v+=d
    p=3**v
    assert a%p==b%p==0
    q=3**k
    return -(a//p)*pow(b//p,-1,q)%q

def find(c,depth,width,shrink,seed):
    k,x,v,t,z=CASES[c]
    rng=random.Random(seed)
    n=1<<depth
    N=1<<width
    s=k+n*width
    p=3**s
    q=3**(s+k)
    u=c*logu(s+k)%q
    target=(p*v+p//1024-u*(x+p*t))%q
    bits=256
    Q=1<<bits
    offsets=[rng.randrange(Q) for _ in range(n-1)]
    offsets.append((-sum(offsets)-(target*Q//q))%Q)
    w=u*3**k%q
    coeff=[]
    for _ in range(s-k):
        coeff.append(w*Q//q)
        w=w*3%q
    perm=list(range(s-k))
    rng.shuffle(perm)
    trace={}
    start=time.time()
    def tree(i,h):
        if not h:
            vals=[offsets[i]]
            for j in perm[i*width:(i+1)*width]:
                a=coeff[j]
                vals.extend([a+d for d in vals])
            if i%64==0:
                print('group',i,'of',n,'seconds',round(time.time()-start,1),flush=True)
            return [(d+Q//2)%Q-Q//2 for d in vals]
        a=tree(i,h-1)
        b=tree(i+2**(h-1),h-1)
        order=sorted(range(len(b)),key=b.__getitem__)
        vals=[b[j] for j in order]
        radius=Q//(2<<(int(h*shrink)))
        if h==depth:
            radius=Q//(3**k*2048)
        out=[]
        records=array('I')
        trace[i,h]=records
        for l,d in enumerate(a):
            lo=bisect.bisect_left(vals,-d-radius)
            while lo<len(vals) and vals[lo]<-d+radius:
                out.append(d+vals[lo])
                records.append((l<<width)|order[lo])
                if len(out)==N or h==depth:
                    return out
                lo+=1
        if not out:
            raise RuntimeError(('empty',i,h))
        return out
    tree(0,depth)
    selected=[0]*(s-k)
    def collect(i,h,idx):
        if not h:
            for b in range(width):
                selected[perm[i*width+b]]=(idx>>b)&1
            return
        l,r=divmod(trace[i,h][idx],N)
        collect(i,h-1,l)
        collect(i+2**(h-1),h-1,r)
    collect(0,depth,0)
    extension=0
    for digit in reversed(selected):
        extension=3*extension+digit
    low=x+3**k*extension
    X=low+p*t+p*p*z
    y=X*u%q
    assert y//p==v and 0<y%p<p//243
    path=Path(__file__).with_name('six_'+str(c)+'.hex')
    path.write_text(hex(X)+'\n',encoding='ascii')
    print('success',c,s,path)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('c',type=int)
    ap.add_argument('depth',type=int)
    ap.add_argument('width',type=int)
    ap.add_argument('shrink',type=float)
    ap.add_argument('seed',type=int)
    a=ap.parse_args()
    find(**vars(a))
