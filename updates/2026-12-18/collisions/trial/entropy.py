"""Finite integer and entropy certificates for an arbitrary observed collision count."""
from math import comb
from collections import Counter
from pathlib import Path

def bound(N,h,C):
    cells=[comb(h,j)*2**(h-j) for j in range(h+1)]
    E=N+2*C
    best=(0,0,0)
    for b in range(1,65):
        # A concave function of a. Find its first nonpositive forward difference.
        lo,hi=0,2*N+b*h
        while hi-lo>1:
            a=(lo+hi)//2
            if sum(v*(max(0,a-b*j+1)//2) for j,v in enumerate(cells))>=N: hi=a
            else:lo=a
        a=hi
        z=a*N-E-sum(v*(max(0,a-b*j)**2//4) for j,v in enumerate(cells))
        best=max(best,((z+b*h-1)//(b*h),a,b))
    return best

def trits(n):
    w='';x=1<<n
    while x:
        x,r=divmod(x,3);w+=str(r)
    return w

def compare(k,b):
    # Sign of 3 times entropy minus twice log 3, at k/b.
    return b**(3*b)*2**(3*(b-k)) < 3**(2*b)*k**(3*k)*(b-k)**(3*(b-k))
lo,hi=0,3333
while hi-lo>1:
    k=(lo+hi)//2
    if compare(k,10000):lo=k
    else:hi=k
print('p* is between',lo,'and',hi,'parts per 10000')
for n in range(9,257):
    w=trits(n); m=len(w)
    h=1
    while 3**(h+1)<=m:h+=1
    N=m-h+1;K=2**h
    hist=Counter(w[j:j+h] for j in range(N))
    q,r=divmod(N,K);low=K*q*(q-1)//2+q*r
    C=sum(v*(v-1)//2 for v in hist.values())
    if C>=low:print('inconclusive',n,'pairs',C,'minimum',low,'distinct',len(hist),'digits',w[::-1])
    v=bound(N,h,C)[0]
    assert v<=min(w.count(d) for d in '012')
    assert v>=1 or C>=low
print('n h guaranteed_each a b')
for line in Path(__file__).with_name('scan.log').read_text().splitlines():
    if not line[0].isdigit():continue
    n,m,h,N,C,low,dis,imp,actual=map(int,line.split())
    if not n:continue
    ans=bound(N,h,C)
    print(n,h,*ans)
    assert ans[0]<=actual
    if n<=2000:
        w=trits(n); assert ans[0]<=min(w.count(d) for d in '012')
