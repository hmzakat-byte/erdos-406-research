"""Exhaust all signed offsets |a| < 3^27 by lifting clean residues.
Python 3.10+, standard library. Each subtree is independent.
"""
from concurrent.futures import ProcessPoolExecutor
if not __debug__: raise RuntimeError('enable assertions')
B=27
W=115
M=3**W
P=[3**i for i in range(W+1)]
G=[(1,pow(-2,p,M),pow(-2,2*p,M)) for p in P[:B]]
neg=pow(-2,-P[B],M)
def first8(x):
    for i in range(8):
        if x%3==2:return i
        x//=3
    return 8
F=list(map(first8,range(6561)))
def first(x):
    i=B+1
    x//=P[i]
    while i<W:
        x,t=divmod(x,6561)
        f=F[t]
        if f<8:return i+f
        i+=8
    return W
def children(i,a,y):
    # Adding d*3^i changes digit i+1 by -d, leaving lower digits alone.
    z=(y//P[i+1])%3
    for d in (z,(z-1)%3):
        yield (i+1,a+d*P[i],y if d==0 else y*G[i][d]%M)
def work(seed):
    todo=[seed]
    best=[(-1,None),(-1,None)]
    passed=[]
    count=0
    while todo:
        i,a,y=todo.pop()
        if i<B:
            todo.extend(children(i,a,y))
            continue
        count+=1
        for side,h,x in ((0,a,y),(1,a-P[B],y*neg%M)):
            if h==-P[B]:continue
            k=first(x)
            if k==W:passed.append(h)
            elif k>best[side][0]:best[side]=(k,h)
    return count,best,passed
if __name__=='__main__':
    seeds=[(0,0,1)]
    for i in range(8):seeds=[v for u in seeds for v in children(*u)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        data=list(pool.map(work,seeds))
    assert sum(a for a,b,c in data)==2**B
    passed=sorted(x for a,b,c in data for x in c)
    print('offsets strictly between',-P[B],P[B],'surviving depth',B+1,2**(B+1)-1)
    print('survive through',W-1,passed)
    assert passed==[-3,-1,0,2,8]
    for side in [0,1]:
        k,h=max(b[side] for a,b,c in data)
        y=pow(-2,h,P[k+1])
        assert y//P[k]==2 and all(y//P[i]%3!=2 for i in range(k))
        print('latest first hit',k,'offset',h)
    print('PASS')
