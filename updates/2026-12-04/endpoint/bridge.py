"""Second offset check and exact bridge down to scale 46.
Uses centered output increments on the signed offset domain.
"""
from concurrent.futures import ProcessPoolExecutor
if not __debug__:raise RuntimeError('assertions required')
B=27
L=46
W=165
P=[3**i for i in range(W+2)]
M=P[77]
G=[pow(-2,p,M) for p in P[:B]]
I=[pow(g,-1,M) for g in G]
def hit(y):
    for i in range(W):
        if y%3==2:return i
        y//=3
    return W
def clean8(x):
    for i in range(8):
        if x%3==2:return False
        x//=3
    return True
ok=list(map(clean8,range(6561)))
def good(x):
    # positions 28 through 46
    return ok[x%6561] and ok[x//6561%6561] and ok[x//43046721%27]
def extend(i,a,x):
    # Balanced input -1,0,1. Output trit changes by minus the input.
    t=x//P[i+1]%3
    if t!=2:yield i+1,a,x
    if t!=0:yield i+1,a+P[i],x*G[i]%M
    if t!=1:yield i+1,a-P[i],x*I[i]%M
up=pow(-2,P[B],M)
down=pow(up,-1,M)
def work(seed):
    todo=[seed]
    count=0
    survivors=[]
    while todo:
        i,a,x=todo.pop()
        if i<B:
            todo.extend(extend(i,a,x))
            continue
        count+=1
        if good(x//P[28]):survivors.append(a)
        if a:
            h,y=(a-P[B],x*down%M) if a>0 else (a+P[B],x*up%M)
            if good(y//P[28]):survivors.append(h)
    return count,survivors
def main():
    seeds=[(0,0,1)]
    for i in range(8):seeds=[s for u in seeds for s in extend(*u)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        rows=list(pool.map(work,seeds))
    assert sum(r[0] for r in rows)==2**B
    S=sorted(a for _,row in rows for a in row)
    assert len(set(S))==len(S)
    print('surviving signed offsets through 46',len(S),flush=True)
    late=[]
    maxhit={}
    tests=0
    for h in S:
        y=pow(-2,h,P[W])
        k=hit(y)
        assert k>L
        if k>76:late.append(h)
        for j in range(L,min(k,76)):
            c=1 if h%2 else 2
            n=c*P[j]+h
            f=hit(pow(2,n,P[W]))
            assert j<f<W
            tests+=1
            maxhit[j,c]=max(maxhit.get((j,c),(-1,0)),(f,h))
    assert late==[-3,-1,0,2,8]
    for j in range(L,76):
        print(j,*[maxhit[j,c] for c in (1,2)])
    for j in (76,77):
        assert [hit(pow(2,P[j]+h,P[W]))-j for h in (-1,-3)]==[5,1 if j%2==0 else 5]
        assert [hit(pow(2,2*P[j]+h,P[W]))-j for h in (0,2,8)]==[2,4,3]
    print('direct tests',tests,'max lag',max((f-j,j,c,h) for (j,c),(f,h) in maxhit.items()))
    print('verified endpoint',P[47]+P[27]-1)
    print('PASS')
if __name__=='__main__':main()
