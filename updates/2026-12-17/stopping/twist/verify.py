"""Recompute the reported optima by direct modular powers, independently of digit lifting."""
from pathlib import Path
if not __debug__:raise RuntimeError("Enable assertions")
H=120
root=Path(__file__).parent
def trits(x,h):
    t=[]
    for i in range(h):
        x,d=divmod(x,3)
        t.append(d)
    return t

def length(x):
    k=0
    while x:x//=3;k+=1
    return k

def check(a,r,mode,j,k,budget,finished):
    assert 0<j<3**k and j%3
    if not finished:j+=(1+int((a+j)%2==0))*3**k
    n=a+3**r*j
    m=length(n)
    assert n>8 and n%2==0 and 1<=k<H
    X=pow(2,n,3**(r+1+H))
    ds=trits(X,r+1+H)
    assert 2 not in ds[:r+1+k]
    y=X//3**(r+1)
    if budget==11:
        d=mode*(y-j)
        cost=sum(i!=1 for i in trits(d+(3**k-1)//2,k))
    else:
        coding=(mode//3,mode%3)
        cost=sum(z!=coding[t] for z,t in zip(trits(j,k),trits(y,k)))
    assert cost<=budget
    if finished:
        f=ds.index(2)
        assert f-r<=H and m==r+k-int(a<0 and j==1)
        return (f-r,f-m,n,m,f)
    return n

def run(name,budget):
    rows=[tuple(map(int,l.split())) for l in (root/name).read_text().splitlines()]
    modes=(1,2) if budget==11 else range(9)
    assert [row[:3] for row in rows]==sorted((a,r,t) for a in (0,2,8,-1,-3)
             for r in range(3 if a in (8,-1) else 2,H+1) for t in modes)
    for row in rows:
        a,r,t,h,nodes,stops,dep,u,rel,v,gap,z=row
        assert h==budget and nodes>stops>0 and 0<dep<H and 0<rel<=H and 0<gap<rel
        check(a,r,t,u,dep,h,False)
        assert check(a,r,t,v,length(v),h,True)[0]==rel
        assert check(a,r,t,z,length(z),h,True)[1]==gap
    print(name,len(rows),'rows',sum(x[4] for x in rows),'nodes',sum(x[5] for x in rows),'stops',3*len(rows),'records')
    for t in modes:
        part=[x for x in rows if x[2]==t]
        if not part:continue
        print('mode, maximum clean depth, maximum relative, maximum additive',t,*[max(x[i] for x in part) for i in (6,8,10)])
        a,r,_,_,_,_,_,_,_,_,gap,z=max(part,key=lambda x:x[10])
        print('Attainment a, r, u, n, m, f',a,r,z,*check(a,r,t,z,length(z),budget,True)[2:])
def examples():
    for a,r,j,m,f,budget1,budget2,errors in ((-3,12,1571917352690495,44,95,11,20,15),(0,68,2801560951157030,101,148,26,16,9)):
        n=a+3**r*j
        k=length(j)
        X=pow(2,n,3**(f+1))
        assert length(n)==m and trits(X,f+1).index(2)==f
        y=X//3**(r+1)
        assert [sum(i!=1 for i in trits(b*(y-j)+(3**k-1)//2,k)) for b in (1,2)]==[budget1,budget2]
        miss=[sum(z!=coding[t] for z,t in zip(trits(j,k),trits(y,k))) for coding in ((v//3,v%3) for v in range(9))]
        assert min(miss)==errors
        if a==0:assert miss[4]==9
        else:assert sum(i!=1 for i in trits(n+(3**120-1)//2,120))==22
if __name__=='__main__':
    run('rows.txt',11)
    run('recode.txt',9)
    examples()
    print("Both examples verified.")
