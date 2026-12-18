"""Brute-force check of the transfer, using integer arithmetic only."""
from collections import Counter
def check(x,m,h):
    B=3**h;N=m-h+1
    labels=[(x//3**i)%B for i in range(N)]
    C=sum(z*(z-1)//2 for z in Counter(labels).values())
    clean=all(x//3**i%3!=2 for i in range(m))
    R=0
    for d in range(1,N):
        Z=x*((3**d-1)//2)
        for j in range(d,N):
            match=labels[j-d]==labels[j]
            word=(Z//3**j)%B
            constant=word in (0,(B-1)//2,B-1)
            assert not match or constant
            R+=constant
            if j>=2 and clean and (Z//3**(j-2))%(9*B) in (0,(9*B-1)//2,9*B-1):
                assert match
    assert C<=R<=5*C+2*N
    return C,R
if __name__=='__main__':
    total=0
    for m in range(1,9):
        for x in range(3**(m-1),3**m):
            for h in range(1,m+1):
                check(x,m,h);total+=1
    print('All integer and width cases',total)
    for n in (8,24,80,254,806,2000):
        m=1
        while 3**m<=2**n:m+=1
        h=1
        while 3**(h+1)<=m:h+=1
        print('n m h C R',n,m,h,*check(2**n,m,h))
    x=667799382246031360
    assert all(x//3**i%3!=2 for i in range(38)) and 3**37<=x<3**38
    z=x*(3**6-1)//2
    P=[j for j in range(6,37) if x//3**j%9==x//3**(j-6)%9]
    chosen=[8,10,12,22]
    assert set(chosen)<=set(P) and [z//3**j%9 for j in chosen]==[4,4,4,8]
    print('Nyx fixture checked at',P)
