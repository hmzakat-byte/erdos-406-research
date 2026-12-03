"""Retain the anchor parent state in the law on pairs of differences."""
from shared_next import *

def test(rows,H,L,n):
    A=precise(rows,per_row=True)
    V=A.max(axis=0)
    m=int(V.max())
    assert n%3==0 and int(A.min())>=0
    k=2*n//3
    B=10**10
    den=m**k
    assert q*B**2<2**96
    def bounds(row):
        return [(B*int(x)**k+den-1)//den for x in row]
    def pack(a):
        return int.from_bytes(b''.join(x.to_bytes(12,'little') for x in a),'little')
    C=bounds(V)
    assert all(C[j]==C[-j] for j in range(q))
    best=0
    for row in A:
        b=bounds(row)
        raw=(pack(b)*pack([b[0]]+b[:0:-1])).to_bytes(24*q,'little')
        mass=sum(C[j%q]*int.from_bytes(raw[12*j:12*j+12],'little') for j in range(2*q))
        best=max(best,mass)
    ratio=Q(best,B**3)*Q(m,H**2)**(2*n)
    print('implied (display)',float(L)*float(ratio)**(1/(48*n+24)),flush=True)
    target=Q('2.68284')
    assert ratio*(L/target)**(48*n+24)<1
    print('Exact anchor test passed at',target,flush=True)

if __name__=='__main__':
    certify(*weights(64,201),clean,1,Q('2.689'),18,1,entry_test=test)
    for v in (730,5833):
        certify(*weights(16,201),clean,1,Q('2.689'),21,v)
