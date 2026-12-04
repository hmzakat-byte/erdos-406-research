"""Exact checks. Python 3.9+ without -O. No floating point or external packages."""
from itertools import combinations, product
if not __debug__: raise RuntimeError("Enable assertions")
ns=(18758997675891835751753602369549090879805618229360,
    27859021682634508900442481137079689869436599152072)
def tri(x,w):
    assert 0<=x<3**w
    return ''.join(str(x//3**i%3) for i in reversed(range(w)))
def lead(n):
    # invariant L*3^e <= 2^(processed binary prefix) <= U*3^e
    L=U=1
    e=0
    for b in bin(n)[2:]:
        L,U,e=(L*L)<<int(b),(U*U)<<int(b),2*e
        while L>=3**160:
            L,U,e=L//3,(U+2)//3,e+1
    assert 3**159<=L<=U<3**160
    assert tri(L,160)[:6]==tri(U,160)[:6]
    return tri(L,160)[:6],160+e
def hit(n,stop=122):
    x=pow(2,n,3**stop)
    for i in range(stop):
        if x%3==2:return i
        x//=3
    raise AssertionError((n,stop))
for c,n in enumerate(ns,1):
    assert c*3**103<=n<(c+1)*3**103 and n%2==0 and hit(n)==121
    top,length=lead(n)
    middle=tri(pow(2,n,3**218)//3**198,20)
    assert '2' not in top+middle
    print('center',c,'n',n,'length',length,'leading',top,'positions 217 down to 198',middle)
    edits=[]
    for k in (1,2):
        for I in combinations(range(104),k):
            A=[[(z-n//3**i%3)*3**i for z in range(3) if z!=n//3**i%3] for i in I]
            edits.extend(hit(n+sum(D)) for D in product(*A))
    assert len(edits)==21632 and max(edits)<121
    print('edits',len(edits),'latest first 2',max(edits))
    out=[]
    # For r>121 the first 2 is shared. For e>=59 use e=59 by periodicity.
    # Negative exponents stand for modular inverses. Both signs and both centers.
    for r in range(60,122):
        for e in range(1,60):
            for a in (-2,-1,1,2):
                z=hit(n+a*(3**e-1)*3**(r-1),r+59)
                assert r<=z<r+59
                out.append((z,r))
    print('shift checks',len(out),'max first hit for r<=121',max(z for z,r in out),
          'max distance from r',max(z-r for z,r in out))
