"""Four-digit companion to shared_ordinary.py. Python, NumPy, assertions enabled."""
from fractions import Fraction as Q
from math import isqrt
import numpy as np
from higher_cert import V
P=[2*V[0]]+V[1:]+V[:0:-1]
from transfer import weight_upper

if not __debug__: raise RuntimeError("enable assertions")
q,m,S=81,128,10**7
assert 16*(Q(22,14)**2+Q(22,7)/q+Q(1,q*q))<41
i=m*np.arange(q)[None,:]+np.arange(m//2+1)[:,None]
v=np.array([1+int(S*weight_upper(Q(j,m*q))) for j in range(m*q//2+1)],dtype=np.int64)
assert int(v.min())>0 and int(v.max())<=2*S+1
W=np.full_like(i,S)
for j in range(4):
    ix=(i*3**j)%(m*q)
    assert int(W.max())<17*S and 17*S*(2*S+1)+S<2**63
    W=(W*v[np.minimum(ix,m*q-ix)]+S-1)//S
assert int(W.max())<17*S

def run(d,p,scale,L,half=False):
    assert 0<d<500 and min(p)>=0 and sum(p)<=17*scale
    den=1000*(m*q)**2
    num=den-d*np.minimum(i,m*q-i)**2
    assert S*den+den<2**63
    gup=(num*S+den-1)//den
    X=(W*gup+S-1)//S
    X+=(41*S+8*m*m-1)//(8*m*m)
    assert int(X.max())<=18*S and 18*S*sum(p)<2**63
    best=Q(0)
    for t in range(1 if half else 2,41):
        if not t%3:continue
        mat=np.array(p,dtype=np.int64)[(np.subtract.outer(np.arange(q),np.arange(q))*pow(t,-1,q))%q]
        for u,row in enumerate(X@mat):
            g=Q(1)-Q(d*u*u,1000*m*m)
            if half:
                # ceil square root of each cubed numerator, then square the mean.
                z=Q(sum(1+isqrt(int(x)**3) for x in row),q)**2/(S*scale*g)**3
            else:
                z=Q(sum(int(x)**3 for x in row),q)/(S*scale*g)**3
            if z>best: best=z; where=(u,t)
    print('moment', '3/2' if half else '3', 'target',float(L),'bound (display only)',float(best)**(1/12),'at',where)
    assert best<L**12

if __name__=='__main__':
    clean=[int(all(i//(3**j)%3<2 for j in range(4))) for i in range(81)]
    run(203,clean,1,Q('2.688'))
    run(235,P,2000000,Q('2.69375'))
    run(419,clean,1,Q('2.624'),True)
    err=(41*S+8*m*m-1)//(8*m*m)
    mat=np.array(P,dtype=np.int64)[np.subtract.outer(np.arange(q),np.arange(q))%q]
    assert 18*S*sum(P)<2**63
    largest=Q(int(((W+err)@mat).max()),S*2000000)
    print('uniform slope 1 prefix bound',float(largest))
    assert largest<Q('3.5')**4
