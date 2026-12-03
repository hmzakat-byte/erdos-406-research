"""Uniform ordinary eight-trit transfer on slopes 1+81k mod 6561, 1<=k<=80.
Python 3 with NumPy. All decisions use integer arithmetic. Run without -O.
Also run higher_cert.py for the majorant associated with its coefficient list P.
"""
from fractions import Fraction as Q
from math import factorial
import numpy as np
from higher_cert import V
P=[2*V[0]]+V[1:]+V[:0:-1]
from transfer import pi_low

if not __debug__: raise RuntimeError('enable assertions')
q=6561
m=192
S=10**6
assert pi_low==Q(314159265,100000000)
assert Q(256)*(Q(22,14)**2 + Q(22,7)/q + Q(1,q*q)) < 633
def trig():
    # Degree 12 upper 2*cos(pi_low*i/(m*q)), 0<=i<=m*q/2.
    den=pi_low.denominator*m*q
    F=factorial(12)*den**12
    coef=[2*S*(-1)**j*(factorial(12)//factorial(2*j))*den**(12-2*j)
          for j in range(7)]
    a,b,c,d,e,f,g=coef
    def w(i):
        x=(pi_low.numerator*i)**2
        return 1+(a+x*(b+x*(c+x*(d+x*(e+x*(f+x*g))))))//F
    v=np.fromiter(map(w,range(m*q//2+1)),dtype=np.int64)
    assert int(v.min())>0 and int(v.max())<=2*S+1
    return v
def prodweights():
    v=trig()
    i=m*np.arange(q)[None,:]+np.arange(m//2+1)[:,None]
    W=np.full_like(i,S)
    for j in range(8):
        ix=(i*(3**j))%(m*q)
        Wx=v[np.minimum(ix,m*q-ix)]
        assert int(W.max())<257*S and 257*S*(2*S+1)+S<2**63
        W=(W*Wx+S-1)//S
    assert int(W.max())<257*S
    return i,W
def cube(row):
    # Exact base-1024 expansion to keep NumPy's dot products in int64.
    B=1024
    assert int(row.min())>=0 and int(row.max())<8192*B and q*8192**3<2**63
    h,l=row//B,row%B
    return (int(np.sum(h*h*h))*B**3+3*int(np.sum(h*h*l))*B**2+
            3*int(np.sum(h*l*l))*B+int(np.sum(l*l*l)))
def run(i,W,d,p,scale,L,Lother):
    # g(x)=1-(d/1000)*min(x,1-x)^2
    den=1000*(m*q)**2
    num=den-d*np.minimum(i,m*q-i)**2
    assert d<=250 and int(num.min())>0 and den<2**63 and 257*S*S+S<2**63
    gup=np.array([1+int(v)*S//den for v in num.flat],dtype=np.int64).reshape(num.shape)
    assert int(gup.max())<=S+1
    X=(W*gup+S-1)//S
    X+=(633*S+8*m*m-1)//(8*m*m)
    assert int(X.max())<=258*S
    assert sum(p)<=17*scale and min(p)>=0
    # c=a+81*b; (1+81*k)c=(1+81*k)a+81*b mod q.
    # Process one endpoint at a time for cache locality.
    nonzero=[(j,p[j]) for j in range(-40,41) if p[j]]
    assert 258*S*17*scale+scale < 2**63
    assert (258*S*17+1)*17*scale+scale*S < 2**63
    best=other=Q(0)
    for u,row in enumerate(X):
        g=Q(1)-Q(d*u*u,1000*m*m)
        hi=sum(w*np.roll(row,-81*b) for b,w in nonzero)
        hi=(hi+scale-1)//scale
        for k in range(1,81):
            vals=sum(w*np.roll(hi,-(1+81*k)*a) for a,w in nonzero)
            den=scale*(S//100)
            vals=(vals+den-1)//den
            z=Q(cube(vals),q)/(100*g)**3
            if z>best: best=z; where=(u,k)
            if k not in (27,54) and z>other: other=z; where_other=(u,k)
    print('target',float(L),'bound (display only)',float(best)**(1/24),'at',where,flush=True)
    print('except lifts 27 and 54, target',float(Lother),'bound (display only)',float(other)**(1/24),'at',where_other,flush=True)
    assert best<L**24 and other<Lother**24
if __name__=='__main__':
    x,w=prodweights()
    clean=[int(all(i//(3**j)%3<2 for j in range(4))) for i in range(81)]
    run(x,w,201,clean,1,Q('2.69168'),Q('2.684'))
    run(x,w,237,P,2000000,Q('2.699'),Q('2.691'))
