"""Eight-trit triangle contraction on three special slope classes modulo 6561.
Only Python 3 and NumPy. All decisive checks are integer inequalities."""
from fractions import Fraction as Q
from math import factorial
import numpy as np
from transfer import pi_low
from higher_cert import V
P=[2*V[0]]+V[1:]+V[:0:-1]

if not __debug__: raise RuntimeError('Enable assertions')
q=6561
prime=2147218471
root=1835485163
assert prime**2<2**63 and all(prime%i for i in range(2,46341))
assert pow(root,q,prime)==1 and pow(root,q//3,prime)!=1

def transform(X,r):
    # Cyclic NTT along last axis. Butterfly splits indices mod 3.
    n=X.shape[-1]
    if n==1:return X
    assert n%3==0 and X.dtype==np.int64
    Y=transform(X.reshape(*X.shape[:-1],n//3,3).swapaxes(-1,-2),pow(r,3,prime))
    p=np.array([pow(r,j,prime) for j in range(n)],dtype=np.int64).reshape(3,-1)
    Z=(Y[...,0,None,:]+(Y[...,1,None,:]*p)%prime+(Y[...,2,None,:]*(p*p%prime))%prime)%prime
    return Z.reshape(*X.shape[:-1],n)
def correlations(V):
    # Exact cyclic correlation, max across all ordered state pairs.
    # Cauchy bounds any correlation by max squared norm.
    assert int(V.min())>=0 and int(V.max())**2*q<2**63
    assert int((V**2).sum(axis=1).max())<prime
    Z=transform(V,root)
    X=np.zeros(q,dtype=np.int64)
    for i in range(0,len(V),4):
        H=Z[i:i+4,None,:]*Z[None,:,-np.arange(q)]%prime
        K=transform(H,pow(root,-1,prime))*pow(q,-1,prime)%prime
        X=np.maximum(X,K.max(axis=(0,1)))
    assert int(X[0])==int((V**2).sum(axis=1).max())
    assert np.all(X==X[-np.arange(q)])
    return X

S=10**6
def weights(m,dc):
    # Uniform upper bound via linear interpolation on an even mesh.
    assert m%2==0 and 0<dc<=300
    assert pi_low==Q(314159265,100000000)
    den=pi_low.denominator*m*q
    F=factorial(12)*den**12
    a,b,c,d,e,f,g=[2*S*(-1)**j*(factorial(12)//factorial(2*j))*den**(12-2*j)
          for j in range(7)]
    def w(i):
        x=(pi_low.numerator*i)**2
        return 1+(a+x*(b+x*(c+x*(d+x*(e+x*(f+x*g))))))//F
    v=np.fromiter(map(w,range(m*q//2+1)),dtype=np.int64)
    assert int(v.min())>0 and int(v.max())<=2*S+1
    i=m*np.arange(q)[None,:]+np.arange(m+1)[:,None]
    def up(x): return (x+S-1)//S
    # g(x)=1-dc/1000*min(x,1-x)^2. Start curvature recursion
    # at g(child), derivatives upper-bounded by 1/q and 1/q^2.
    assert int(m*q//2)**2*dc*S<2**63
    W=S-(np.minimum(i,m*q-i)**2*(dc*S))//(1000*(m*q)**2)
    b0=np.maximum(W[:-1],W[1:])
    b1=np.full_like(b0,1+S//q)
    b2=np.full_like(b0,1+S//(q*q))
    for j in range(1,9):
        ix=(i*(3**(8-j)))%(m*q)
        Wx=v[np.minimum(ix,m*q-ix)]
        z0=np.maximum(Wx[:-1],Wx[1:])
        z1=1+44*S//(7*3**j)
        z2=1+968*S//(49*9**j)
        assert max(int(z0.max()),z1,z2)<3*S
        assert max(int(z.max()) for z in (W,b0,b1,b2))<2000*S
        assert 4*2000*3*S*S+S<2**63
        b0,b1,b2=up(b0*z0),up(b0*z1+b1*z0),up(b0*z2+2*b1*z1+b2*z0)
        W=up(W*Wx)
    assert min(int(v.min()) for v in (b0,b1,b2))>=0
    err=1+b2//(8*m*m)
    W+=np.maximum(np.vstack([err[:1],err]),np.vstack([err,err[-1:]]))
    x=np.arange(m+1)
    parent=S-((np.minimum(x,m-x)**2*(dc*S))+(1000*m*m-1))//(1000*m*m)
    return W,parent

def upper_powers(a,den,b,c,scale):
    # ceil(scale*(a/den)^(b/c)), checked entrywise
    v=np.asarray(a,dtype=np.int64)
    assert int(v.min())>=0
    D=int(den)**b; N=int(scale)**c
    def value(x):
        if not x:return 0
        y=1+int(scale*(int(x)/int(den))**(b/c))
        assert y>0 and y**c*D>=N*int(x)**b
        return y
    return np.fromiter(map(value,v.flat),dtype=np.int64).reshape(v.shape)

def certify(W,g,p,scale,L,n,v=1):
    assert v in (1,2188,4375) and len(p)==81 and min(p)>=0
    nz=[j for j in range(-40,41) if p[j]]
    gamma=(6*n+3)/(6*n+1)
    # X upper-bounds (W g_child)^gamma in units 1/C, p1 bounds
    # each single-digit coefficient raised to gamma in units 1/B.
    C=10000; B=30000
    X=upper_powers(W,S,6*n+3,6*n+1,C)
    p1=upper_powers(p,scale,6*n+3,6*n+1,B).tolist()
    assert min(p1)>=0 and int(X.max())*sum(p1)**2<2**63
    Y=sum(p1[j]*np.roll(X,-81*j,axis=1) for j in nz)
    Z=sum(p1[j]*np.roll(Y,-v*j,axis=1) for j in nz)
    # A_s bounds f_s^3, f_s the child ell^gamma norm normalized by g_parent L^8.
    # Compute (Z/(CB^2))^((6n+1)/(2n+1)) first in arbitrary precision.
    D=10**9
    H=44000
    rows=[]
    for row,gi in zip(Z,g):
        fac=D*(Q(S,int(gi))/L**8)**3
        N=fac.numerator**(2*n+1)
        R=fac.denominator**(2*n+1)*(C*B**2)**(6*n+1)
        def A(x):
            y=1+int(float(fac)*(int(x)/(C*B**2))**(3/gamma))
            assert y>0 and y**(2*n+1)*R>=N*int(x)**(6*n+1)
            return y
        vals=list(map(A,row))
        rows.append(vals)
    mass=max(map(sum,rows))
    rows0=rows; rows=[]
    for vals in rows0:
        # Bound H_s=q^(-pex/2) A_s^(1/2) (sum A)^(1/(4n))
        N=H**(4*n)*mass
        R=(q*D)**(2*n+1)
        coeff=H*(mass/(q*D))**(1/(4*n))/(q*D)**.5
        def entry(x):
            y=1+int(coeff*x**.5)
            assert y>0 and y**(4*n)*R>=N*x**(2*n)
            return y
        rows.append(list(map(entry,vals)))
    print('Evaluating pair correlations',v,float(L),flush=True)
    V=correlations(np.array(rows,dtype=np.int64))
    # Joint triangle mass. Normalize C=(V/H^2) to its maximum,
    # then round normalized C^(2n/3) upwards in units 1/B.
    assert n%3==0
    k=2*n//3
    vmax=int(V.max()); B=10**10
    den=vmax**k
    a=[(B*int(x)**k+den-1)//den for x in V]
    assert max(a)<=B and all(a[j]==a[-j] for j in range(q))
    # Polynomial multiplication in base 2^96. No carry since
    # every coefficient is at most q B^2.
    assert q*B**2<2**96
    w=int.from_bytes(b''.join(x.to_bytes(12,'little') for x in a),'little')
    raw=(w*w).to_bytes(24*q,'little')
    mass=sum(a[j%q]*int.from_bytes(raw[12*j:12*j+12],'little') for j in range(2*q))
    M=2 if v==1 else (5 if scale==1 else 6)
    ratio=Q(M*M*mass,B**3)*Q(vmax,H**2)**(2*n)
    print('v',v,'base',float(L),'n',n,'mass',float(ratio),'implied',float(L)*float(ratio)**(1/(48*n+24)),flush=True)
    target=Q(("2.68563" if v==1 else "2.68481") if scale==1 else ("2.6895" if v==1 else "2.69000"))
    print("Exact triangle test at",target,"with M =",M,flush=True)
    assert ratio*(L/target)**(48*n+24)<1

clean=[int(all(i//(3**j)%3<2 for j in range(4))) for i in range(81)]
if __name__=='__main__':
    w,c=weights(48,201)
    for v in (1,2188,4375):
        certify(w,c,clean,1,Q('2.689'),18 if v==1 else 27,v)
    w,c=weights(48,237)
    for v in (1,2188,4375):
        certify(w,c,P,2000000,Q('2.693'),15 if v==1 else 21,v)
    print("All exact triangle tests passed.")
