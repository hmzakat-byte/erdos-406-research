"""Nonuniform carry probabilities. Run with Python 3 and NumPy, assertions enabled."""
from lead_triangle import *
import lead_triangle as lt

def precise(V,per_row=False):
    # Use two independent NTT primes and reconstruct each nonnegative
    # correlation before maximizing. The final bound is below their product.
    primes=[(2147218471,1835485163),(2146864177,1104527921)]
    a,b=[z[0] for z in primes]
    assert 2*a*a<2**63 and 0<=int(V.min()) and int(V.max())**2*q<a*b
    for p,r in primes:
        assert all(p%i for i in range(2,46341))
        assert pow(r,q,p)==1 and pow(r,q//3,p)!=1
    saved=lt.prime
    Z=[]
    for p,r in primes:
        lt.prime=p
        Z.append(lt.transform(V%p,r))
    XX=np.empty_like(V)
    inv=pow(a,-1,b)
    for i in range(0,len(V),4):
        residues=[]
        for (p,r),A in zip(primes,Z):
            lt.prime=p
            H=A[i:i+4,None,:]*A[None,:,-np.arange(q)]%p
            residues.append(lt.transform(H,pow(r,-1,p))*pow(q,-1,p)%p)
        m,n=residues
        K=m+a*(((n-m)*inv)%b)
        XX[i:i+4]=K.max(axis=1)[:,-np.arange(q)]
    lt.prime=saved
    X=XX.max(axis=0)
    assert int(X[0])==int((V**2).sum(axis=1).max())
    assert np.all(X==X[-np.arange(q)])
    return XX if per_row else X

def certify(W,g,p,scale,L,n,v=1,entry_test=None):
    assert v in (1,2188,4375,730,5833) and len(p)==81 and min(p)>=0
    nz=[j for j in range(-40,41) if p[j]]
    gamma=(6*n+3)/(6*n+1)
    # X upper-bounds (W g_child)^gamma in units 1/C, p1 bounds
    # each single-digit coefficient raised to gamma in units 1/B.
    C,B=(18000,70000) if v==1 else (10000,30000)
    X=upper_powers(W,S,6*n+3,6*n+1,C)
    p1=upper_powers(p,scale,6*n+3,6*n+1,B).tolist()
    assert min(p1)>=0 and int(X.max())*sum(p1)**2<2**63
    # Ordinary convolution with zero extension evaluates each lift separately.
    # The array is periodic modulo 3q with its one nonzero copy at [0,q).
    # In [-q-3280,2q+3280) only that copy contributes.
    pad=np.pad(X,((0,0),(0,2*q)))
    Y=sum(p1[j]*np.roll(pad,-81*j,axis=1) for j in nz)
    mod=1 if v==1 else 3 if v in (2188,4375) else 9
    assert ((v-1)*mod)%q==0 and 81%mod==0
    parts=[]
    for r in range(mod):
        idx=[j for j in nz if j%mod==r]
        if not idx: continue
        raw=sum(p1[j]*np.roll(Y,-j,axis=1) for j in idx)
        for wrap in (-1,0,1):
            k=((np.arange(q)+(v-1)*r)%q)+wrap*q
            parts.append(raw[:,k])
    cyclic=Y.reshape(len(g),3,q).sum(axis=1)
    assert np.array_equal(sum(parts),sum(p1[j]*np.roll(cyclic,-v*j,axis=1) for j in nz))
    # Exact positive lift probabilities theta proportional to the sum
    # across endpoint upper bounds. Tilt cost theta^(-2/(6n+1)).
    scores=[[1+sum(map(int,col)) for col in z.T] for z in parts]
    totals=list(map(sum,zip(*scores)))
    K=10**7; den=6*n+1
    Z=np.zeros_like(X,dtype=object)
    for z,score in zip(parts,scores):
        def upper(a,b):
            y=1+int(K*(b/a)**(2/den))
            assert y**den*a*a>=K**den*b*b
            return y
        Z+=z.astype(object)*np.array(list(map(upper,score,totals)),dtype=object)
    Z=(Z+K-1)//K
    assert 0<=int(Z.min())<=int(Z.max())<2**63
    Z=Z.astype(np.int64)
    # A_s bounds f_s^3, f_s the child ell^gamma norm normalized by g_parent L^8.
    # Compute (Z/(CB^2))^((6n+1)/(2n+1)) first in arbitrary precision.
    D=10**9
    H=10**7 if v==1 else 44000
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
    if entry_test is not None:
        return entry_test(np.array(rows,dtype=np.int64),H,L,n)
    V=(precise if v==1 else correlations)(np.array(rows,dtype=np.int64))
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
    M=1
    ratio=Q(M*M*mass,B**3)*Q(vmax,H**2)**(2*n)
    print('v',v,'base',float(L),'n',n,'mass',float(ratio),'implied',float(L)*float(ratio)**(1/(48*n+24)),flush=True)
    target=Q(("2.68428" if v==1 else "2.68284") if scale==1 else "2.68814")
    print("Exact triangle test at",target,"with M =",M,flush=True)
    assert ratio*(L/target)**(48*n+24)<1

clean=[int(all(i//(3**j)%3<2 for j in range(4))) for i in range(81)]
if __name__=='__main__':
    certify(*weights(64,201),clean,1,Q("2.689"),18,1)
    certify(*weights(56,237),P,2000000,Q("2.693"),15,1)
    w,c=weights(48,201)
    for v in (2188,4375):
        certify(w,c,clean,1,Q('2.689'),27,v)
    w,c=weights(48,237)
    for v in (2188,4375):
        certify(w,c,P,2000000,Q('2.693'),21,v)
    w,c=weights(16,237)
    for v in (730,5833):
        certify(w,c,P,2000000,Q("2.693"),21,v)
    print("All exact triangle tests passed.")
