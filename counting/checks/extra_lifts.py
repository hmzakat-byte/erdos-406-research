"""Additional Fourier lifts for a stricter uniform third norm bound.
Uses the unweighted triangle law with M=18, plus ordinary estimates.
Run with assertions, NumPy and the dependencies of lead_triangle.py.
"""
from lead_triangle import *
from shared_ordinary import cube

def certify(W,g,p,scale,L,n,v):
    assert v in tuple(1+81*k for k in (9,18,63,72)) and len(p)==81 and min(p)>=0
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
    M=18
    ratio=Q(M*M*mass,B**3)*Q(vmax,H**2)**(2*n)
    print('v',v,'base',float(L),'n',n,'mass',float(ratio),'implied',float(L)*float(ratio)**(1/(48*n+24)),flush=True)
    target=Q("2.68814")
    print("Exact triangle test at",target,"with M =",M,flush=True)
    assert ratio*(L/target)**(48*n+24)<1

def eight(d,p,scale,L,vset=(1,),mesh=24):
    W,g=weights(mesh,d)
    assert 0<int(W.min())<=int(W.max())<=270*S
    assert sum(p)<=17*scale and min(p)>=0
    assert 270*S*17*scale+scale<2**63
    assert (270*S*17+1)*17*scale+scale*S<2**63
    nz=[(j,p[j]) for j in range(-40,41) if p[j]]
    for v in vset:
        best=Q(0)
        for row,gi in zip(W,g):
            hi=(sum(w*np.roll(row,-81*v*b) for b,w in nz)+scale-1)//scale
            for k in range(81):
                if v==1 and k in (0,9,18,27,54,63,72):continue
                vals=sum(w*np.roll(hi,-(v+81*k)*a) for a,w in nz)
                den=scale*(S//100)
                vals=(vals+den-1)//den
                z=Q(cube(vals)*S**3,q*(100*int(gi))**3)
                if z>best: best=z
        print('ordinary 8-trit lifts of',v,'upper (display)',float(best)**(1/24),flush=True)
        assert best<L**24
if __name__=="__main__":
    eight(237,P,2000000,Q("2.68814"))
    w,c=weights(24,237)
    for k in (9,18,63,72):
        certify(w,c,P,2000000,Q("2.693"),33,1+81*k)
    print("All extra lifts passed at T=2.68814.")
