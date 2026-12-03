"""Check modified ordinary estimates for the nonexceptional slopes.
Dependencies: shared_small.py, shared_ordinary.py, higher_cert.py,
transfer.py, plus lead_triangle.py. Python and NumPy with assertions."""
import shared_small as s
from shared_ordinary import cube
from lead_triangle import Q,np,q,S,weights,P,clean
if not __debug__: raise RuntimeError("Enable assertions")

def four(d,p,scale,L):
    m=s.m
    # Same four-digit interpolation and integer upper bounds as shared_small.py
    den=1000*(m*81)**2
    num=den-d*np.minimum(s.i,m*81-s.i)**2
    assert d<500 and int(num.min())>0 and s.S*den+den<2**63 and 17*s.S*(s.S+1)+s.S<2**63
    gup=(num*s.S+den-1)//den
    X=(s.W*gup+s.S-1)//s.S
    X+=(41*s.S+8*m*m-1)//(8*m*m)
    assert int(X.max())<=18*s.S and 18*s.S*sum(p)<2**63
    best=Q(0)
    for t in range(2,41):
        if not t%3 or t in (2,26,28):continue
        mat=np.array(p,dtype=np.int64)[(np.subtract.outer(np.arange(81),np.arange(81))*pow(t,-1,81))%81]
        for u,row in enumerate(X@mat):
            g=Q(1)-Q(d*u*u,1000*m*m)
            z=Q(sum(int(x)**3 for x in row),81)/(s.S*scale*g)**3
            if z>best: best=z; where=(u,t)
    print('remaining four-trit upper bound (display)',float(best)**(1/12),'at',where,flush=True)
    assert best<L**12

def eight(d,p,scale,L,vset=(2,26,28),mesh=24):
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
                if v==1 and k in (0,27,54):continue
                vals=sum(w*np.roll(hi,-(v+81*k)*a) for a,w in nz)
                den=scale*(S//100)
                vals=(vals+den-1)//den
                z=Q(cube(vals)*S**3,q*(100*int(gi))**3)
                if z>best: best=z
        print('ordinary 8-trit lifts of',v,'upper (display)',float(best)**(1/24),flush=True)
        assert best<L**24
if __name__=='__main__':
    for d,p,scale,L in [(203,clean,1,Q('2.68312')),(235,P,2000000,Q('2.69058'))]:
        four(d,p,scale,L)
        eight(d,p,scale,L)
    eight(201,clean,1,Q("2.68312"),(1,),48)
    eight(239,P,2000000,Q("2.69058"),(1,),48)
    print("All ordinary tests at U=2.68312 and T=2.69058 passed.")
