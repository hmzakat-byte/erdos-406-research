"""Write certified rational rotation bounds. Uses only integer arithmetic."""
Q=83130157078217
p=52449289519716
D=2**28
P=3**15
T=3**14
F=2**180
def logbounds(a,b):
    # 0 <= z=(a-b)/(a+b) <= 1/2. Integer intervals scaled by F.
    assert b<=a<=3*b
    z=(a-b)*F//(a+b)
    y=z
    s=0
    for i in range(96):
        s+=2*y//(2*i+1)
        y=y*z//F*z//F
    # floor multiplication by z twice loses <4 units per iteration
    # including replacement by the rounded z, and contracts old error by 1/4.
    # An error <=6 in each odd power gives <13 per term. Tail <1 unit.
    return s,s+1400

def cleanwords(L):
    vals=[0]
    for _ in range(L):
        vals=[x*3+b for x in vals for b in (0,1)]
    return vals

if __name__=='__main__':
    lo,hi=logbounds(3,1)
    a,b=logbounds(2,1)
    assert (1<<128)*a//hi == (1<<128)*b//lo == 214694269906139964571946863620261224770
    assert b*Q < p*lo and (8*p*Q-1)*hi < 8*a*Q*Q
    assert (p*Q-1)*hi < a*Q*Q and b*Q*Q < (p*Q+1)*lo
    assert Q*F<2*P*P*lo and Q*F*10<13*T*P*lo
    assert T*20<D
    print(Q,p,pow(p,-1,Q))
    for r in cleanwords(15):
        w=P+r
        a,b=logbounds(w,P)
        I=Q*a//hi
        V=Q*D*F//(T*w*hi)
        assert Q*b<(I+1)*lo and Q*D*F<(V+1)*T*w*lo
        print(I,V)
