"""Generate independently bounded factors for the 46-trit/leading scan."""
N=3**47+1
S=3**36
def times(a,b):
    l,h=a[0]*b[0],a[1]*b[1]
    # This integer estimate chooses only how much precision to keep.
    # Validity follows from outward rounding and the final assertion.
    d=max(0,(h.bit_length()*63093)//100000-240)
    q=3**d
    return l//q,(h+q-1)//q,a[2]+b[2]+d
def factor(n):
    x,y=(1,1,0),(2,2,0)
    m=n
    while m:
        if m&1:x=times(x,y)
        y=times(y,y)
        m//=2
    l,h,_=x
    q=1
    while 3*q<=l:q*=3
    v=l*S//q
    assert S<=v<3*S and h*S<=(v+1)*q
    z=pow(2,n,3**46)
    return '{%dULL,%dULL,%dULL}'%(z%3**23,z//3**23,v)
if not __debug__:raise RuntimeError('enable assertions')
with open('factors.h','w') as f:
    print('static const Z seed='+factor(N)+';',file=f)
    print('static const Z fac[37][3]={',file=f)
    for i in range(37):
        print('{'+','.join(factor(2*j*3**i) for j in range(3))+'},',file=f)
    print('};',file=f)
