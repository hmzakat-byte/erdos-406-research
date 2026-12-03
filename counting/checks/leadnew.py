"""Check all numerical inequalities in leadnew.md, beside transfer.py."""
from fractions import Fraction as Q
from transfer import log_bounds
if not __debug__: raise RuntimeError("Enable assertions")

def l3(x):
    a,b=log_bounds(x)
    c,d=log_bounds(Q(3))
    return a/d,b/c

al,ah=l3(Q(2))
gl,gh=l3(Q('3.1881'))
dl,dh=al-gh/2,ah-gl/2
assert dl>Q('.10325')
mu,xi=Q('4.12'),Q('.02')
assert (1+mu)/(2*mu)>dh
assert (1-al/2)*Q('.028') < min(dl,2*xi,dl*(1-xi)/(1+mu))
print("Leading-digit spacing comparisons passed.")
