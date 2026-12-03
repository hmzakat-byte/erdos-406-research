"""Bound logs using 64 terms of 2*atanh((x-1)/(x+1)) and a geometric tail."""
from fractions import Fraction as F
def bounds(x,m=64):
    z=F(x-1,x+1)
    a=2*sum(z**i/i for i in range(1,2*m,2))
    return a,a+2*z**(2*m+1)/((2*m+1)*(1-z*z))
a,b=bounds(2)
c,d=bounds(3)
B=4*3**45
D=(B*a)//d
assert D == (B*b)//c and B*a>D*d and B*b<(D+1)*c
print('inclusive exponent',B,'inclusive degree',D)
assert pow(2,B,3**47)==1+2*3**46
print('endpoint confirmed by direct modular powering')
