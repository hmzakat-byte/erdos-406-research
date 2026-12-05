"""Short integer certificate for the extremal witness and the dyadic lower bound."""
from ends import leading,ternary
from fractions import Fraction
if not __debug__:raise RuntimeError('enable assertions')
n=26589545242573859173826
left,head,length,precision=leading(n)
tail=ternary(pow(2,n,3**57)).zfill(57)
assert left==56 and head.index('2')==55 and tail[::-1].index('2')==56
assert length==16776135227474243430763
L=length-55-56
r=8*10**19
assert 2**19<3**12
d=12*((r+18)//19)
assert L//d>=332
assert 2*d*Fraction(3,4)**166<Fraction(1,5)
# (1+2*rho**p)**d - 1 <= t/(1-t) < 1/4 when t=2*d*rho**p<1/5.
assert 3**54>10**25
print('n',n,'length',length)
print('leading 56',head[:56])
print('trailing 57',tail)
print('free middle',L,'dyadic bits',r,'strict lower count 2^',L-r-1)
