"""A squared binary-tree estimate and the resulting nearest-grid margin."""
from fractions import Fraction as Q
from itertools import combinations
from transfer import weight_upper,log_bounds
if not __debug__:raise RuntimeError("Enable assertions")
A=Q('3.1881')
B=Q('5.33')
T=Q('2.69375')
def g(x):return 1+Q(7,5)*x*(1-x)
Lchild=4*Q(22,7)*g(Q(1,2))+4*Q(7,5)
assert 2*Lchild/3+B*Q(7,5)<24
m=1024
margin=Q(1)
for i in range(m+1):
    x=Q(i,m)
    y=[(x+j)/3 for j in range(3)]
    t=[weight_upper(z)**2*g(z) for z in y]
    margin=min(margin,B*g(x)-max(a+b for a,b in combinations(t,2)))
assert margin>Q(24,2*m)
print("Squared transfer verified, margin after interpolation above",int((margin-Q(24,2*m))*10**6),"millionths.")
assert 3*A*B*T**3<10**3
l2,h2=log_bounds(Q(2))
l3,h3=log_bounds(Q(3))
l5,h5=log_bounds(Q(5,4))
al=l2/h3
Delta=al-(3*h2+h5)/(4*l3)
assert Delta>Q('.1069')
mu=Q('4.12')
xi=Q('.009')
u=Q('.0254')
assert (1-al/2)*u<min(Delta,2*xi,Delta*(1-xi-mu*Q('.035'))/(1+mu))
print("Primitive bound 10^(j/4), Delta > .1069 and progression spacing through u=.0254 verified.")
