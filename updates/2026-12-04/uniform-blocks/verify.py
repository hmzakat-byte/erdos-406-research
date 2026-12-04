"""Exact rational certificates and finite consistency tests for the interval bounds.

Run with Python 3.8 or newer. No files, packages or numerical libraries are needed.
Bounds printed as decimals are rounded outwards by integer arithmetic.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, isqrt


if not __debug__:
    raise SystemExit("Run without -O. These checks require assertions.")


def floor_decimal(x, places=12):
    """Format a nonnegative rational, rounding down."""
    assert x >= 0
    n = x * 10**places // 1
    return f"{n // 10**places}.{n % 10**places:0{places}d}"


def atan_bounds(d):
    # Alternating partial sums for arctan(1/d).
    terms = [Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(9)]
    return sum(terms[:-1]), sum(terms)


def check_pi():
    # Machin's identity. Two doublings give tan(4 atan(1/5)) = 120/119.
    # This angle is in (0, 4/5), and subtracting atan(1/239) gives tan = 1.
    x, y = Q(1, 5), Q(1, 239)
    for _ in range(2):
        x = 2*x / (1-x*x)
    assert x == Q(120, 119) and (x-y)/(1+x*y) == 1
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    assert Q("3.14159") < 16*a-4*d < 16*b-4*c < Q("3.14160")
    print("Machin bounds give 3.14159 < pi < 3.14160")


def log_bounds(x):
    # log(x) = 2 atanh(z). Bound the tail by a geometric progression.
    z = (Q(x)-1)/(Q(x)+1)
    assert 0 < z < 1
    n = 110
    lo = sum(2*z**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def exponent(label, x, d2, prefix):
    # log(x)/log(D), avoiding square roots by using log(D^2).
    a, b = log_bounds(x)
    c, d = log_bounds(d2)
    lo, hi = 2*a/d, 2*b/c
    assert Q(prefix) < lo < hi < Q(prefix) + Q(1, 10**len(prefix.split(".")[1]))
    assert floor_decimal(lo, 15) == floor_decimal(hi, 15)
    print(" ", label, floor_decimal(lo, 15) + "...")
    return lo, hi


# Polynomials in ascending powers. The input to compose may itself be a polynomial.
def add(*ps):
    out = [Q(0)] * max(map(len, ps))
    for p in ps:
        for i, c in enumerate(p):
            out[i] += c
    return out


def mul(p, q):
    out = [Q(0)] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def compose(p, x):
    out = [Q(p[-1])]
    for a in reversed(p[:-1]):
        out = add(mul(out, x), [a])
    return out


def bernstein(p):
    n = len(p)-1
    b = [sum(p[i]*Q(comb(j, i), comb(n, i)) for i in range(j+1))
         for j in range(n+1)]
    # Independently reconstruct every monomial coefficient using the binomial theorem.
    assert all(sum(b[j]*comb(n,j)*comb(n-j,i-j)*(-1)**(i-j)
                   for j in range(i+1)) == p[i] for i in range(n+1))
    return b


def polynomial_check(f, rho, pi_low, degree, margin):
    # Reflect to x = z/2, 0 <= z <= 1. Each child is folded into [0, 1/2].
    x = [Q(0), Q(1,2)]
    children = [[0, Q(1,6)], [Q(1,3), Q(1,6)], [Q(1,3), -Q(1,6)]]
    weight_coeffs = bernstein(compose(f, x))
    assert 1 <= min(weight_coeffs) <= max(weight_coeffs) < Q(3,2)
    # The omitted tail starts negative and decreases in magnitude term by term.
    # cos(pi*y) <= cos(pi_low*y) on the folded interval by monotonicity.
    assert degree % 4 == 0 and degree >= 4 and 0 < pi_low <= Q("3.14159")
    assert (pi_low/2)**2 < (degree+3)*(degree+4)
    cosine = [Q(0) if j % 2 else (-1)**(j//2)*pi_low**j/factorial(j)
              for j in range(degree+1)]
    weighted = mul(cosine, f)
    negatives = [mul([-1], compose(weighted, y)) for y in children]
    for i, j in combinations(range(3), 2):
        p = add(mul([2*rho], compose(f, x)), negatives[i], negatives[j])
        assert len(p) == degree + len(f)
        b = bernstein(p)
        assert min(b) > margin
        print(f"  pair {i},{j} minimum Bernstein coefficient >= {floor_decimal(min(b))}")
    if rho == Q(".79705"):
        # Replacing rho by rho' costs 2(rho-rho') f(x). This strict saving
        # yields an exponential margin at the depth defined by either weight.
        stronger = Q(".79704")
        assert 0 < stronger < rho < Q(4,5)
        assert 2*(rho-stronger)*Q(3,2) < margin
        print("  1 <= f < 1.5 and the pair bounds also hold with rho = 0.79704")
    return compose(f, [Q(1,3)])[0]/(2*rho)


def common_bounds(rho, c, alpha_prefix, depth_prefix):
    # D = 3 sqrt(rho), A = 2 sqrt(rho). Bound both by squaring.
    d, lo, hi = Q("2.678"), Q("1.785"), Q("1.789")
    assert d*d < 9*rho and lo*lo < 4*rho < hi*hi
    b, clean_error, hit_error = Q(".746"), Q(".794"), Q("1.16")
    assert c < b
    print("  primitive prefactor", c, "< 0.746")
    assert Q(2,3)*b*d/(d-1) < clean_error
    assert clean_error/3 + Q(2,3)*b*hi < hit_error
    # The triangle radius m = ceil(7 D^k / 2) yields a positive first-hit count.
    # Its 2m-1 positive positions fit among floor(N/2) even exponents when
    # N >= 14 D^k + 4, since 2m-1 < 7 D^k + 1.
    assert hit_error < Q(7,6)
    # On the two endpoints t = 1,D of the convex function of log(t),
    # t^alpha is 1,3/2 and t^(alpha-1) is 1,1/A respectively.
    upper = Q("2.60")
    assert Q(4,3)*(1+clean_error) < upper
    assert Q(4,3)*(Q(3,2)+clean_error/lo) < upper
    alpha_lo, alpha_hi = exponent("alpha", Q(3,2), 9*rho, alpha_prefix)
    exponent("depth factor", 3, 9*rho, depth_prefix)
    # If L = 1, no partial end blocks occur. If L >= 3, then
    # N^(1-alpha) > N^alpha >= 9, which also pays for both end blocks.
    assert 0 < alpha_lo < alpha_hi < Q(5,12) < Q(1,2)
    assert upper + Q(2,9) < 3


def original():
    print("Quadratic weight")
    rho = Q(4,5)
    c = polynomial_check([1, Q(17,20), -Q(17,20)], rho, Q("3.1415"), 8, Q(".003"))
    assert c == Q(107,144) < 1
    common_bounds(rho, c, "0.410788719169", "1.113036")


def improved():
    print("Reflected quartic weight")
    rho = Q(".79705")
    f = list(map(Q, ["1", ".8159", "-.6796", "-.2699", ".1321"]))
    c = polynomial_check(f, rho, Q("3.14159"), 12, Q(".00005"))
    common_bounds(rho, c, "0.41155891476644", "1.115123526616")
    print("Both weights pass the common bounds 0.794, 1.16, 2.60 and 14 D^k + 4")


def mass_test():
    # Sum the primitive Ramanujan kernel q*1_(q|a-b) - (q/3)*1_(q/3|a-b)
    # over [0,m)^2. Compare it to the three-piece formula for m times the mass.
    for r in range(1, 6):
        q = 3**r
        h = q//3
        for m in range(1, 3*q+2):
            def pairs(mod):
                return sum(v*v for v in Counter(j % mod for j in range(m)).values())
            d = m % q
            total = q*pairs(q)-h*pairs(h)
            assert total == 2*h*min(d,h,q-d) <= 2*h*m
    print("Primitive triangle mass tests passed through modulus 243")


def clean(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def tree_test():
    # Direct modular powers test the lifting rule and the low-conductor identity
    # for the first-hit set by comparing multiplicities before Fourier transform.
    for g in (-2, 4):
        prev = {0}
        for k in range(8):
            q = 3**k
            nxt = {s for s in range(3*q) if clean(pow(g,s,9*q))}
            hit = {s for s in range(3*q) if s % q in prev} - nxt
            assert len(prev) == 2**k
            assert Counter(s % q for s in nxt) == {s:2 for s in prev}
            assert Counter(s % q for s in hit) == {s:1 for s in prev}
            assert all(pow(g,s,9*q)//(3*q) == 2 for s in hit)
            prev = nxt
    print("Lift and first-hit projection tests passed for both generators, k = 0,...,7")


def ceil_sqrt(x):
    n = isqrt(x.numerator//x.denominator)
    return n + (n*n < x)


def interval_test():
    # Direct powers of two, including odd exponents. For fixed k and N, check
    # all starts modulo the period. Compare to the stronger small-case bound
    # (13/5) N^(7/12), using alpha < 5/12. Check the first-hit gap independently.
    for k in range(7):
        q = 3**k
        residues = [pow(2,n,9*q) for n in range(6*q)]
        hit = [n for n,x in enumerate(residues) if clean(x % (3*q)) and x//(3*q) == 2]
        gap = max(b-a for a,b in zip(hit,hit[1:] + [hit[0]+6*q]))
        period = 2*q
        indicators = [clean(x % (3*q)) for x in residues[:period]]
        for rho in (Q(4,5), Q(".79705")):
            d2 = 9*rho
            assert gap <= ceil_sqrt(14**2*d2**k)+4
            start, stop = ceil_sqrt(d2**k), ceil_sqrt(d2**(k+1))
            prefix = [0]
            for j in range(period+stop):
                prefix.append(prefix[-1] + indicators[j % period])
            for n in range(start, stop):
                worst = max(prefix[j+n]-prefix[j] for j in range(period))
                assert (5*worst)**12 <= 13**12*n**7
    print("All cyclic interval starts and first-hit gaps passed for both weights, k = 0,...,6")


if __name__ == "__main__":
    check_pi()
    original()
    improved()
    mass_test()
    tree_test()
    interval_test()
    print("PASS")
