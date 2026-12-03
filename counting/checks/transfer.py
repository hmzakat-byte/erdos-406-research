"""Exact rational certificate for the two transfer inequalities in the note."""

from fractions import Fraction as Q
from itertools import combinations


LAMBDA = Q(31881, 10000)
B = Q(25933, 10000)
MESH = 2048


def g(x):
    t = x * (1 - x)
    return 1 + t * (8160 + t * (1347 + 99 * t)) / 10000


def f(x):
    z = min(x, 1 - x)
    return 1 + z * (33 + z * (-502546 + z * (2064 + 56375*z))) / 1000000


def atan_sum(x, last):
    return sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(last+1))


# Machin's identity and alternating series, with a lower endpoint for pi.
pi_low = Q(314159265, 100000000)
assert pi_low < 16 * atan_sum(Q(1, 5), 7) - 4 * atan_sum(Q(1, 239), 2)


def weight_upper(x):
    # Cosine decreases on [0, pi/2]. Degree 12 ends with a positive term.
    z = pi_low * min(x, 1 - x)
    term = Q(1)
    total = term
    for j in range(1, 7):
        term *= -z*z / (2*j * (2*j-1))
        total += term
    return 2 * total


def certify_transfers():
    # Each individual difference has |second derivative| <= 24 on
    # [0,1/2], using the one-sided formula at the endpoints. Reflect for
    # the other half. Linear interpolation loses at most 24/(8*MESH^2).
    loss = Q(24, 8 * MESH**2)
    gap_pair = gap_full = Q(1)
    for i in range(MESH//2 + 1):
        x = Q(i, MESH)
        children = [(x+j)/3 for j in range(3)]
        w = [weight_upper(y) for y in children]
        terms = [v*g(y) for v, y in zip(w, children)]
        worst = max(a+b for a, b in combinations(terms, 2))
        full = Q(2, 3) * sum(v*f(y) for v, y in zip(w, children))
        gap_pair = min(gap_pair, LAMBDA*g(x) - worst)
        gap_full = min(gap_full, B*f(x) - full)
    assert min(gap_pair, gap_full) > loss
    print("Certified minimum margins after interpolation, rounded down in 1e-9 units:",
          int((gap_pair-loss)*10**9), int((gap_full-loss)*10**9))


def log_bounds(x):
    # log x = 2 atanh((x-1)/(x+1)), x >= 1.
    assert x >= 1
    t = (x-1)/(x+1)
    n = 50
    lo = sum(2*t**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


if __name__ == "__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    certify_transfers()
