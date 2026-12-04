"""Exact balanced-ternary weight test for the exponents of powers of two.

Python 3.10+, standard library. Run "python signed.py" for ten tail digits,
"python signed.py --strong" for total weight twelve, or add "--anchor 0"
to check just one row. Here a weight counts nonzero balanced trits.
"""

import argparse


K = 125
P = [3**i for i in range(3*K + 10)]
# a : (minimum valuation, balanced weight of the anchor)
ANCHORS = {0: (2, 0), 2: (2, 2), 8: (3, 2), -1: (3, 1), -3: (2, 1)}


def clean(x):
    while x:
        x, d = divmod(x, 3)
        if d == 2:
            return False
    return True


def balanced(x):
    while x:
        x, d = divmod(x + 1, 3)
        yield d - 1


def check_partition():
    # The first four powers' trits are determined by n modulo 27.
    for n in range(27):
        if clean(pow(-2, n, 81)):
            choices = [a for a, (r, _) in ANCHORS.items() if (n-a) % P[r] == 0]
            if len(choices) != 1:
                raise ArithmeticError(("bad anchor partition", n))
    for a, (r, wt) in ANCHORS.items():
        if 2*abs(a) >= P[r] or sum(map(abs, balanced(a))) != wt:
            raise ArithmeticError(("bad balanced anchor", a))


def check_row(a, r, budget):
    """Return latest failure index relative to r+1, visits and a witness.

    A branch holds the actual value of (-2)^(a+3^r v) modulo m, including
    negative v via modular inversion. Its trits already read must be clean.
    A recursive call consumes one nonzero balanced trit. Zero choices
    continue inside the loop. Every unexamined higher trit may be arbitrary.
    """
    m = P[r+1+K]
    y = pow(-2, a, m)
    if not clean(y % P[r+1]):
        raise ArithmeticError(("unexpected low trits", a, r))
    plus = pow(-2, P[r], m)
    minus = pow(plus, -1, m)
    children = []
    for i in range(K):
        # Adding d at i changes output trit r+1+i by -d (mod 3).
        # Thus the surviving NONZERO d depend only on the old trit.
        p, b = (1, plus), (-1, minus)
        children.append(((b,), (p,), (p, b)))
        plus, minus = plus**3 % m, minus**3 % m

    latest, visits, witness = -1, 0, None

    def visit(y, w, i, left, v):
        nonlocal latest, visits, witness
        visits += 1
        while True:
            if i >= K:
                raise ArithmeticError(("precision exhausted", a, r, v))
            digit = w % 3
            if left:
                for d, mul in children[i][digit]:
                    z = y * mul % m
                    visit(z, z // P[r+2+i], i+1, left-1, v+d*P[i])
            if i == 0:
                # v must be a unit, so there is no zero choice here.
                return
            if digit == 2:
                if i > latest:
                    latest, witness = i, v
                return
            w //= 3
            i += 1

    visit(y, y // P[r+1], 0, budget, 0)
    # Rejected nonzero choices never increase the maximum. At i=0 at
    # least one nonzero choice survives. At i>0 at least the zero choice
    # survives if a nonzero choice was rejected, and must die later.
    if latest < 1 or not witness or witness % 3 == 0:
        raise ArithmeticError(("missing witness", a, r))
    if sum(map(abs, balanced(witness))) > budget:
        raise ArithmeticError(("bad weight", a, r))
    q = P[r+1+latest]
    x = pow(-2, a + witness*P[r], 3*q)
    if x // q != 2 or not clean(x % q):
        raise ArithmeticError(("bad witness", a, r))
    return latest, visits, witness


def verify(a, budget):
    # At relative trits 0..r the output is c + (-2)^a U v modulo
    # 3^(r+1), where U=log(-2)/3 and c is the tail of (-2)^a above
    # position r. For r>=5, c depends only on a and the parity of r.
    # Thus two large test values give the bound for all r at or above
    # the larger of their latest indices. Test all smaller r directly.
    rows = {r: check_row(a, r, budget) for r in (K, K+1)}
    stable = tuple(rows[r][0] for r in (K, K+1))
    cutoff = max(5, *stable)
    for r in range(ANCHORS[a][0], cutoff):
        rows[r] = check_row(a, r, budget)
    r = max(rows, key=lambda j: rows[j][0])
    i, _, v = rows[r]
    visits = sum(row[1] for row in rows.values())
    print(f"a={a} budget={budget} stable={stable} rows={len(rows)} "
          f"visits={visits} latest={i} r={r} v={v}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strong", action="store_true")
    parser.add_argument("--anchor", type=int, choices=list(ANCHORS))
    args = parser.parse_args()
    check_partition()
    for a, (_, wt) in ANCHORS.items():
        if args.anchor is None or args.anchor == a:
            verify(a, 12-wt if args.strong else 10)
