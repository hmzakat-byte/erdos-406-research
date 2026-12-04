"""Force twelve nonzero ternary trits in s>4 where 4^s is clean, with --bound 11.

Run "python ordinary.py" in the same directory as signed.py, or add
"--balanced" to test balanced trits of s instead. No third-party packages.
"""

import argparse
from signed import check_partition, ANCHORS, K, P, clean


def verify_row(a, r, tail_budget, signed):
    # Write 2s = a + 3^r(e + 2v). The first r trits of s represent h.
    # All the anchors give the same low digits in ordinary and balanced
    # ternary, because h has only 0s and 1s.
    e = int(a < 0)
    h = (a + e * P[r]) // 2
    if not 0 <= h < P[r] or not clean(h) or 2*h != a + e * P[r]:
        raise ArithmeticError(("bad prefix", a, r))
    m = P[r+1+K]
    y = pow(4, h, m)
    if not clean(y % P[r+1]):
        raise ArithmeticError(("bad low trits", a, r))
    digits = (1, -1 if signed else 2)
    multipliers = []
    p = pow(4, P[r], m)
    b = pow(p, digits[1], m)
    for i in range(K):
        multipliers.append(((1, p), (digits[1], b)))
        p, b = p**3 % m, b**3 % m

    latest, count, witness = -1, 0, None

    def visit(y, w, i, left, v):
        nonlocal latest, count, witness
        count += 1
        while True:
            if i == K:
                raise ArithmeticError(("precision exhausted", a, r, v))
            digit = w % 3
            if left:
                for d, mul in multipliers[i]:
                    if not i and (e+2*d) % 3 == 0:
                        continue  # Require the exact valuation r.
                    u = v + d*P[i]
                    if (digit+d) % 3 == 2:
                        if i > latest:
                            latest, witness = i, u
                    else:
                        z = y * mul % m
                        visit(z, z // P[r+2+i], i+1, left-1, u)
            if not i and not e:
                return
            if digit == 2:
                if i > latest:
                    latest, witness = i, v
                return
            w //= 3
            i += 1

    visit(y, y // P[r+1], 0, tail_budget, 0)
    if latest < 0 or (e+2*witness) % 3 == 0:
        raise ArithmeticError(("missing witness", a, r))
    q = P[r+1+latest]
    x = pow(4, h + P[r]*witness, 3*q)
    if x // q != 2 or not clean(x % q):
        raise ArithmeticError(("bad witness", a, r))
    return latest, count, witness


def verify(a, signed, bound):
    first = ANCHORS[a][0]
    rows = {}
    if a >= 0:
        # h=0,1,4 has weight 0,1,2. For r large the shifted law
        # is simply 2 g^a U v modulo 3^(r+1), independent of r.
        budget = bound - {0: 0, 2: 1, 8: 2}[a]
        rows[K] = verify_row(a, K, budget, signed)
        cutoff = max(5, rows[K][0])
        for r in range(first, cutoff):
            rows[r] = verify_row(a, r, budget, signed)
    else:
        # h=(3^r-1)/2 or (3^r-3)/2 has r or r-1 nonzero trits.
        last = bound + int(a == -3)
        for r in range(first, last+1):
            rows[r] = verify_row(a, r, last-r, signed)
    r = max(rows, key=lambda j: rows[j][0])
    i, _, v = rows[r]
    stable = rows[K][0] if K in rows else None
    visits = sum(row[1] for row in rows.values())
    print(f"balanced={signed} bound={bound} a={a} stable={stable} "
          f"rows={len(rows)} visits={visits} latest={i} r={r} v={v}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--balanced", action="store_true")
    parser.add_argument("--anchor", type=int, choices=list(ANCHORS))
    parser.add_argument("--bound", type=int, choices=(10, 11, 12), default=10)
    args = parser.parse_args()
    check_partition()
    for a in ANCHORS:
        if args.anchor is None or args.anchor == a:
            verify(a, args.balanced, args.bound)

