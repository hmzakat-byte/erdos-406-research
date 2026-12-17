"""Check the numbers printed in Sections 13 and 14 of the 17 December draft."""
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

def read(path):
    return [tuple(map(int, row.split())) for row in
            (Path(__file__).parent / path).read_text().splitlines()]

def maximum(rows, columns):
    return tuple(max(row[i] for row in rows) for i in columns)

def trits(x, k):
    for _ in range(k):
        x, d = divmod(x, 3)
        yield d

def first(n, k):
    return list(trits(pow(2, n, 3**(k+1)), k+1)).index(2)

centers = [0, 2, 8, -1, -3]
assert sorted(n % 27 for n in range(54)
              if 2 not in trits(pow(2, n, 81), 4)) == [0, 2, 8, 15, 18, 20, 24, 26]
for path, maxima, counts in [
    ('stops/results.txt', [(103,72), (100,68), (97,66), (100,68), (98,66)],
     (43_778_048, 13_066_513_894, 100_736_614, 924_587, 1_322_939)),
    ('stops/fraction.txt', [(96,65), (102,70), (99,67), (110,80), (98,66)],
     (43_778_048, 13_065_663_758, 100_695_396, 924_683, 1_321_884)),
]:
    data = read(path)
    jobs = [row for row in data if row[1] <= 68 + (row[0] == -3)]
    assert len(data) == 633 and len(jobs) == 334
    assert [maximum([r for r in data if r[0] == a], (7,9)) for a in centers] == maxima
    assert tuple(sum(r[i] for r in jobs) for i in range(3,7)) + (sum(r[6] for r in data),) == counts

signed, recoded = read('twist/rows.txt'), read('twist/recode.txt')
assert (len(signed), len(recoded)) == (1186, 5337)
assert [maximum([r for r in data if r[2] == j], (6,8,10))
        for data, modes in ((signed, (1,2)), (recoded, range(9))) for j in modes] == [
    (102,111,53), (104,108,53), (77,78,40), (83,83,46), (86,93,53),
    (78,93,43), (84,94,47), (92,99,50), (83,84,41), (74,89,44), (92,96,51)]
assert sum(r[4] for r in signed+recoded) == 6_524_164_658
assert sum(r[5] for r in signed+recoded) == 2_281_197_994

small = read('stops/small.txt')
assert [row[0] for row in small] == list(range(3,25))
assert all(total == 2**(m-1) and m <= f < 4*m for m,total,f in small)
assert max(row[2] for row in small) == 67
assert 25+72 < 4*25

n = 3**86 * 521449968275774
assert 3**116 <= n < 3**117 and first(n,189) == 117+72 == 86+103
assert first(201015414581294,98) == 98
u = 7332976262
n = 8 + 3**30 * u
assert 3**50 <= n < 3**51 and first(n,104) == 51+53
y = pow(2,n,3**52) // 3**31
assert y == 172248211 and 2 not in trits(y,21)

def balanced_weight(x, k):
    cost = 0
    for _ in range(k):
        d = (x + 1) % 3 - 1
        cost += d != 0
        x = (x - d) // 3
    return cost

assert [balanced_weight(b*(y-u),21) for b in (1,2)] == [12,11]
assert [sum(p[t] != z for t,z in zip(trits(y,21),trits(u,21)))
        for p in ((j//3,j%3) for j in range(9))] == [12,11,9,16,15,13,18,17,15]
print("All table entries, totals, short lengths and selected witnesses match.")
