"""Certify both ends of 2**n for the survivors of the 72-trit sieve.

Run python ends.py [directory] after all parts have finished. No dependencies.
The script checks the part records and writes ends.md on success. Completeness
of the list still relies on the upstream sieve and its coverage argument.
"""

import argparse
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path


BASE = 3**47 + 1
R, U = 3**23, 3**14
JOBS = 128
LOW, HIGH, TAIL = 72, 72, 180
MOD_LOW, MOD_TAIL = 3**LOW, 3**TAIL


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ternary(x):
    s = []
    while x:
        x, d = divmod(x, 3)
        s.append("012"[d])
    return "".join(reversed(s)) or "0"


class Enclosure:
    """(a, b, e) represents the closed interval [a,b] * 3**e."""

    def __init__(self, precision):
        self.p = precision
        self.powers = [3**i for i in range(2 * precision + 4)]

    def mul(self, x, y):
        a, b, e = x
        c, d, f = y
        lo, hi = a * c, b * d
        # The rounded upper mantissa may equal 3**p. The table includes
        # its square, so bisect_right always returns the exact digit length.
        drop = max(0, bisect_right(self.powers, hi) - self.p)
        m = self.powers[drop]
        return lo // m, (hi + m - 1) // m, e + f + drop

    @lru_cache(maxsize=16384)
    def chunk(self, i, v):
        """Enclose 2**(v * 256**i) by products of smaller powers."""
        if v == 1:
            if i == 0:
                return 2, 2, 0
            t = self.chunk(i - 1, 128)
            return self.mul(t, t)
        if v % 2:
            return self.mul(self.chunk(i, v - 1), self.chunk(i, 1))
        t = self.chunk(i, v // 2)
        return self.mul(t, t)

    def prefix(self, n, width):
        a = (1, 1, 0)
        i = 0
        while n:
            n, v = divmod(n, 256)
            if v:
                a = self.mul(a, self.chunk(i, v))
            i += 1
        lo, hi, scale = a
        length = bisect_right(self.powers, lo)
        if length < width or length != bisect_right(self.powers, hi):
            return None
        unit = self.powers[length - width]
        if lo // unit != hi // unit:
            return None
        return lo // unit, length + scale


@lru_cache(maxsize=8)
def arithmetic(p):
    return Enclosure(p)


def leading(n):
    # First certify all 72 leading trits. Resolve boundary crossings by
    # tightening bounds. Extend the prefix itself if it has no digit 2.
    width, p = HIGH, HIGH + 80
    while width <= 2304 and p <= 8192:
        ans = arithmetic(p).prefix(n, width)
        if ans is None:
            p *= 2
            continue
        value, length = ans
        digits = ternary(value)
        require(len(digits) == width, "incorrect prefix width")
        if "2" in digits:
            return digits.index("2") + 1, digits, length, p
        width *= 2
        p = max(p, width + 80)
    raise ValueError(f"no certified leading witness for n={n}, inspect further")


def trailing(n):
    low = pow(2, n, MOD_LOW)
    require("2" not in ternary(low), f"false 72-trit survivor n={n}")
    width = TAIL
    tail = pow(2, n, MOD_TAIL)
    while width <= 2880:
        require(tail % MOD_LOW == low, f"inconsistent residues for n={n}")
        digits = ternary(tail)
        if "2" in digits:
            k = len(digits) - digits.rindex("2")
            return k, digits[-k:]
        width *= 2
        tail = pow(2, n, 3**width)
    raise ValueError(f"no trailing witness for n={n}, inspect further")


def owners():
    # Independent direct powers in the same depth-first order as scan.c.
    # A depth-d prefix fixes r modulo 3**(d-1).
    prefixes = [0]
    for d in range(1, 12):
        next_level = []
        m = 3**d
        for r in prefixes:
            good = []
            for t in range(3):
                s = r + t * (m // 3)
                if pow(2, BASE + 2*s, 3*m) // m != 2:
                    good.append(s)
            require(len(good) == 2, "unexpected branch count")
            next_level.extend(good)
        prefixes = next_level
    require(len(set(prefixes)) == 2048, "bad prefix list")
    return {r: i % JOBS for i, r in enumerate(prefixes)}


def read_part(path, job, owner):
    data = path.read_bytes()
    # Accept plain C stdout and PowerShell's UTF-16 redirection.
    encoding = "utf-16" if data.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig"
    rows = []
    done = None
    for line, raw in enumerate(data.decode(encoding).splitlines(), 1):
        fields = raw.split()
        if not fields:
            continue
        where = f"{path.name}, line {line}"
        require(done is None, f"data after completion at {where}")
        require(all(s.isascii() and s.isdigit() for s in fields[1:]), f"bad number at {where}")
        nums = list(map(int, fields[1:]))
        if fields[0] == "test" and len(nums) == 2:
            r, u = nums
            require(0 <= r < R and 0 <= u < U, f"out of range at {where}")
            require(owner.get(r % 3**11) == job, f"incorrect partition at {where}")
            rows.append(r + R*u)
        elif fields[0] == "done" and len(nums) == 7:
            index, jobs, prefixes, leaves, visits, hits, count = nums
            require((index, jobs, prefixes) == (job, JOBS, 2048), f"bad job metadata at {where}")
            expect = len(range(job, 2048, JOBS)) * 4096
            require(leaves == expect and visits == leaves * 4096, f"bad coverage at {where}")
            require(count == len(rows) and count <= hits <= visits * 4096, f"bad counts at {where}")
            done = leaves, visits, hits, count
        else:
            raise ValueError(f"unexpected record at {where}")
    require(done is not None, f"missing completion record in {path.name}")
    return rows, done


def load(directory):
    owner = owners()
    seen = set()
    totals = [0] * 4
    digest = sha256()
    for job in range(JOBS):
        rows, done = read_part(directory / f"part{job:03}.txt", job, owner)
        for k in rows:
            require(k not in seen, f"duplicate n={BASE+2*k}")
            seen.add(k)
        totals = [a + b for a, b in zip(totals, done)]
        # Normalize line endings and sort locally so parallel order is irrelevant.
        for k in sorted(rows):
            digest.update(f"{BASE+2*k}\n".encode("ascii"))
    require(totals[:2] == [2**23, 2**35], "incorrect global coverage")
    require(len(seen) == totals[-1] and seen, "unexpected survivor count")
    return seen, totals, digest.hexdigest()


def verify(directory):
    seen, (leaves, visits, hits, count), digest = load(directory)
    tops, tails = Counter(), Counter()
    by_tail = {}
    max_top = max_tail = max_p = max_width = 0
    for k in seen:
        n = BASE + 2*k
        b, suffix = trailing(n)
        a, prefix, length, p = leading(n)
        tops[a] += 1
        tails[b] += 1
        by_tail[b] = max(a, by_tail.get(b, 0))
        max_p = max(max_p, p)
        max_width = max(max_width, len(prefix))
        if a > max_top or (a == max_top and n < top_n):
            max_top, top_n, top_len, top_digits = a, n, length, prefix
        if b > max_tail or (b == max_tail and n < tail_n):
            max_tail, tail_n, tail_digits = b, n, suffix
    require(sum(tops.values()) == sum(tails.values()) == count, "missing witness")
    require(min(tails) > LOW, "low-trit check failed")

    summary = (
        f"All {count:,} reported survivors have a 2 among the first "
        f"{max_top} trits from the left. Independently, all have a 2 among "
        f"the first {max_tail} trits from the right. Both maxima are attained."
    )
    scope = (
        f"Assuming the sieve enumerates every survivor, this covers all "
        f"{R*U:,} even exponents from {BASE} through {BASE+2*(R*U-1)} "
        f"inclusive. Each exponent discarded by the initial sieve already has a 2 in its lowest "
        f"{LOW} trits. Every odd exponent has units trit 2 since "
        f"2 is congruent to minus one modulo 3."
    )
    report = [
        "# Two independent digit checks for powers of two",
        "", summary, "", scope, "",
        "## Coverage and reproducibility", "",
        f"Run `python ends.py [directory]` beside the {JOBS} completed part files, "
        "or pass their directory. Each exponent has the form "
        "`n = 3^47 + 1 + 2(r + 3^23 u)`, with `0 <= r < 3^23` and `0 <= u < 3^14`.",
        "",
        "The verifier rebuilds the 2,048 depth-12 prefixes by direct modular "
        "powers in traversal order. It checks each row's partition, bounds "
        "and uniqueness, each job's completion record and the expected "
        "leaf and visit counts. These checks detect incomplete files and "
        "many transcription errors. Completeness of the sieve itself depends "
        "on its enumeration argument and implementation.",
        "",
        "| Stage | Count |", "| --- | ---: |",
        f"| Completed jobs | {JOBS:,} |",
        f"| Depth-24 leaves | {leaves:,} |",
        f"| Lower words visited | {visits:,} |",
        f"| Clean through 48 low trits, as counted by the sieve | {hits:,} |",
        f"| Clean through 72 low trits, checked individually | {count:,} |",
        "| Lacking a leading witness after verification | 0 |",
        "| Lacking a trailing witness after verification | 0 |",
        "",
        "SHA-256 of decimal survivor exponents, one per line with LF, in "
        "ascending job order and then numerical order within each job",
        "", f"`{digest}`", "",
        "## Why the digit checks are exact", "",
        "For each reported exponent the verifier computes `pow(2,n,3**72)` "
        "and checks every trit of the residue. A second modular power starts "
        "at 180 trits and supplies the first 2 from the units end. Its residue "
        "must agree with the first modulo `3^72`. Omitted leading zeroes "
        "in a residue cannot affect the first 2 from the right.",
        "",
        "For the leading digits, store an interval `[a,b] * 3^e`. All "
        "endpoints are nonnegative integers. Multiplication multiplies the "
        "two lower endpoints and the two upper endpoints, and adds the "
        "exponents of 3. To discard k trits, divide the lower product by "
        "`3^k` rounding down, divide the upper product rounding up, and "
        "increase the scale exponent by k. This preserves containment. "
        "Starting from exact powers 1 and 2, repeated multiplication thus "
        "encloses each cached power and finally the whole power.",
        "",
        "Comparisons with integer powers of 3 give both endpoint lengths. "
        "Only equal lengths and equal full prefixes certify a prefix, since "
        "every integer between the endpoints then shares it. The verifier "
        "increases precision if either comparison fails and extends a clean "
        f"prefix if needed. The longest prefix checked was {max_width} trits. "
        f"The maximum working precision setting was {max_p} trits.",
        "",
        "## Extremal witnesses", "",
        "Positions start at 1 at the indicated end. In a tie the example "
        "uses the smallest exponent. The digit strings are written most "
        "significant first.",
        "",
        f"From the left, position **{max_top}** occurs {tops[max_top]:,} "
        f"time(s). For `n = {top_n}`, the expansion has {top_len:,} "
        "trits and begins with", "", f"`{top_digits}`", "",
        f"From the right, position **{max_tail}** occurs {tails[max_tail]:,} "
        f"time(s). For `n = {tail_n}`, the expansion ends with", "",
        f"`{tail_digits}`", "",
        "## First occurrence among the reported survivors", "",
        "Each pair of columns gives an independent histogram. Positions with zero count are omitted.",
        "",
        "| From left | Count | From right | Count |",
        "| ---: | ---: | ---: | ---: |",
    ]
    left, right = sorted(tops), sorted(tails)
    for i in range(max(len(left), len(right))):
        a = f"{left[i]} | {tops[left[i]]:,}" if i < len(left) else " | "
        b = f"{right[i]} | {tails[right[i]]:,}" if i < len(right) else " | "
        report.append(f"| {a} | {b} |")
    report.extend([
        "", "## Trading leading digits for trailing digits", "",
        "For each suffix length of at least 72, the smallest sufficient "
        "prefix length is the largest left position among survivors whose "
        "right position exceeds that suffix length, or zero if none remain. "
        "The table shows only the rows where this bound improves, including "
        "the starting row. Minimality uses the exhibited survivors. "
        "Sufficiency on the entire interval also uses sieve completeness.",
        "",
        "| Suffix length | Required prefix length | Remaining after suffix |",
        "| ---: | ---: | ---: |",
    ])
    prev = None
    for b in range(LOW, max_tail + 1):
        a = max((v for k, v in by_tail.items() if k > b), default=0)
        if a != prev:
            report.append(f"| {b} | {a} | {sum(v for k,v in tails.items() if k>b):,} |")
            prev = a
    (directory / "ends.md").write_text("\n".join(report) + "\n", encoding="utf-8")
    print(summary)
    print(scope)
    print(f"Left maximum at n={top_n}, right maximum at n={tail_n}")
    print(f"Leaves {leaves}, visits {visits}, hits {hits}, reported {count}")
    print(f"SHA-256 {digest}")
    print(directory / "ends.md")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", default=Path(__file__).resolve().parent)
    verify(parser.parse_args().directory)
