"""Audit archived batches, test reference slices, or replay the C scan from scratch."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import gzip
import hashlib
import os
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError("enable Python assertions")

MULT = 3
END = 3**47
DEPTH = 19
EARLY = (66, 67, 78, 79)
END_HITS = (48, 52, 0)
TOTALS = [134217728, 1220299457790, 15872251253, 275706803, 4790258, 942070]
PEAK = (122, 19316637999744925051710)
TEXT_HASH = "738466723e3e72eadc50e333881dcf886f3ff114904c6bb745cfef848e37b572"
SAMPLES = [ # job, direct count, r, unique late u on that slice, first 2
    (0, 54, 6686877640140, 304600506, 95),
    (1, 38, 2190217164481, 59154395, 96),
    (32769, 34, 775501027723, 347748515, 91),
    (65535, 36, 4821856929454, 421725217, 95),
    (100003, 28, 2482863314638, 80572540, 94),
    (131071, 39, 3275446524250, 460967478, 107),
]
BASE = 2 * MULT * 3**45
STEP = 3**27
WIDTH = 256
JOBS = 2**17
ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "batches.txt.gz"


def exponent(r, u):
    n = BASE + 2*(r + STEP*u)
    assert 0 <= r < STEP and u >= 0 and BASE <= n < END
    return n


def index(x):
    return sum((x // 3**(j+1) % 3) << j for j in range(17))


def first(x):
    for j in range(196):
        if x % 3 == 2:
            return j
        x //= 3
    raise AssertionError("no 2 among the lowest 196 trits")


def witness(r, u, k, lo, hi):
    n = exponent(r, u)
    x = pow(2, n, 3**196)
    assert lo <= index(x) < hi and first(x) == k
    return n


def audit():
    raw = gzip.decompress(ARCHIVE.read_bytes())
    assert hashlib.sha256(raw).hexdigest() == TEXT_HASH, "archived text changed"
    blocks = raw.decode("ascii").strip().split("\n\n")
    assert len(blocks) == JOBS // WIDTH
    reports, hist, totals, records = {}, Counter(), [0]*6, []
    for lo, block in zip(range(0, JOBS, WIDTH), blocks):
        head, *rows = block.splitlines()
        tag, *fields = head.split()
        mult, a, b, leaves, boxes, f1, f2, direct, kept, k, r, u = map(int, fields)
        assert tag == "PASS" and (mult, a, b) == (MULT, lo, lo + WIDTH)
        assert leaves == WIDTH * 1024 and boxes >= f1 >= f2 >= direct >= kept >= 0
        h = dict(tuple(map(int, row.split())) for row in rows)
        assert len(h) == len(rows) and max(h) == k < 196 and min(h.values()) > 0
        assert all(t >= 90 or t in EARLY for t in h)
        assert sum(h.values()) == direct
        assert sum(c for t, c in h.items() if t >= 90) == kept
        hist.update(h)
        totals = [x+y for x,y in zip(totals, (leaves, boxes, f1, f2, direct, kept))]
        records.append((k, witness(r, u, k, a, b)))
        reports[lo] = block
    assert totals == TOTALS and max(records) == PEAK
    assert max(hist) == PEAK[0] >= 90 and hist[PEAK[0]] == 1
    ends = [(n,first(pow(2,n,3**196))) for n in (BASE, END-1, END)]
    assert tuple(k for _,k in ends) == END_HITS
    print("Batches", len(reports), "totals", totals)
    print("Direct-stage histogram", sorted(hist.items()))
    print("Unique maximum (position, exponent)", max(records))
    print("Boundary checks (exponent, position)", ends)
    print("PASS archived coverage, counts, maxima and boundary witnesses", flush=True)
    return reports


def replay(exe, reports, jobs, batch):
    selected = [batch] if batch is not None else list(reports)
    assert selected and all(lo in reports for lo in selected)
    def one(lo):
        got = subprocess.check_output([exe,str(lo),str(lo+WIDTH),str(MULT)], text=True)
        if got.strip() != reports[lo]:
            raise AssertionError(f"batch {lo} differs from the archived report")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = [pool.submit(one,lo) for lo in selected]
        for i,f in enumerate(as_completed(pending),1):
            f.result()
            if i % 32 == 0:
                print(i, "batches matched", flush=True)
    if batch is None:
        print("PASS full fresh C replay matched all",len(selected),"batches")
    else:
        print("PASS one fresh batch",batch,"(partial replay)")


def reference(r):
    # For this r, independently try all three next exponent trits.
    # No inverse table, polynomial approximation, or masks are used.
    modulus = 3**(28+DEPTH)
    states = [(0,pow(2,BASE+2*r,modulus))]
    for i in range(DEPTH):
        z = pow(4,STEP*3**i,modulus)
        choices = (1,z,z*z % modulus)
        p = 3**(28+i)
        states = [(u+d*3**i,y) for u,x in states for d,f in enumerate(choices)
                  if (y := x*f % modulus)//p % 3 != 2]
        assert len(states) == 2**(i+1)
    hits = {}
    for u,_ in states:
        if BASE + 2*(r+STEP*u) >= END:
            continue
        k = first(pow(2,exponent(r,u),3**196))
        assert k >= 28+DEPTH
        if k >= 90:
            hits[u] = k
    return hits


def controls(exe):
    for j, count, r, u, k in SAMPLES:
        log = subprocess.check_output([exe,str(j),str(j+1),str(MULT),"verbose"],text=True)
        observed = {}
        for line in log.splitlines():
            if not line.startswith("candidate "):
                continue
            a,b,t = map(int,line.split()[1:])
            assert (a,b) not in observed
            witness(a,b,t,j,j+1)
            observed[a,b] = t
        assert len(observed) == count
        selected = {b:t for (a,b),t in observed.items() if a == r and t >= 90}
        assert reference(r) == selected == {u:k}
        print("job",j,"direct tests",count,"low part",r,"late hits",selected,flush=True)
    print("PASS six sampled jobs and independent lift trees")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["audit","controls","replay"], nargs="?", default="audit")
    p.add_argument("--exe", type=Path, default=ROOT / ("scan.exe" if os.name=="nt" else "scan"))
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--batch", type=int, help="replay only one batch by its first job number")
    args = p.parse_args()
    if args.jobs < 1 or (args.batch is not None and
                        (args.action!="replay" or args.batch not in range(0,JOBS,WIDTH))):
        p.error("use positive --jobs and only specify --batch for replay, in 0,256,...,130816")
    reports = audit()
    exe = str(args.exe.resolve())
    if args.action == "controls":
        controls(exe)
    elif args.action == "replay":
        replay(exe,reports,args.jobs,args.batch)


if __name__ == "__main__":
    main()
