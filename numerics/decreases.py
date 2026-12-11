"""Decreases of N*(-r) for larger exponents (Section 11 of the paper).  Not rigorous.

  python decreases.py scan LO HI STEP    double precision: the decreases between consecutive points
                                         of the grid LO, LO+STEP, ..., HI, and the largest total
                                         decrease N*(-r) - N*(-s) over grid points r < s
  python decreases.py parity LO HI STEP  double precision: how often N*(-r) is odd on the grid, and
                                         the distribution of the exponent of 2 in N*(-r)
  python decreases.py values R1 R2 ...   N*(-r) with 80 significant digits (hpflat.py)
  python decreases.py events LO HI       80 digits: the changes of N*(-r) in [LO, HI], located by
                                         bisection down to a resolution of 1e-30

The double-precision count follows fastflat.py, except that the tails are summed from the largest
prime of the table downwards (this avoids cancellation for larger exponents) and that no labels
are kept.  The outputs quoted in the paper are in decreases_scan.txt, decreases_hp.txt and
decreases_parity.txt.
"""
import math
import sys
import time

from mpmath import mp, mpf

import hpflat

mp.dps = 80
PR = hpflat.primes_upto(20000)
hpflat.PR = hpflat.primes_upto(3000)


def w(q, r):
    return math.log1p(math.exp(-r * math.log(q)))


def count(r):
    """number of components of the closure of the range of sigma*_{-r} (double precision)"""
    X = PR[-1]
    acc = X ** (1 - r) / ((r - 1) * math.log(X))  # estimate for the primes beyond the table
    tails = {}
    for p in reversed(PR):
        tails[p] = acc
        acc += w(p, r)
    mighty = [p for p in PR if w(p, r) - w(p * p, r) > tails[p]]
    if not mighty:
        return 1
    P = mighty[-1]
    TP = tails[P]
    ivs = [(0.0, TP)]
    for p in reversed([q for q in PR if q <= P]):
        A = 1
        while w(p ** A, r) - w(p ** (A + 1), r) > TP:
            A += 1
        top = w(p ** A, r)
        new = [(x, y + top) for (x, y) in ivs]
        for c in range(1, A):
            v = w(p ** c, r)
            new.extend((x + v, y + v) for (x, y) in ivs)
        new.sort()
        ivs = []
        cx, cy = new[0]
        for (x, y) in new[1:]:
            if x <= cy:
                if y > cy:
                    cy = y
            else:
                ivs.append((cx, cy))
                cx, cy = x, y
        ivs.append((cx, cy))
    return len(ivs)


def scan(lo, hi, step):
    t0 = time.time()
    k = 0
    prev = None
    runmax = None
    best = 0
    drops = 0
    print("scan of [%g, %g] with step %g (double precision)" % (lo, hi, step))
    while True:
        r = lo + k * step
        if r > hi + 1e-12:
            break
        c = count(r)
        if prev is None:
            print("N = %d at r = %.6f" % (c, r))
        elif c < prev[1]:
            drops += 1
            print("decrease between r = %.6f and r = %.6f : %d -> %d (size %d)"
                  % (prev[0], r, prev[1], c, prev[1] - c), flush=True)
        if runmax is None or c > runmax[1]:
            runmax = (r, c)
        if runmax[1] - c > best:
            best = runmax[1] - c
            print("   largest total decrease so far: %d  (N = %d at r = %.6f, N = %d at r = %.6f)"
                  % (best, runmax[1], runmax[0], c, r), flush=True)
        prev = (r, c)
        k += 1
    print("N = %d at r = %.6f" % (prev[1], prev[0]))
    print("%d points, %d decreases between consecutive points, largest total decrease %d, %.0f s"
          % (k, drops, best, time.time() - t0))


def parity(lo, hi, step):
    k = 0
    odd = []
    hist = {}
    print("parity of N*(-r) on the grid [%g, %g] with step %g (double precision)" % (lo, hi, step))
    while True:
        r = lo + k * step
        if r > hi + 1e-12:
            break
        c = count(r)
        v = 0
        while c % 2 ** (v + 1) == 0:
            v += 1
        hist[v] = hist.get(v, 0) + 1
        if c % 2:
            odd.append((r, c))
        k += 1
    print("%d points; N odd at %d of them" % (k, len(odd)))
    print("number of points with 2^v exactly dividing N: "
          + ", ".join("v=%d: %d" % (v, hist[v]) for v in sorted(hist)))
    print("N divisible by 8 at %d points" % sum(n for v, n in hist.items() if v >= 3))
    if odd:
        shown = odd if len(odd) <= 12 else odd[:6] + odd[-6:]
        print("odd values%s: " % ("" if len(odd) <= 12 else " (first and last six)")
              + ", ".join("N = %d at r = %.4f" % (c, r) for (r, c) in shown))


def values(rs):
    for r in rs:
        ivs, mighty = hpflat.flat(mpf(r))
        print("r = %s : N = %d (80 digits); largest mighty prime %d" % (r, len(ivs), mighty[-1]),
              flush=True)


def events(a, b):
    lo, hi = mpf(a), mpf(b)
    slo, shi = hpflat.sig(lo), hpflat.sig(hi)
    out = []
    hpflat.refine(lo, slo, hi, shi, out, mpf(10) ** (-30))
    changes = [(rr, len(x[0]), len(y[0])) for (rr, x, y) in out if len(x[0]) != len(y[0])]
    print("[%s, %s] (80 digits): N %d -> %d in %d change(s)"
          % (a, b, len(slo[0]), len(shi[0]), len(changes)), flush=True)
    for (rr, x, y) in changes:
        print("   r ~ %s : %d -> %d" % (mp.nstr(rr, 12), x, y), flush=True)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode == "scan":
        scan(float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]))
    elif mode == "parity":
        parity(float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]))
    elif mode == "values":
        values(sys.argv[2:])
    elif mode == "events":
        events(sys.argv[2], sys.argv[3])
    else:
        raise SystemExit(__doc__)
