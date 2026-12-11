"""The number N_sf(-r) of components of the closure of sigma_{-r}({n squarefree})
(Section 10 of the paper).  Not rigorous: no interval arithmetic.

  python squarefree.py events LO HI STEP   50 digits: the changes of N_sf(-r) in [LO, HI], found on
                                           the grid LO, LO+STEP, ... and located by bisection
  python squarefree.py values R1 R2 ...    50 digits: N_sf(-r) at the given exponents
  python squarefree.py scan LO HI STEP     double precision: the values on the grid and the
                                           decreases between consecutive grid points

In logarithmic scale the closure is the set of the sums of w(p) = log(1 + p^(-r)) over sets of
primes.  A prime p is called mighty here if w(p) exceeds the sum of w(q) over the primes q > p.  If
P is the largest mighty prime, the closure is the union of the intervals [s, s + tail(P)], where s
runs over the sums of w(p) over the sets of primes p <= P and tail(P) is the sum of w(q) over the
primes q > P.  If the first k primes are all mighty, the closure consists of 2^k separated
translates of the corresponding set for the remaining primes, so that N_sf = 2^k * (the count for
the remaining primes); this is used to keep the number of intervals small.  With 50 digits the
tails are computed from prod_p (1 + p^(-r)) = zeta(r) / zeta(2r); in double precision the primes
beyond the table are estimated by an integral.  The outputs quoted in the paper are in
squarefree_out.txt.
"""
import math
import sys

from mpmath import mp, mpf, zeta, log

mp.dps = 50


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


PR_HP = primes_upto(6000)
PR_FP = primes_upto(200000)


def merge_count(ws, tails, k, last):
    """number of components of the union of the intervals built from the primes k..last"""
    ivs = [(tails[last] * 0, tails[last])]
    for i in range(last, k - 1, -1):
        v = ws[i]
        new = ivs + [(x + v, y + v) for (x, y) in ivs]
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


def split(ws, tails, margin):
    """(k, last): the first k primes are mighty; last = index of the largest mighty prime"""
    k = 0
    while ws[k] > tails[k]:
        k += 1
    mighty = [i for i in range(len(ws) - margin) if ws[i] > tails[i]]
    last = mighty[-1] if mighty else -1
    return k, last


def count_hp(r):
    r = mpf(r)
    total = log(zeta(r) / zeta(2 * r))
    ws = [log(1 + mpf(p) ** (-r)) for p in PR_HP]
    tails = []
    acc = mpf(0)
    for wv in ws:
        acc += wv
        tails.append(total - acc)
    k, last = split(ws, tails, 0)
    assert last < len(PR_HP) - 300, "table of primes too short"
    c = 1 if last < k else merge_count(ws, tails, k, last)
    return k, c, (PR_HP[last] if last >= 0 else None)


def count_fp(r):
    X = PR_FP[-1]
    acc = X ** (1 - r) / ((r - 1) * math.log(X))
    n = len(PR_FP)
    ws = [math.log1p(math.exp(-r * math.log(p))) for p in PR_FP]
    tails = [0.0] * n
    for i in range(n - 1, -1, -1):
        tails[i] = acc
        acc += ws[i]
    k, last = split(ws, tails, 1000)
    c = 1 if last < k else merge_count(ws, tails, k, last)
    return k, c, (PR_FP[last] if last >= 0 else None)


def show(k, c):
    return "%d = 2^%d * %d" % (2 ** k * c, k, c)


def bisect(a, ca, b, cb, out):
    if ca[:2] == cb[:2]:
        return
    if b - a < mpf(10) ** (-25):
        out.append(((a + b) / 2, ca, cb))
        return
    m = (a + b) / 2
    cm = count_hp(m)
    bisect(a, ca, m, cm, out)
    bisect(m, cm, b, cb, out)


def events(lo, hi, step):
    lo, hi, step = mpf(lo), mpf(hi), mpf(step)
    r = lo
    prev = (r, count_hp(r))
    print("N_sf = %s at r = %s (50 digits)" % (show(*prev[1][:2]), mp.nstr(r, 8)), flush=True)
    nchanges = 0
    while r < hi:
        r = min(r + step, hi)
        c = count_hp(r)
        if c[:2] != prev[1][:2]:
            out = []
            bisect(prev[0], prev[1], r, c, out)
            for (x, a, b) in out:
                va, vb = 2 ** a[0] * a[1], 2 ** b[0] * b[1]
                if va != vb:
                    nchanges += 1
                    print("   r ~ %s : %d -> %s" % (mp.nstr(x, 10), va, show(*b[:2])), flush=True)
        prev = (r, c)
    print("N_sf = %s at r = %s; %d changes" % (show(*prev[1][:2]), mp.nstr(r, 8), nchanges))


def values(rs):
    for a in rs:
        k, c, pl = count_hp(a)
        print("r = %s : N_sf = %s (50 digits); largest mighty prime %s" % (a, show(k, c), pl),
              flush=True)


def scan(lo, hi, step):
    i = 0
    prev = None
    drops = 0
    print("scan of [%g, %g] with step %g (double precision)" % (lo, hi, step))
    while True:
        r = lo + i * step
        if r > hi + 1e-12:
            break
        k, c, _ = count_fp(r)
        v = 2 ** k * c
        if prev is None or v != prev:
            flag = ""
            if prev is not None and v < prev:
                flag = "   decrease by %d" % (prev - v)
                drops += 1
            print("r = %.4f : N_sf = %s%s" % (r, show(k, c), flag), flush=True)
        prev = v
        i += 1
    print("%d decreases between consecutive grid points" % drops)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode == "events":
        events(sys.argv[2], sys.argv[3], sys.argv[4])
    elif mode == "values":
        values(sys.argv[2:])
    elif mode == "scan":
        scan(float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]))
    else:
        raise SystemExit(__doc__)
