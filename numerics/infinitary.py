"""The number N_inf(-r) of components of the closure of the range of the infinitary divisor
function sigma^inf_{-r} (Section 10 of the paper).  Not rigorous: no interval arithmetic.

  python infinitary.py events LO HI STEP   50 digits: the changes of N_inf(-r) in [LO, HI], found
                                           on the grid LO, LO+STEP, ... and located by bisection
  python infinitary.py values R1 R2 ...    50 digits: N_inf(-r) at the given exponents
  python infinitary.py scan LO HI STEP     double precision: the values on the grid and the
                                           decreases between consecutive grid points
  python infinitary.py check N             the sum of the infinitary divisors of n = 1, ..., N,
                                           computed from the definition by binary digits and from
                                           the product formula (the two must agree)

Let L be the set of the integers p^(2^j) with p prime and j >= 0.  Every positive integer is, in a
unique way, a product of distinct elements of L, and sigma^inf_{-r}(n) is the product of the
numbers 1 + q^(-r) over these factors q of n.  In logarithmic scale the closure of the range is
therefore the set of the sums of w(q) = log(1 + q^(-r)) over the finite subsets of L, and the
program is squarefree.py with L in place of the set of primes: an element q is called mighty here
if w(q) exceeds the sum of w(q') over the elements q' > q of L; if P is the largest mighty
element, the closure is the union of the intervals [s, s + tail(P)], where s runs over the sums of
w(q) over the sets of elements q <= P; and if the first k elements of L are all mighty, then
N_inf = 2^k * (the count for the remaining elements).  With 50 digits the tails are computed from
prod_{q in L} (1 + q^(-r)) = zeta(r); in double precision the elements beyond the table are
estimated by integrals.  The outputs quoted in the paper are in infinitary_out.txt.
"""
import math
import sys

from mpmath import mp, mpf, zeta, log

from squarefree import primes_upto, merge_count, split, show

mp.dps = 50


def elements_upto(n):
    """the integers p^(2^j) <= n, in increasing order"""
    out = []
    for p in primes_upto(n):
        q = p
        while q <= n:
            out.append(q)
            q = q * q
    return sorted(out)


EL_HP = elements_upto(6000)
EL_FP = elements_upto(200000)


def count_hp(r):
    r = mpf(r)
    total = log(zeta(r))
    ws = [log(1 + mpf(q) ** (-r)) for q in EL_HP]
    tails = []
    acc = mpf(0)
    for wv in ws:
        acc += wv
        tails.append(total - acc)
    k, last = split(ws, tails, 0)
    assert last < len(EL_HP) - 300, "table too short"
    c = 1 if last < k else merge_count(ws, tails, k, last)
    return k, c, (EL_HP[last] if last >= 0 else None)


def count_fp(r):
    X = EL_FP[-1]
    # the elements beyond the table: the primes > X, the squares of the primes > sqrt(X), ...
    acc = 0.0
    j = 0
    while True:
        Y = X ** (1.0 / 2 ** j)
        if Y < 20:
            break
        e = 2 ** j * r
        acc += Y ** (1 - e) / ((e - 1) * math.log(Y))
        j += 1
    n = len(EL_FP)
    ws = [math.log1p(math.exp(-r * math.log(q))) for q in EL_FP]
    tails = [0.0] * n
    for i in range(n - 1, -1, -1):
        tails[i] = acc
        acc += ws[i]
    k, last = split(ws, tails, 1000)
    c = 1 if last < k else merge_count(ws, tails, k, last)
    return k, c, (EL_FP[last] if last >= 0 else None)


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
    print("N_inf = %s at r = %s (50 digits)" % (show(*prev[1][:2]), mp.nstr(r, 8)), flush=True)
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
    print("N_inf = %s at r = %s; %d changes" % (show(*prev[1][:2]), mp.nstr(r, 8), nchanges))


def values(rs):
    for a in rs:
        k, c, pl = count_hp(a)
        print("r = %s : N_inf = %s (50 digits); largest mighty element %s" % (a, show(k, c), pl),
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
            print("r = %.4f : N_inf = %s%s" % (r, show(k, c), flag), flush=True)
        prev = v
        i += 1
    print("%d decreases between consecutive grid points" % drops)


def factor(n):
    f = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def check(N):
    """sigma^inf(n) from the definition (binary digits of the exponents) and from the product"""
    first = []
    for n in range(1, N + 1):
        fn = factor(n)
        by_def = 0
        for d in range(1, n + 1):
            if n % d:
                continue
            fd = factor(d)
            if all(fd.get(p, 0) & e == fd.get(p, 0) for p, e in fn.items()):
                by_def += d
        by_prod = 1
        for p, e in fn.items():
            j = 0
            while e >> j:
                if (e >> j) & 1:
                    by_prod *= 1 + p ** (2 ** j)
                j += 1
        assert by_def == by_prod, n
        if n <= 20:
            first.append(by_def)
    print("the two computations agree for n = 1, ..., %d; first values: %s"
          % (N, ", ".join(map(str, first))))


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode == "events":
        events(sys.argv[2], sys.argv[3], sys.argv[4])
    elif mode == "values":
        values(sys.argv[2:])
    elif mode == "scan":
        scan(float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]))
    elif mode == "check":
        check(int(sys.argv[2]))
    else:
        raise SystemExit(__doc__)
