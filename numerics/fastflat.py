"""Double-precision version of flat.py for wide scans (exploration only)."""
import math, itertools, sys
from mpmath import mp, mpf, zeta, log as mlog
mp.dps = 30

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR = primes_upto(2000)

def t(q, r):
    return math.log1p(q**(-r))

def flat(r):
    Tall = float(mlog(zeta(mpf(r))) - mlog(zeta(2*mpf(r))))
    acc = Tall
    tails = {}
    mighty = []
    for p in PR:
        acc -= t(p, r)
        tails[p] = acc
        if t(p, r) - t(p*p, r) > acc:
            mighty.append(p)
    if not mighty:
        return [(0.0, Tall, 1, 1)], mighty
    P = mighty[-1]
    TP = tails[P]
    ps = [q for q in PR if q <= P]
    # build by iterative merging per prime to keep the list small: process primes from large to small
    ivs = [(0.0, TP, 1, 1)]
    for p in reversed(ps):
        a = 1
        while t(p**a, r) - t(p**(a+1), r) > TP:
            a += 1
        A = a
        new = []
        sA = t(p**A, r)
        for (x, y, n, m) in ivs:
            new.append((x, y + sA, n, m * p**A))
        for c in range(1, A):
            v = t(p**c, r)
            for (x, y, n, m) in ivs:
                new.append((x + v, y + v, n * p**c, m * p**c))
        new.sort()
        # merge overlapping (safe: union is what matters at every level)
        merged = []
        cur = list(new[0])
        for (x, y, n, m) in new[1:]:
            if x <= cur[1]:
                if y > cur[1]:
                    cur[1] = y; cur[3] = m
            else:
                merged.append(tuple(cur)); cur = [x, y, n, m]
        merged.append(tuple(cur))
        ivs = merged
    return ivs, mighty

def sig(r):
    ivs, mighty = flat(r)
    return tuple((c[2], c[3]) for c in ivs), tuple(mighty)

def refine(lo, slo, hi, shi, out, tol=1e-9):
    if slo == shi: return
    if hi - lo < tol:
        out.append((hi, slo, shi)); return
    mid = (lo + hi) / 2
    smid = sig(mid)
    refine(lo, slo, mid, smid, out, tol)
    refine(mid, smid, hi, shi, out, tol)

if __name__ == "__main__":
    lo, hi, step = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
    r = lo
    s = sig(r)
    print(f"start r={r} N={len(s[0])} mighty={list(s[1])}", flush=True)
    vals = [len(s[0])]
    while r < hi - 1e-12:
        r2 = r + step
        s2 = sig(r2)
        out = []
        refine(r, s, r2, s2, out)
        for (rr, a, b) in out:
            na, nb = len(a[0]), len(b[0])
            note = ""
            if a[1] != b[1]: note = f" mighty-> {list(b[1])}"
            if na != nb:
                flag = "   <<<<<< DECREASE" if nb < na else ""
                print(f"r~{rr:.8f}: N {na} -> {nb}{note}{flag}", flush=True)
                vals.append(nb)
        r, s = r2, s2
    print("values:", vals)
