"""High-precision (mpmath) version of numerics/fastflat.py, used to examine individual events."""
import sys
from mpmath import mp, mpf, zeta, log, log1p
mp.dps = 80

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR = primes_upto(400)

def t(q, r):
    return log1p(mpf(q)**(-r))

def flat(r):
    r = mpf(r)
    Tall = log(zeta(r)) - log(zeta(2*r))
    acc = Tall
    tails = {}
    mighty = []
    for p in PR:
        acc -= t(p, r)
        tails[p] = acc
        if t(p, r) - t(p*p, r) > acc:
            mighty.append(p)
    if not mighty:
        return [(mpf(0), Tall, 1, 1)], mighty
    P = mighty[-1]
    TP = tails[P]
    ps = [q for q in PR if q <= P]
    ivs = [(mpf(0), TP, 1, 1)]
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

def refine(lo, slo, hi, shi, out, tol):
    if slo == shi: return
    if hi - lo < tol:
        out.append((hi, slo, shi)); return
    mid = (lo + hi) / 2
    smid = sig(mid)
    refine(lo, slo, mid, smid, out, tol)
    refine(mid, smid, hi, shi, out, tol)

if __name__ == "__main__":
    lo, hi = mpf(sys.argv[1]), mpf(sys.argv[2])
    tol = mpf(sys.argv[3]) if len(sys.argv) > 3 else mpf(10)**(-40)
    slo, shi = sig(lo), sig(hi)
    print("N(lo) =", len(slo[0]), "mighty", slo[1], "; N(hi) =", len(shi[0]), "mighty", shi[1])
    out = []
    refine(lo, slo, hi, shi, out, tol)
    for (rr, a, b) in out:
        print("event at r ~", mp.nstr(rr, 45), ":", len(a[0]), "->", len(b[0]), "mighty", a[1], "->", b[1])
        print("   before:", a[0])
        print("   after: ", b[0])
