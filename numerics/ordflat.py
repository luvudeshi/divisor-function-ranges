"""Ordinary divisor function sigma_{-r}: Sanna's algorithm in log scale, double precision (exploration)."""
import math, sys
from mpmath import mp, mpf, zeta, log as mlog
mp.dps = 30
def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR = primes_upto(2000)

def sinf(p, r): return -math.log1p(-p**(-r))
def s(p, a, r):  # log sigma_{-r}(p^a)
    x = p**(-r)
    return math.log1p(-x**(a+1)) - math.log1p(-x)

def flat(r):
    Tall = float(mlog(zeta(mpf(r))))
    acc = Tall
    tails = {}
    mighty = []
    for p in PR:
        acc -= sinf(p, r)
        tails[p] = acc
        if math.log1p(p**(-r)) > acc:
            mighty.append(p)
    if not mighty:
        return [(0.0, Tall, 1, (1,))], mighty
    P = mighty[-1]
    TP = tails[P]
    ivs = [(0.0, TP, 1, 1)]   # labels: left n (finite), right m with 'infinite' exponents recorded as p^(t) in m_inf
    for p in reversed([q for q in PR if q <= P]):
        new = []
        for (x, y, n, m) in ivs:
            ln = y - x
            a = 0
            while s(p, a+1, r) - s(p, a, r) > ln:
                a += 1
            tt = a
            for i in range(tt):
                v = s(p, i, r)
                new.append((x + v, y + v, n * p**i, m * p**i))
            new.append((x + s(p, tt, r), y + sinf(p, r), n * p**tt, -abs(m) * p**(tt+50)))  # mark infinite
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
    sg = sig(r)
    print(f"start r={r} N={len(sg[0])} mighty={list(sg[1])}", flush=True)
    vals = [len(sg[0])]
    while r < hi - 1e-12:
        r2 = r + step
        s2 = sig(r2)
        out = []
        refine(r, sg, r2, s2, out)
        for (rr, a, b) in out:
            na, nb = len(a[0]), len(b[0])
            note = ""
            if a[1] != b[1]: note = f" mighty-> {list(b[1])}"
            if na != nb:
                flag = "   <<<<<< DECREASE" if nb < na else ""
                print(f"r~{rr:.8f}: N {na} -> {nb}{note}{flag}", flush=True)
                vals.append(nb)
        r, sg = r2, s2
    print("values:", vals)
