"""Numerical cross-check (mpmath, NOT rigorous) of Section 7 of the paper, "The values 4 and
6".  The rigorous proofs are in the Lean files Zub*.lean; this script only
recomputes the numbers quoted in the paper and brute-forces the six gaps.

Usage:  python zubrilina.py [N]      (N = range of the brute-force check, default 60000)
"""
import sys
from mpmath import mp, mpf, zeta, primezeta, findroot

mp.dps = 30


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


PR = primes_upto(200000)


def w(m, r):
    return 1 + mpf(m) ** (-r)


def T(p, r):
    """T_p = prod_{q > p} (1 + q^-r), q prime."""
    t = zeta(r) / zeta(2 * r)
    for q in PR:
        if q > p:
            break
        t /= w(q, r)
    return t


def mighty(p, r):
    return w(p * p, r) * T(p, r) < w(p, r)


def sigstar(n, r):
    v, d = mpf(1), 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            v *= 1 + mpf(d) ** (-e * r)
        d += 1
    if n > 1:
        v *= 1 + mpf(n) ** (-r)
    return v


def S(a, ms, r):
    """sum of (a/m)^r over m in ms"""
    return sum((mpf(a) / m) ** r for m in ms)


def components(intervals):
    I = sorted(intervals)
    comps, hi = 1, I[0][1]
    for lo, h in I[1:]:
        if lo > hi:
            comps += 1
        hi = max(hi, h)
    return comps


def twelve(r):
    """the twelve intervals of the description with P = 5 (cutoffs 3, 2, 2)"""
    T5 = T(5, r)
    out = []
    for x2, y2 in ((mpf(1), w(8, r)), (w(2, r), w(2, r)), (w(4, r), w(4, r))):
        for x3, y3 in ((mpf(1), w(9, r)), (w(3, r), w(3, r))):
            for x5, y5 in ((mpf(1), w(25, r)), (w(5, r), w(5, r))):
                out.append((x2 * x3 * x5, y2 * y3 * y5 * T5))
    return out


def four(r):
    """the four intervals of the description with P = 3 (cutoffs 2, 2)"""
    T3 = T(3, r)
    return [(mpf(1), w(4, r) * w(9, r) * T3), (w(3, r), w(4, r) * w(3, r) * T3),
            (w(2, r), w(2, r) * w(9, r) * T3), (w(2, r) * w(3, r), w(2, r) * w(3, r) * T3)]


def thresholds():
    print("== Lemma (thresholds for the primes 5 and 7) ==")
    for p, lo, hi, X1, start in ((5, mpf(11) / 5, mpf(7) / 3, 200, "2.3"),
                                 (7, mpf(12) / 5, mpf(49) / 20, 500, "2.43")):
        rp = findroot(lambda r: w(p, r) - w(p * p, r) * T(p, r), mpf(start))
        print("%d becomes mighty at r = %s" % (p, rp))
        print("  not mighty: sum_{%d<q<=%d} (%d/q)^(%s) = %s" % (
            p, X1, p, lo, mp.nstr(S(p, [q for q in PR if p < q <= X1], lo), 10)))
        part = S(p, [q for q in PR if p < q <= 2000], hi)
        full = (primezeta(hi) - sum(mpf(q) ** (-hi) for q in PR if q <= p)) * mpf(p) ** hi
        print("  mighty:     sum_{%d<q<=2000} (%d/q)^(%s) = %s  (all primes q > %d: %s)" % (
            p, p, hi, mp.nstr(part, 10), p, mp.nstr(full, 10)))
        eps = mpf(2000) ** (2 - hi)
        print("              2000^(2-%s) = %s,  tail bound %d^(%s)*eps/2000 with eps = %s: %s" % (
            hi, mp.nstr(eps, 6), p, hi, "2/25" if p == 5 else "33/1000",
            mp.nstr(mpf(p) ** hi * (mpf(2) / 25 if p == 5 else mpf(33) / 1000) / 2000, 6)))
        print("              %d^(-%s) = %s" % (p, hi, mp.nstr(mpf(p) ** (-hi), 8)))


def upper():
    print("== Proposition (at most three components, 1 < r <= 7/3) ==")
    r2 = mpf(7) / 3
    for q in (7, 11, 13, 17, 19):
        print("    sum_{%d<q'<=200} (%d/q')^(7/3) = %s" % (
            q, q, mp.nstr(S(q, [x for x in PR if q < x <= 200], r2), 8)))
    print("    4 vs 8,5,7 at 7/3        :", mp.nstr(S(4, (8, 5, 7), r2), 8))
    print("    3 vs 4,9,5,7,11 at 7/3   :", mp.nstr(S(3, (4, 9, 5, 7, 11), r2), 8))
    for r in (mpf("2.2"), mpf("2.3")):
        print("    r = %s: union of the four intervals has %d components" % (r, components(four(r))))

    print("== Proposition (at most five components, 1 < r <= 49/20) ==")
    r3 = mpf(49) / 20
    for q in (11, 13, 17, 19):
        print("    sum_{%d<q'<=200} (%d/q')^(49/20) = %s" % (
            q, q, mp.nstr(S(q, [x for x in PR if q < x <= 200], r3), 8)))
    P7 = (7, 11, 13, 17, 19, 23, 29)
    print("    (alpha) 5 vs 9 and 7..29        :", mp.nstr(S(5, (9,) + P7, r3), 8))
    print("    (beta)  5 vs 8,7,11,13,17       :", mp.nstr(S(5, (8, 7, 11, 13, 17), r3), 8))
    print("    (gamma) 4 vs 8,5,7,11           :", mp.nstr(S(4, (8, 5, 7, 11), r3), 8))
    print("    (delta) 3 vs 4,9,5,7,11,13      :", mp.nstr(S(3, (4, 9, 5, 7, 11, 13), r3), 8))
    ok = True
    for k in range(101, 246):
        r = mpf(k) / 100
        T5 = T(5, r)
        ok &= w(5, r) <= w(9, r) * T5 and w(5, r) <= w(8, r) * T5
        ok &= w(4, r) <= w(8, r) * w(5, r) * T5 and w(3, r) <= w(4, r) * w(9, r) * w(5, r) * T5
    print("    (alpha)-(delta) hold for r = 1.01, 1.02, ..., 2.45:", ok)
    for r in ("2.2", "2.3", "2.31", "2.35", "2.4", "2.42", "2.43", "2.45"):
        r = mpf(r)
        note = "" if not mighty(7, r) else "  (description not valid: 7 is mighty)"
        print("    r = %-5s 5 mighty: %-5s 7 mighty: %-5s twelve intervals: %d components%s" % (
            r, mighty(5, r), mighty(7, r), components(twelve(r)), note))


def lower(N):
    print("== Propositions (at least five / at least seven components) ==")
    bad = 0
    for r in [mpf("2.2"), mpf("2.25"), mpf("2.3083"), mpf("2.32"), mpf(7) / 3, mpf("2.4"),
              mpf("2.4283"), mpf("2.43"), mpf("2.45"), mpf("2.5"), mpf(3), mpf(4), mpf(6), mpf(10)]:
        c2, c3, c5, c7 = [mpf(p) ** (-r) for p in (2, 3, 5, 7)]
        T5, T7 = T(5, r), T(7, r)
        m5, m7 = mighty(5, r), mighty(7, r)
        aux5 = [c2 <= mpf("0.218"), c3 <= mpf("0.41") * c2, c5 <= mpf("0.134") * c2,
                c5 <= mpf("0.33") * c3, c5 <= mpf("0.62") * c2 ** 2,
                w(4, r) * w(3, r) * w(5, r) ** 2 <= w(2, r), w(9, r) * w(5, r) ** 2 <= w(3, r),
                w(9, r) * w(5, r) <= w(3, r) * w(25, r), w(5, r) <= w(4, r) * w(25, r),
                w(8, r) * w(5, r) <= w(4, r) * w(25, r)]
        aux7 = [w(p * p, r) * w(7, r) <= w(p, r) * w(49, r) for p in (2, 3, 5)]
        aux7.append(w(8, r) * w(7, r) <= w(4, r) * w(49, r))
        gaps = {}
        if m5:
            gaps.update({
                "G1": (w(4, r) * w(3, r) * w(25, r) * T5, w(4, r) * w(3, r) * w(5, r)),
                "G2": (w(4, r) * w(3, r) * w(5, r) * T5, w(2, r)),
                "G3": (w(2, r) * w(9, r) * w(5, r) * T5, w(2, r) * w(3, r)),
                "G4": (w(2, r) * w(3, r) * w(25, r) * T5, w(2, r) * w(3, r) * w(5, r)),
            })
        if m7:
            gaps.update({
                "G5": (w(4, r) * w(3, r) * w(5, r) * w(49, r) * T7,
                       w(4, r) * w(3, r) * w(5, r) * w(7, r)),
                "G6": (w(2, r) * w(3, r) * w(5, r) * w(49, r) * T7,
                       w(2, r) * w(3, r) * w(5, r) * w(7, r)),
            })
        line = "    r = %-8s mighty: 5 %-5s 7 %-5s aux(5): %-5s aux(7): %-5s" % (
            mp.nstr(r, 6), m5, m7, all(aux5), all(aux7))
        if gaps:
            assert all(lo < hi for lo, hi in gaps.values())
            if m7:  # the order of the seven values and six gaps
                seq = [mpf(1), gaps["G1"], sigstar(60, r), gaps["G5"], sigstar(420, r), gaps["G2"],
                       sigstar(2, r), gaps["G3"], sigstar(6, r), gaps["G4"], sigstar(30, r),
                       gaps["G6"], sigstar(210, r)]
                flat = []
                for s in seq:
                    flat.extend(s if isinstance(s, tuple) else (s,))
                assert all(flat[i] <= flat[i + 1] for i in range(len(flat) - 1)), "order"
            cnt = 0
            for n in range(1, N + 1):
                v = sigstar(n, r)
                for lo, hi in gaps.values():
                    if lo < v < hi:
                        cnt += 1
            bad += cnt
            line += " values (n <= %d) inside the %d gaps: %d" % (N, len(gaps), cnt)
        print(line)
    print("    total number of violations:", bad)


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 60000
    thresholds()
    upper()
    lower(N)
