"""Numerical cross-check (mpmath, NOT rigorous) of Section 8 of the paper, "The value 10".
The rigorous proofs are in the Lean files ZubTen*.lean; this script only recomputes the
numbers quoted in the paper, counts the components of the description with twenty-four
intervals, and brute-forces the four gaps H_84, H_42, H_20, H_10.

Usage:  python ten.py [N]      (N = range of the brute-force check, default 60000)
"""
import sys
from mpmath import mp, mpf, findroot

from zubrilina import PR, S, T, components, mighty, sigstar, w

mp.dps = 30


def strongly_mighty(r):
    return w(9, r) * w(25, r) * T(5, r) < w(5, r)


def k7(r):
    return w(25, r) * w(49, r) * T(7, r) < w(7, r)


def k4(r):
    return w(8, r) * w(5, r) * T(7, r) < w(4, r)


def b5(r):
    return w(3, r) <= w(4, r) * w(9, r) * w(5, r) * w(7, r) * T(7, r)


def twentyfour(r):
    """the twenty-four intervals of the description with P = 7 (cutoffs 3, 2, 2, 2),
    as a dictionary n -> (left endpoint, right endpoint), n running over the divisors of 420"""
    T7 = T(7, r)
    out = {}
    for n2, x2, y2 in ((1, mpf(1), w(8, r)), (2, w(2, r), w(2, r)), (4, w(4, r), w(4, r))):
        for n3, x3, y3 in ((1, mpf(1), w(9, r)), (3, w(3, r), w(3, r))):
            for n5, x5, y5 in ((1, mpf(1), w(25, r)), (5, w(5, r), w(5, r))):
                for n7, x7, y7 in ((1, mpf(1), w(49, r)), (7, w(7, r), w(7, r))):
                    out[n2 * n3 * n5 * n7] = (x2 * x3 * x5 * x7, y2 * y3 * y5 * y7 * T7)
    return out


def thresholds():
    print("== Lemma (thresholds) ==")
    for name, F, start in (
            ("5 becomes strongly mighty", lambda r: w(5, r) - w(9, r) * w(25, r) * T(5, r), "2.61"),
            ("w(7) = w(25) w(49) T_7", lambda r: w(7, r) - w(25, r) * w(49, r) * T(7, r), "2.477"),
            ("w(4) = w(8) w(5) T_7", lambda r: w(4, r) - w(8, r) * w(5, r) * T(7, r), "2.479"),
            ("w(3) = w(4) w(9) w(5) w(7) T_7",
             lambda r: w(3, r) - w(4, r) * w(9, r) * w(5, r) * w(7, r) * T(7, r), "2.632")):
        print("  %-32s at r = %s" % (name, mp.nstr(findroot(F, mpf(start)), 12)))
    # the truth values change only once on a grid
    grid = [mpf(k) / 200 for k in range(210, 1201)]
    for name, pred in (("strongly mighty", strongly_mighty), ("K7", k7), ("K4", k4),
                       ("B5 fails", lambda r: not b5(r))):
        vals = [pred(r) for r in grid]
        changes = [grid[i + 1] for i in range(len(grid) - 1) if vals[i] != vals[i + 1]]
        print("  %-16s on the grid 1.05, 1.055, ..., 6: first true at %s, changes at %s" % (
            name, mp.nstr(grid[vals.index(True)], 5), [mp.nstr(c, 5) for c in changes]))

    r1, r2 = mpf(5) / 2, mpf(21) / 8
    P7 = [q for q in PR if 7 <= q <= 2000]
    P11 = [q for q in PR if 11 <= q <= 2000]
    print("  (a) (5/9)^(5/2) + sum_{7<=q<=2000} (5/q)^(5/2) =", mp.nstr(S(5, [9] + P7, r1), 8))
    print("  (b) 5^(-21/8) = %s, (5/9)^(21/8) = %s, (5/7)^(21/8) = %s" % (
        mp.nstr(mpf(5) ** (-r2), 8), mp.nstr((mpf(5) / 9) ** r2, 8), mp.nstr((mpf(5) / 7) ** r2, 8)))
    print("      sum_{11<=q<=2000} (5/q)^(21/8) = %s, 2000^(-5/8) = %s, tail bound = %s" % (
        mp.nstr(S(5, P11, r2), 8), mp.nstr(mpf(2000) ** (-mpf(5) / 8), 6),
        mp.nstr(mpf(5) ** r2 * mpf(87) / 10000 / 2000, 6)))
    print("  (c) 7^(-5/2) = %s, (7/25)^(5/2) = %s, sum_{11<=q<=2000} (7/q)^(5/2) = %s, tail bound = %s" % (
        mp.nstr(mpf(7) ** (-r1), 8), mp.nstr((mpf(7) / 25) ** r1, 8), mp.nstr(S(7, P11, r1), 8),
        mp.nstr(mpf(7) ** r1 * mpf(9) / 400 / 2000, 6)))
    print("      2^(-5/2) = %s, (4/5)^(5/2) = %s, sum_{11<=q<=2000} (4/q)^(5/2) = %s, tail bound = %s" % (
        mp.nstr(mpf(2) ** (-r1), 8), mp.nstr((mpf(4) / 5) ** r1, 8), mp.nstr(S(4, P11, r1), 8),
        mp.nstr(mpf(4) ** r1 * mpf(9) / 400 / 2000, 6)))
    # the three polynomial inequalities, with the rounded constants of the paper
    d = mpf("0.0147")
    print("  (b) polynomial inequality:", (1 + mpf("0.2138") * d) * (1 + d ** 2) * (1 + mpf("0.4135") * d)
          < (1 + d) * (1 - mpf("0.3451") * d))
    d = mpf("0.0078")
    print("  (c) polynomial inequality 1:", (1 + mpf("0.0415") * d) * (1 + d ** 2)
          < (1 + d) * (1 - mpf("0.9286") * d))
    d = mpf(1) / 32
    print("  (c) polynomial inequality 2:", (1 + mpf("0.1768") * d) * (1 + mpf("0.5725") * d)
          < (1 + d) * (1 - mpf("0.2293") * d))


def upper():
    print("== Proposition (at most nine / eleven components, 1 < r <= 21/8) ==")
    r2 = mpf(21) / 8
    P11 = [q for q in PR if 11 <= q <= 2000]
    print("    sum_{11<=q<=2000} (8/q)^(21/8) =", mp.nstr(S(8, P11, r2), 8))
    for q in (11, 13, 17, 19):
        print("    sum_{%d<q'<=2000} (%d/q')^(21/8) = %s" % (
            q, q, mp.nstr(S(q, [x for x in PR if q < x <= 2000], r2), 8)))
    print("    7 vs 9 and tau        :", mp.nstr(S(7, [9] + P11, r2), 8))
    print("    7 vs 8 and tau        :", mp.nstr(S(7, [8] + P11, r2), 8))
    print("    5 vs 8, 7 and tau     :", mp.nstr(S(5, [8, 7] + P11, r2), 8))
    print("    4 vs 8, 5, 7 and tau  :", mp.nstr(S(4, [8, 5, 7] + P11, r2), 8))
    c = [(mpf(3) / m) ** r2 for m in (4, 9, 5, 7)] + [S(3, P11, r2)]
    e1 = sum(c)
    e2 = sum(c[i] * c[j] for i in range(5) for j in range(i + 1, 5))
    print("    3 vs 4, 9, 5, 7, tau  : e1 = %s, e2 = %s, 3^(-21/8) = %s, e1 + e2 3^(-21/8) = %s" % (
        mp.nstr(e1, 8), mp.nstr(e2, 8), mp.nstr(mpf(3) ** (-r2), 8),
        mp.nstr(e1 + e2 * mpf(3) ** (-r2), 8)))
    r1 = mpf(5) / 2
    print("    (3/4)^(5/2) + (3/5)^(5/2) + (3/20)^(5/2) =", mp.nstr(S(3, [4, 5, 20], r1), 8))
    ok = True
    for k in range(101, 263):
        r = mpf(k) / 100
        T7 = T(7, r)
        ok &= w(8, r) <= T7
        ok &= w(7, r) <= w(9, r) * w(49, r) * T7 and w(7, r) <= w(8, r) * w(49, r) * T7
        ok &= w(5, r) <= w(8, r) * w(25, r) * w(7, r) * T7
        ok &= w(4, r) <= w(8, r) * w(5, r) * w(7, r) * T7 and b5(r)
    print("    w(8) <= T_7 and the five inequalities hold for r = 1.01, 1.02, ..., 2.62:", ok)
    # the chains
    chainV = [1, 7, 5, 35, 4, 28, 20, 140, 3, 21, 15, 105, 12]
    chainW = [2, 14, 10, 70]
    for r in ("2.3", "2.44", "2.47", "2.478", "2.49", "2.5", "2.55", "2.61", "2.6136", "2.6137",
              "2.62", "2.625"):
        r = mpf(r)
        I = twentyfour(r)
        links = {}
        for ch in (chainV, chainW):
            for a, b in zip(ch, ch[1:]):
                links[(a, b)] = I[b][0] <= I[a][1]
        broken = [k for k, v in links.items() if not v]
        print("    r = %-7s strongly mighty: %-5s K7: %-5s K4: %-5s components: %2d   broken links: %s" % (
            r, strongly_mighty(r), k7(r), k4(r), components(list(I.values())), broken))


def lower(N):
    print("== Proposition (at least nine / eleven components, r >= 5/2) ==")
    bad = 0
    for r in [mpf(5) / 2, mpf("2.55"), mpf("2.6"), mpf("2.6136"), mpf("2.6137"), mpf("2.62"),
              mpf(21) / 8, mpf("2.7"), mpf(3), mpf(4), mpf(6), mpf(10)]:
        T5, T7 = T(5, r), T(7, r)
        sm = strongly_mighty(r)
        assert mighty(5, r) and mighty(7, r) and k7(r) and k4(r)
        assert abs(T5 - w(7, r) * T7) < mpf(10) ** (-25)
        assert w(4, r) * w(5, r) <= w(3, r)
        H = {
            "H84": (max(w(4, r) * w(3, r) * w(25, r) * w(49, r) * T7, w(8, r) * w(3, r) * w(5, r) * T5),
                    w(4, r) * w(3, r) * w(7, r)),
            "H42": (w(2, r) * w(3, r) * w(25, r) * w(49, r) * T7, w(2, r) * w(3, r) * w(7, r)),
            "H20": (w(4, r) * w(9, r) * w(25, r) * T5, w(4, r) * w(5, r)),
            "H10": (w(2, r) * w(9, r) * w(25, r) * T5, w(2, r) * w(5, r)),
        }
        G = {
            "G1": (w(4, r) * w(3, r) * w(25, r) * T5, w(4, r) * w(3, r) * w(5, r)),
            "G2": (w(4, r) * w(3, r) * w(5, r) * T5, w(2, r)),
            "G3": (w(2, r) * w(9, r) * w(5, r) * T5, w(2, r) * w(3, r)),
            "G4": (w(2, r) * w(3, r) * w(25, r) * T5, w(2, r) * w(3, r) * w(5, r)),
            "G5": (w(4, r) * w(3, r) * w(5, r) * w(49, r) * T7, w(4, r) * w(3, r) * w(5, r) * w(7, r)),
            "G6": (w(2, r) * w(3, r) * w(5, r) * w(49, r) * T7, w(2, r) * w(3, r) * w(5, r) * w(7, r)),
        }
        assert H["H84"][0] < H["H84"][1] and H["H42"][0] < H["H42"][1]
        assert (H["H20"][0] < H["H20"][1]) == sm and (H["H10"][0] < H["H10"][1]) == sm
        f = lambda n: sigstar(n, r)
        seq = [f(1), H["H84"], f(84), G["G1"], f(60), G["G5"], f(420), G["G2"], f(2), G["G3"], f(6),
               H["H42"], f(42), G["G4"], f(30), G["G6"], f(210)]
        if sm:
            seq = [f(1), H["H20"], f(20), H["H84"], f(84), G["G1"], f(60), G["G5"], f(420), G["G2"],
                   f(2), H["H10"], f(10), G["G3"], f(6), H["H42"], f(42), G["G4"], f(30), G["G6"],
                   f(210)]
        flat = []
        for s in seq:
            flat.extend(s if isinstance(s, tuple) else (s,))
        assert all(flat[i] <= flat[i + 1] for i in range(len(flat) - 1)), "order"
        cnt = 0
        for n in range(1, N + 1):
            v = sigstar(n, r)
            for lo, hi in H.values():
                if lo < v < hi:
                    cnt += 1
        bad += cnt
        print("    r = %-8s strongly mighty: %-5s order of the %d values: ok   values (n <= %d) inside "
              "H84, H42, H20, H10: %d" % (mp.nstr(r, 6), sm, 11 if sm else 9, N, cnt))
    print("    total number of violations:", bad)


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 60000
    thresholds()
    upper()
    lower(N)
