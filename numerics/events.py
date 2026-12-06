from flat import *
import sys
mp.dps = 30

def sig(r):
    ivs, mighty, P, TP = flat(r)
    comps, minslack = components(ivs)
    # signature independent of P: use labels with left n and (m, P)
    return tuple((c[2], c[3]) for c in comps), tuple(mighty)

def refine(lo, slo, hi, shi, out, tol=1e-10):
    """record all signature changes in (lo,hi]"""
    if slo == shi:
        return
    if hi - lo < tol:
        out.append((hi, slo, shi))
        return
    mid = (lo + hi) / 2
    smid = sig(mid)
    refine(lo, slo, mid, smid, out, tol)
    refine(mid, smid, hi, shi, out, tol)

if __name__ == "__main__":
    lo, hi, step = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
    r = lo
    s = sig(r)
    print(f"start r={r} N={len(s[0])} mighty={list(s[1])}")
    while r < hi - 1e-12:
        r2 = r + step
        s2 = sig(r2)
        out = []
        refine(r, s, r2, s2, out)
        for (rr, a, b) in out:
            na, nb = len(a[0]), len(b[0])
            note = ""
            if a[1] != b[1]: note = f" mighty-> {list(b[1])}"
            if na != nb or note:
                print(f"r~{rr:.9f}: N {na} -> {nb}{note}", flush=True)
        r, s = r2, s2
