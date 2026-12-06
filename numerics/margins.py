"""Margins (in multiplicative terms, relative) of all gaps / overlaps at given r, high precision."""
from flat import *
import sys
mp.dps = 50
def margins(r):
    ivs, mighty, P, TP = flat(mpf(r))
    # sweep with running max
    gaps = []; slacks = []
    runmax = ivs[0][1]
    for (x, y, n, m) in ivs[1:]:
        if x <= runmax:
            slacks.append(runmax - x)
        else:
            gaps.append(x - runmax)
        if y > runmax: runmax = y
    return len(ivs), len(gaps)+1, min(gaps), min(slacks), TP, mighty
for r in sys.argv[1:]:
    nfl, N, mg, ms, TP, mighty = margins(r)
    print(f"r={r}: flat={nfl} N={N} min gap={mp.nstr(mg,5)} min overlap slack={mp.nstr(ms,5)} T_P={mp.nstr(TP,8)} mighty={mighty}")
