from flat import *
from sympy import factorint
mp.dps = 40
for r in ["4.3170", "4.3173", "4.31739", "4.3174", "4.3175", "4.3180", "4.3192", "4.3194", "4.3200", "4.33"]:
    ivs, mighty, P, TP = flat(mpf(r))
    comps, minslack = components(ivs)
    print(r, "N =", len(comps), "mighty", mighty, "#flat", len(ivs))
r = mpf("4.3173")
ivs, mighty, P, TP = flat(r)
comps, _ = components(ivs)
for i,c in enumerate(comps):
    if c[2] in (2558160, 33256080):
        print(i, "n =", c[2], factorint(c[2]), " m =", c[3], factorint(c[3]), "x=", mp.nstr(c[0], 15), "y=", mp.nstr(c[1], 15),
              "gap_after=", mp.nstr(comps[i+1][0]-c[1], 8) if i+1 < len(comps) else "")
