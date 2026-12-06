from fastflat import *
import math
def comps(r):
    ivs, mighty = flat(r)
    return ivs, mighty
for (ra, rb) in [(4.3173, 4.3175), (4.3192, 4.3194)]:
    A, mA = comps(ra); B, mB = comps(rb)
    print("r", ra, len(A), mA, " -> r", rb, len(B), mB)
    SA = {(c[2], c[3]) for c in A}; SB = {(c[2], c[3]) for c in B}
    print("  only before:", sorted(SA - SB))
    print("  only after :", sorted(SB - SA))
    # print neighbourhood in A of changed comps
    for i, c in enumerate(A):
        if (c[2], c[3]) in SA - SB:
            print("   before idx", i, "n=", c[2], "m=", c[3], "x=%.10f y=%.10f" % (c[0], c[1]),
                  "gap_after=%.3e" % (A[i+1][0]-c[1]) if i+1 < len(A) else "")
    for i, c in enumerate(B):
        if (c[2], c[3]) in SB - SA:
            print("   after  idx", i, "n=", c[2], "m=", c[3], "x=%.10f y=%.10f" % (c[0], c[1]),
                  "gap_after=%.3e" % (B[i+1][0]-c[1]) if i+1 < len(B) else "")
