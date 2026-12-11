# Counterexamples to two monotonicity conjectures on ranges of divisor functions and examples of unitary Zubrilina numbers

Paper, Lean 4 formalization and numerical programs. The paper is [paper/main.pdf](paper/main.pdf).

For a real number `r > 1`, let `C_r` and `N*(-r)` be the numbers of connected components of the
closures of the ranges of the divisor function `σ_{-r}` and of the unitary divisor function
`σ*_{-r}`. The paper proves that

- `N*(-r) = C_r = 251, 253, 252, 251` at `r = 43/10, 431/100, 95/22, 108/25`, which disproves the
  monotonicity conjectures of Defant (arXiv:1507.02654, Conjecture 3.2) and of Achenjang and
  Berger (arXiv:1808.07550, Section 7);
- `N*(t)` is never equal to 4, to 6 or to 10, so that 4, 6 and 10 are unitary Zubrilina numbers;
  more precisely, `N*(-r) ≤ 3`, `= 5` or `≥ 7`, and `N*(-r) ≤ 9` or `≥ 11`, according to explicit
  inequalities between local factors, with `N*(-r) = 5` on `[7/3, 12/5]` and
  `N*(-r) ∈ {9, 11}` on `[5/2, 21/8]`;
- for large exponents: `N*(-r) ≥ ∏_{p ≤ Q} (1 + ⌊log_p Q⌋) ≥ 2^π(Q)` whenever `r ≥ Q + 1`
  (so `N*(-r) ≥ 2^π(r-1)` and `N*(-r) → ∞`), with an exact decomposition of the number of
  components behind it; an explicit upper bound, so that `N*(-r)` is finite for every `r > 1`;
  the function `r ↦ N*(-r)` is lower semicontinuous on `(1, ∞)` and has arbitrarily large
  upward jumps; and if its decreases are bounded, then there are infinitely many unitary Zubrilina
  numbers.

Whether there are infinitely many unitary Zubrilina numbers (Defant's Conjecture 3.1) remains
open: the last statement is conditional, and the (non-rigorous) computations reported in
Section 10 of the paper suggest that the decreases of `N*(-r)` are not bounded.

All theorems, corollaries and propositions of the paper are formalized in Lean 4 with Mathlib.

## Contents

| folder | contents |
|---|---|
| `paper/` | the paper: `main.tex`, `main.pdf` |
| `UnitaryRanges/` | the Lean formalization; its `README.md` lists the formal statements, relates them to the statements of the paper, and says what is not formalized |
| `numerics/` | Python programs (mpmath, sympy) for the numerical experiments, which are not rigorous; `gen_lean.py` and `gen_ten.py` generate the certificates and tables checked in Lean, and `refcheck.py` checks the certificates independently in exact integer arithmetic |

## Checking the formal proofs

```bash
cd UnitaryRanges
lake exe cache get   # download the precompiled Mathlib
lake build           # about ten minutes
lake env lean Audit.lean
```

The last command prints the axioms used by the main statements; each line should read
`depends on axioms: [propext, Classical.choice, Quot.sound]`.

## License

Copyright 2026 Luv Udeshi.

Everything in this repository except the paper is licensed under the Apache License, Version 2.0;
see [LICENSE](LICENSE). This covers in particular the Lean formalization in `UnitaryRanges/` and the
programs in `numerics/`. The paper (`paper/main.tex` and `paper/main.pdf`) is not covered by that
license: all rights to it are reserved by the author.
