# Counterexamples to two monotonicity conjectures on ranges of divisor functions and examples of unitary Zubrilina numbers

Paper, Lean 4 formalization and numerical programs. The paper is [paper/main.pdf](paper/main.pdf).

For a real number `r > 1`, let `C_r` and `N*(-r)` be the numbers of connected components of the
closures of the ranges of the divisor function `σ_{-r}` and of the unitary divisor function
`σ*_{-r}`. The paper proves that

- `N*(-r) = C_r = 251, 253, 252, 251` at `r = 43/10, 431/100, 95/22, 108/25`, which disproves the
  monotonicity conjectures of Defant (arXiv:1507.02654, Conjecture 3.2) and of Achenjang and
  Berger (arXiv:1808.07550, Section 7);
- `N*(t)` is never equal to 4 or to 6, so that 4 and 6 are unitary Zubrilina numbers.

All theorems, corollaries and propositions of the paper are formalized in Lean 4 with Mathlib.

## Contents

| folder | contents |
|---|---|
| `paper/` | the paper: `main.tex`, `main.pdf` |
| `UnitaryRanges/` | the Lean formalization; its `README.md` lists the formal statements, relates them to the statements of the paper, and says what is not formalized |
| `numerics/` | Python programs (mpmath, sympy) for the numerical experiments, which are not rigorous; `gen_lean.py` generates the certificates checked in Lean, and `refcheck.py` checks the same certificates independently in exact integer arithmetic |

## Checking the formal proofs

```bash
cd UnitaryRanges
lake exe cache get   # download the precompiled Mathlib
lake build           # about five minutes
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
