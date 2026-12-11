# UnitaryRanges

Lean 4 / Mathlib formalization accompanying the paper
*Counterexamples to two monotonicity conjectures on ranges of divisor functions and examples of unitary Zubrilina numbers*
(`../paper/main.pdf`).

## What is proved

Let `σ*_t` be the unitary divisor function and `σ_t` the ordinary divisor function with a real
exponent `t`, let `N*(t)` be the number of connected components of the closure of `σ*_t(ℕ)`, and
let `C_r` be the number of connected components of the closure of `σ_{-r}(ℕ)`.

### Non-monotonicity (`UnitaryRanges/Main.lean`)

| Lean name | statement |
|---|---|
| `Nstar_43_10`, `Nstar_431_100`, `Nstar_95_22`, `Nstar_108_25` | `N*(-43/10) = 251`, `N*(-431/100) = 253`, `N*(-95/22) = 252`, `N*(-108/25) = 251` |
| `Nstar_not_monotone` | `r ↦ N*(-r)` is not monotonically increasing on `(1, ∞)` (Defant's Conjecture 3.2, arXiv:1507.02654, is false) |
| `Nstar_levelSet_not_ordConnected` | `{t : N*(t) = 251}` is not an interval |
| `Cnum_43_10`, `Cnum_431_100`, `Cnum_95_22`, `Cnum_108_25` | `C_{43/10} = 251`, `C_{431/100} = 253`, `C_{95/22} = 252`, `C_{108/25} = 251` |
| `Cnum_not_monotone` | `r ↦ C_r` is neither nondecreasing nor nonincreasing on `(1, ∞)` (the monotonicity conjecture of Achenjang and Berger is false) |
| `Cnum_levelSet_Ioi_not_ordConnected`, `Cnum_levelSet_not_ordConnected` | neither `{r > 1 : C_r = 251}` nor `{r : C_r = 251}` is an interval |

### The numbers 4 and 6 are unitary Zubrilina numbers (`UnitaryRanges/ZubMain.lean`, `UnitaryRanges/ZubSixMain.lean`)

For `r > 1` and a prime `p` let `T_p = tail (unitarySigma (-r)) p` be the supremum of `σ*_{-r}`
over the integers all of whose prime factors exceed `p`, and say that `p` is *mighty* for `r` if
`(1 + p^(-2r)) T_p < 1 + p^(-r)` (`Mighty p r`).

| Lean name | statement |
|---|---|
| `Nstar_ne_four`, `Nstar_ne_six`, `Nstar_ne_four_and_ne_six` | `N*(t) ≠ 4` and `N*(t) ≠ 6` for every real `t` |
| `Nstar_le_three` | if `r > 1` and 5 is not mighty, then `N*(-r) ≤ 3` |
| `Nstar_eq_five` | if `r > 1`, 5 is mighty and 7 is not mighty, then `N*(-r) = 5` |
| `seven_le_Nstar` | if `r > 1` and 7 is mighty, then `N*(-r) ≥ 7` |
| `not_mighty_five`, `mighty_five` | 5 is not mighty for `1 < r ≤ 11/5` and mighty for `r ≥ 7/3` |
| `not_mighty_seven`, `mighty_seven` | 7 is not mighty for `1 < r ≤ 12/5` and mighty for `r ≥ 49/20` |
| `Nstar_eq_five_of_mem_Icc` | `N*(-r) = 5` for `7/3 ≤ r ≤ 12/5` |
| `Nstar_eq_top_of_nonneg`, `Nstar_eq_one` | `N*(t) = ∞` for `t ≥ 0`, and `N*(t) = 1` for `-1 ≤ t < 0` |

### The number 10 is a unitary Zubrilina number (`UnitaryRanges/ZubTenMain.lean`)

Say that 5 is *strongly mighty* for `r` if `(1 + 9^(-r)) (1 + 25^(-r)) T_5 < 1 + 5^(-r)`
(`StronglyMighty r`).

| Lean name | statement |
|---|---|
| `Nstar_ne_ten`, `Nstar_ne_four_six_ten` | `N*(t) ≠ 10` for every real `t`; together with the above, `N*(t) ∉ {4, 6, 10}` |
| `Nstar_le_nine` | if `r > 1` and 5 is not strongly mighty, then `N*(-r) ≤ 9` |
| `eleven_le_Nstar` | if `r > 1` and 5 is strongly mighty, then `N*(-r) ≥ 11` |
| `not_stronglyMighty`, `stronglyMighty` | 5 is not strongly mighty for `1 < r ≤ 5/2` and strongly mighty for `r ≥ 21/8` |
| `nine_le_Nstar`, `Nstar_le_eleven` | `N*(-r) ≥ 9` for `r ≥ 5/2`, and `N*(-r) ≤ 11` for `5/2 ≤ r ≤ 21/8` |
| `Nstar_eq_nine_or_eleven` | `N*(-r) ∈ {9, 11}` for `5/2 ≤ r ≤ 21/8` |
| `Nstar_eq_nine`, `Nstar_eq_eleven` | `N*(-r) = 9` if `r ≥ 5/2` and 5 is not strongly mighty; `N*(-r) = 11` if `1 < r ≤ 21/8` and 5 is strongly mighty |
| `Nstar_five_halves`, `Nstar_twentyone_eighths` | `N*(-5/2) = 9` and `N*(-21/8) = 11` |

### Large exponents (`UnitaryRanges/LargeLower.lean`, `LargeSemicont.lean`, `LargeUpper.lean`, `LargeJumps.lean`)

For a natural number `n` let `udiv n` be the set of unitary divisors of `n` and
`udivLe Q n` the set of those that are at most `Q`.

| Lean name | statement |
|---|---|
| `usig_numComponents_eq_sum` | if `r > 1`, `r ≥ Q + 1` and `C ⊆ ℕ`, then the number of components of the closure of `σ*_{-r}(C)` is the sum, over the sets `a ⊆ {0, …, Q}`, of the numbers of components of the closures of `σ*_{-r}({n ∈ C : udivLe Q n = a})` |
| `card_divisors_lcmUpto_le_Nstar`, `card_divisors_lcmUpto`, `two_pow_primeCounting_le_card` | if `r > 1` and `r ≥ Q + 1`, then `N*(-r)` is at least the number of divisors of `lcm(1, …, Q)`, which is `∏_{p ≤ Q} (1 + ⌊log_p Q⌋) ≥ 2^π(Q)` |
| `two_pow_primeCounting_le_Nstar`, `le_Nstar_of_two_pow` | `N*(-r) ≥ 2^π(Q)` for `r ≥ Q + 1`, and `N*(-r) ≥ Q` for `r ≥ 2^Q + 1` |
| `sqrt_lt_card_primes` | for `n ≥ 3042` the interval `(n, 2n]` contains more than `√(2n)` primes |
| `Nstar_le_prod_clog`, `Nstar_lt_top` | if `r > 1`, `P ≥ 3042`, `4^r ≤ 2P` and `P' > P` is prime, then `N*(-r) ≤ ∏_{p ≤ P} ⌈log_p P'⌉`; hence `N*(-r) < ∞` for every `r > 1` |
| `usig_numComponents_lsc`, `Nstar_lsc`, `Nstar_lowerSemicontinuous` | lower semicontinuity in `r` of the number of components of the closure of `σ*_{-r}(C)`, for every `C ⊆ ℕ`; in particular `r ↦ N*(-r)` is lower semicontinuous on `(1, ∞)` |
| `Nstar_jump` | for every `J ≥ 1` there is `r₀ ≥ 2^J + 1` such that every interval `(r₀, r₀ + ε)` contains an `r` with `N*(-r) ≥ N*(-r₀) + J` |
| `infinite_zubrilina_of_bounded_decrease` | if `N*(-r) ≤ N*(-s) + C` for all `1 < r < s`, then for every `M` there is `m ≥ M` with `N*(t) ≠ m` for all real `t` |
| `infinite_zubrilina_or_unbounded_decrease` | there are infinitely many unitary Zubrilina numbers, or for every `C` there are `1 < r < s` with `N*(-r) > N*(-s) + C` |

The infinitude of unitary Zubrilina numbers itself (Defant's Conjecture 3.1) is not proved.

### Definitions

The statements above rest on the following definitions (`UnitaryRanges/Defs.lean`,
`UnitaryRanges/Main.lean`, `UnitaryRanges/ZubSixMain.lean`, `UnitaryRanges/ZubTenMain.lean`).

```lean
noncomputable def unitarySigma (t : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), (d : ℝ) ^ t
noncomputable def sigmaR (t : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ) ^ t
def posRange (f : ℕ → ℝ) : Set ℝ := f '' {n | 0 < n}
noncomputable def numComponents (K : Set ℝ) : ℕ∞ := ENat.card (ConnectedComponents K)
noncomputable def Nstar (t : ℝ) : ℕ∞ := numComponents (closure (posRange (unitarySigma t)))
noncomputable def Cnum (r : ℝ) : ℕ∞ := numComponents (closure (posRange (sigmaR (-r))))

def Rough (k n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → k < p
noncomputable def tail (f : ℕ → ℝ) (k : ℕ) : ℝ := sSup (f '' {n | Rough k n})
def Mighty (p : ℕ) (r : ℝ) : Prop :=
  (1 + ((p : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) p < 1 + (p : ℝ) ^ (-r)
def StronglyMighty (r : ℝ) : Prop :=
  (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 <
    1 + (5 : ℝ) ^ (-r)

def udiv (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => Nat.Coprime d (n / d))
def udivLe (Q n : ℕ) : Finset ℕ := (udiv n).filter (fun d => d ≤ Q)
```

A set of real numbers is an interval if and only if it is order connected (`Set.OrdConnected`).

## Correspondence with the paper

| paper | Lean | file |
|---|---|---|
| Theorem 1.3 | `Nstar_43_10`, `Nstar_431_100`, `Nstar_95_22`, `Nstar_108_25`, `Cnum_43_10`, `Cnum_431_100`, `Cnum_95_22`, `Cnum_108_25` | `Main.lean` |
| Corollary 1.4 | `Nstar_not_monotone`, `Cnum_not_monotone`, `Nstar_levelSet_not_ordConnected`, `Cnum_levelSet_Ioi_not_ordConnected` | `Main.lean` |
| Theorem 1.5 | `Nstar_ne_four_six_ten` | `ZubTenMain.lean` |
| Theorem 1.6 | (a) `Nstar_le_three`, (b) `Nstar_eq_five`, (c) `seven_le_Nstar`; the thresholds are `not_mighty_five`, `mighty_five`, `not_mighty_seven`, `mighty_seven`; the last assertion is `Nstar_eq_five_of_mem_Icc` | `ZubSixMain.lean` |
| Theorem 1.7 | (a) `Nstar_le_nine`, (b) `eleven_le_Nstar`; the thresholds are `not_stronglyMighty`, `stronglyMighty`; the last two assertions are `Nstar_eq_nine_or_eleven`, `Nstar_five_halves`, `Nstar_twentyone_eighths` | `ZubTenMain.lean` |
| the numbers `T_k` of Section 2 | `tail` | `Defs.lean` |
| Lemma 2.1 | `tail_pred_eq`, `tail_pred_le` | `Tail.lean` |
| Definition 2.2 | `OptsValid` | `Defs.lean` |
| Theorem 2.3 | `closure_posRange_eq`; hypothesis (B) is `LargeOK`, hypothesis (C) is the argument `hsmall` | `Structure.lean` |
| Lemmas 2.4, 2.5, 2.6 | `structure_rough_dense`, `structure_fill`, `structure_cover` | `Structure.lean` |
| Lemma 3.1 | `uOpts_valid` | `Unitary.lean` |
| Lemma 3.2 | `oOpts_valid` | `Ordinary.lean` |
| Lemma 3.3 | for `σ*_{-r}`: `usig_largeOK_of_sum` (every `r > 1`); for `σ_{-r}`: `sigmaR_largeOK` (see below) | `ZubBasic.lean`, `Ordinary.lean` |
| Lemma 3.4 | `telescope4`, `tail_le_of_localBound4`, `tail_le_prod`, with `usig_localBound4` and `sigmaR_localBound4` | `Numeric.lean`, `Unitary.lean`, `Ordinary.lean` |
| Proposition 4.1 | `twenty_primes` | `Density.lean` |
| Proposition 4.2 | `density` | `Density.lean` |
| Lemma 5.1 | `sweep_sound`; the procedure is `sweep` | `Count.lean`, `Checker.lean` |
| Section 5, inequalities (5) | `lOK_sound` | `Numeric.lean` |
| Section 5, the count | `count_sound`, `UCert.sound`, `OCert.sound`, and the eight certificates | `Count.lean`, `Unitary.lean`, `Ordinary.lean`, `Certificates.lean` |
| Lemma 7.1 | `five_not_mighty`, `five_mighty`, `seven_not_mighty`, `seven_mighty` | `ZubMighty.lean`, `ZubSixMighty.lean` |
| Lemma 7.2 | `usig_largeOK_of_chain` | `ZubBasic.lean` |
| Proposition 7.3 | `usig_numComponents_le_three` | `ZubUpper.lean` |
| Proposition 7.4 | `usig_five_le_numComponents` | `ZubLower.lean` |
| Proposition 7.5 | `usig_numComponents_le_five` | `ZubSixUpper.lean` |
| Proposition 7.6 | `usig_seven_le_numComponents` | `ZubSixLower.lean` |
| Section 8, identity (16) | `ten_tail_five_eq` | `ZubTenBasic.lean` |
| Lemma 8.1 | (a) `not_stronglyMighty` (from `ten_not_strong`), (b) `stronglyMighty` (from `ten_strong`), (c) `ten_seven_strong`, `ten_four_strong` | `ZubTenMain.lean`, `ZubTenMighty.lean` |
| Proposition 8.2 | (a) `usig_numComponents_le_nine`, (b) `usig_numComponents_le_eleven`; the description by twenty-four intervals is `tenUpper_closure_eq` | `ZubTenUpper.lean` |
| Proposition 8.3 | (a) `usig_nine_le_numComponents`, (b) `usig_eleven_le_numComponents` | `ZubTenLower.lean` |
| proof of Theorem 1.5, exponents `t ≥ -1` | `Nstar_eq_top_of_nonneg`, `Nstar_eq_one` | `ZubSmall.lean`, `ZubSixSmall.lean`, `ZubSixMain.lean` |
| Theorem 1.8 | (a) `card_divisors_lcmUpto_le_Nstar` with `card_divisors_lcmUpto` and `two_pow_primeCounting_le_card`; the two special cases are `two_pow_primeCounting_le_Nstar` and `le_Nstar_of_two_pow`; (b) `Nstar_le_prod_clog`, `Nstar_lt_top` | `LargeLower.lean`, `LargeUpper.lean` |
| Theorem 1.9 | (a) `Nstar_lowerSemicontinuous`, (b) `Nstar_jump` | `LargeJumps.lean` |
| Corollary 1.10 | `infinite_zubrilina_of_bounded_decrease`, `infinite_zubrilina_or_unbounded_decrease` | `LargeJumps.lean` |
| Section 9, the facts on `U(ab)` and `U(p^e)` | `mem_udiv_mul`, `mem_udiv_prime_pow` | `LargeJumps.lean` |
| Lemma 9.1 | `sum_rpow_le_tailB`, `tailB_lt`; the number `τ_q` is `tailB q r` | `LargeLower.lean` |
| Lemma 9.2 | (a) `usig_sep_aux`, (b) `exists_sep_const` with `usig_class_sep` | `LargeLower.lean` |
| Lemma 9.3 | `numComponents_biUnion_eq_sum` | `LargeTopology.lean` |
| Theorem 9.4 | `usig_numComponents_eq_sum` (from `numComponents_closure_image_eq_sum`) | `LargeLower.lean`, `LargeTopology.lean` |
| proof of Theorem 1.8(a) | `udivLe_injOn_divisors_lcmUpto`, `card_le_numComponents_of_injOn` | `LargeLower.lean` |
| Lemma 9.5 | `numComponents_closure_image_lsc` | `LargeSemicont.lean` |
| Lemma 9.6 | `usig_sub_le_zetaR`; `ζ(r)` is `zetaR r = ∑' k : ℕ, k^(-r)` | `LargeSemicont.lean` |
| Proposition 9.7 | `usig_numComponents_lsc` | `LargeSemicont.lean` |
| Proposition 9.8 | `sqrt_lt_card_primes` | `LargeUpper.lean` |
| proof of Theorem 1.8(b) | `usig_largeOK_of_large`, `numComponents_biUnion_Icc_le` | `LargeUpper.lean` |
| Lemma 9.10 | (a) `class_two_pow_eq`, `numComponents_class_two_pow`; (b) `Nstar_eq_mul_add`; the set `R` is `oddCore (2 ^ J)` | `LargeJumps.lean` |
| proof of Theorem 1.9(b) | `coreCount_le_Nstar`, `le_coreCount`, `coreCount_lsc`, `classCount_lsc` | `LargeJumps.lean` |

The statements are formalized in the generality in which the paper uses them:

* Theorem 2.3 and Lemmas 2.1, 3.1, 3.2 and 5.1 are proved in general.
* For `σ*_{-r}`, Lemma 3.3 and hypothesis (C) (`usig_tail_small`) are proved for every `r > 1`.
* For `σ_{-r}`, Lemma 3.3 and hypothesis (C) are only proved in the case needed for
  Theorem 1.3: `sigmaR_largeOK` gives hypothesis (B) for the primes `q > 19` when
  `4 ≤ r ≤ 108/25` (it combines Lemma 3.3 with Proposition 4.2), and hypothesis (C) follows from
  `hsmall_of_localBound4` when `r ≥ 4`.
* Lemma 3.4 is proved for every multiplicative function whose local factors satisfy
  `f(q^e) ≤ q^4 / (q^4 - 1)` (`LocalBound4`), which covers both divisor functions when `r ≥ 4`.
* The formal statements about mighty primes refer to the supremum `T_p`.  The product formula
  `T_p = ∏_{q > p} (1 + q^(-r))` is not formalized, and it is not needed.
* Propositions 8.2 and 8.3 are stated in Lean with the condition on the prime 5 written out;
  by `stronglyMighty_iff` (which rests on the identity `T_5 = (1 + 7^(-r)) T_7`) this is the
  condition `StronglyMighty r` or its negation.
* The decimal values quoted in the proofs (for instance "the sum is 1.0527…") are not
  formalized as such; the formal proofs establish the inequalities in which they occur.
* In Section 9 the numbers of components are elements of `ℕ∞`, and all the statements hold with
  that meaning; finiteness of `N*(-r)` is `Nstar_lt_top`.  The classes of Theorem 9.4 are indexed
  in Lean by all subsets of `{0, …, Q}` (`(Finset.range (Q + 1)).powerset`); the subsets that are
  not of the form `udivLe Q n` (for instance those containing 0) give empty classes, which have
  no components.  The set `𝒜` of Lemma 9.10 is `otherClasses J`.
* In Theorem 1.8 the numbers `⌊log Q / log p⌋` and `⌈log P' / log p⌉` are `Nat.log p Q` and
  `Nat.clog p P'`, the products run over `Nat.primesLE`, and `Nat.lcmUpto Q` is the least common
  multiple of `1, …, Q`.  The bound `N*(-r) ≥ 2^π(r-1)` is `two_pow_primeCounting_le_Nstar` with
  `Q = ⌊r - 1⌋`.  Proposition 9.8 is stated with the integer square root
  (`Nat.sqrt (2 * n) < …`), which is equivalent.
* Lower semicontinuity is formalized in the form "if `k ≤ ν` at `r₀`, then `k ≤ ν` near `r₀`"
  for natural numbers `k` (`usig_numComponents_lsc`, `Nstar_lsc`), and for `N*` also in the form
  stated in Theorem 1.9(a) (`Nstar_lowerSemicontinuous`).  Lemma 9.5 is proved for real functions
  on an arbitrary type.

Not formalized: Remarks 3.5, 5.2, 7.7, 8.4, 9.9 and 9.11, Section 6, Section 10, Figure 1, and the
two columns of margins in Table 1 (the column `N` of that table is Theorem 1.3).  In particular the
improved upper bound of Remark 9.9, the statements on the ordinary divisor function in
Remark 9.11 and the decreases of `N*(-r)` reported in Section 10 are not formalized.

## Files

| file | contents |
|---|---|
| `Checker.lean` | the executable certificate checker on natural numbers (merge sort, interval sweep) |
| `Defs.lean` | real-number definitions: divisor functions, number of components, rough numbers, tails, options |
| `Tail.lean` | basic properties of the tails `T_k` |
| `Structure.lean` | the structure theorem `closure_posRange_eq` |
| `Count.lean` | soundness of the sweep: `sweep_sound`, `count_sound` |
| `Numeric.lean` | certified integer bounds for `m^(-a/b)`, primality by trial division, tail bounds |
| `DensityData.lean`, `Density.lean` | at least 20 primes in `(n, 2n]` for `n ≥ 1152` (`twenty_primes`), and `density` |
| `Unitary.lean`, `Ordinary.lean` | the two divisor functions: multiplicativity, local factors, valid options, `UCert.sound`, `OCert.sound` |
| `Certificates.lean` | the eight certificates and the proofs (`decide +kernel`) that the checker accepts them |
| `Main.lean` | the final statements on non-monotonicity |
| `ZubBasic.lean` | `σ*_{-r}` for all `r > 1`: boundedness, small tails, large primes; tools for bounding the number of components from above and from below |
| `ZubMighty.lean`, `ZubSixMighty.lean` | where the primes 5 and 7 are mighty (`five_not_mighty`, `five_mighty`, `seven_not_mighty`, `seven_mighty`) |
| `ZubUpper.lean`, `ZubSixUpper.lean` | at most 3 components if 5 is not mighty; at most 5 if 7 is not mighty |
| `ZubLower.lean`, `ZubSixLower.lean` | at least 5 components if 5 is mighty; at least 7 if 7 is mighty |
| `ZubSmall.lean`, `ZubSixSmall.lean` | the exponents `t ≥ -1` |
| `ZubMain.lean`, `ZubSixMain.lean` | the final statements on the numbers 4 and 6 |
| `ZubTenData.lean`, `ZubTenBasic.lean` | tables of bounds for `q^(-5/2)` and `q^(-21/8)` over the primes `7 < q ≤ 2000`; bounds for the tails `T_P` from such tables (`ten_tail_ge`, `ten_tail_le`); `ten_tail_five_eq` |
| `ZubTenMighty.lean` | where 5 is strongly mighty (`ten_not_strong`, `ten_strong`), and the two inequalities of Lemma 8.1(c) |
| `ZubTenUpper.lean` | the closure as a union of twenty-four intervals for `1 < r ≤ 21/8`; at most 9 components if 5 is not strongly mighty; at most 11 for `5/2 ≤ r ≤ 21/8` |
| `ZubTenLower.lean` | at least 9 components for `r ≥ 5/2`; at least 11 if 5 is strongly mighty |
| `ZubTenMain.lean` | the final statements on the number 10 |
| `LargeTopology.lean` | components of a finite union of pairwise separated sets; invariance of the number of components under `x ↦ c x` |
| `LargeLower.lean` | the tail estimate, the separation of the classes `{n : udivLe Q n = a}` for `r ≥ Q + 1`, the decomposition `usig_numComponents_eq_sum`, and the lower bounds for `N*(-r)` |
| `LargeSemicont.lean` | lower semicontinuity of the number of components under uniform perturbations and in the exponent `r` |
| `LargeUpper.lean` | more than `√(2n)` primes in `(n, 2n]` for `n ≥ 3042`; the upper bound `Nstar_le_prod_clog`; finiteness of `N*(-r)` |
| `LargeJumps.lean` | unitary divisors of coprime products; the classes `{1, 2^j}`; `Nstar_jump`; the relation with Defant's conjecture on unitary Zubrilina numbers |

## Checking

Toolchain: `leanprover/lean4:v4.37.0-rc2` with the matching Mathlib tag (see `lean-toolchain` and
`lakefile.toml`).

```bash
lake exe cache get   # download the precompiled Mathlib
lake build           # about ten minutes
lake env lean Audit.lean
```

`Audit.lean` prints the axioms used by the main theorems (155 statements); each line should read
`depends on axioms: [propext, Classical.choice, Quot.sound]`.
The development contains no `sorry`, no additional axioms and no `native_decide`: all the finite
computations are evaluated by the Lean kernel.

`lake build` prints many warnings and no errors.  The warnings are of three kinds, all harmless:
Mathlib's style linters (the files have no Mathlib copyright header; the generated data files
`Certificates.lean`, `DensityData.lean` and `ZubTenData.lean` have long lines), and Lake's repeated note that Mathlib
"is designed for use with the module system".  To see only what matters:

```bash
lake build 2>&1 | grep -E "error|sorry|Build completed"
```

which should print a single line, beginning with `Build completed successfully`.

The certificates in `Certificates.lean` and the table in `DensityData.lean` were generated by
`../numerics/gen_lean.py`; `../numerics/refcheck.py` checks the same certificates independently
in exact integer arithmetic.  The tables in `ZubTenData.lean` were generated by
`../numerics/gen_ten.py`.  `../numerics/zubrilina.py` and `../numerics/ten.py` recompute
(non-rigorously, with mpmath) the numbers quoted in Sections 7 and 8 of the paper and search the
ten gaps for values by brute force.  `../numerics/decreases.py` produces the (non-rigorous)
numbers on the decreases of `N*(-r)` for `4.6 < r ≤ 7.6` quoted in Section 10; its output is in
`../numerics/decreases_scan.txt` and `../numerics/decreases_hp.txt`.

## License

Apache License, Version 2.0; see the file `LICENSE` at the top of the repository.
