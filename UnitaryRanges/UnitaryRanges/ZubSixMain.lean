/-
The numbers 4 and 6 are unitary Zubrilina numbers: `N*(t) ∉ {4, 6}` for every real number `t`.

For `r > 1` and a prime `p` write `T_p = tail (unitarySigma (-r)) p` for the supremum of
`σ*_{-r}` over the `p`-rough integers.  The prime `p` is called *mighty* for the exponent `r` if
`(1 + p^(-2r)) * T_p < 1 + p^(-r)`.  We show, for `r > 1`:

* if `5` is not mighty, then `N*(-r) ≤ 3`;
* if `5` is mighty and `7` is not mighty, then `N*(-r) = 5`;
* if `7` is mighty, then `N*(-r) ≥ 7`.

Moreover `5` is not mighty for `r ≤ 11/5` and mighty for `r ≥ 7/3`, and `7` is not mighty for
`r ≤ 12/5` and mighty for `r ≥ 49/20`; in particular `N*(-r) = 5` for `7/3 ≤ r ≤ 12/5`.
-/
import UnitaryRanges.ZubMain
import UnitaryRanges.ZubSixMighty
import UnitaryRanges.ZubSixUpper
import UnitaryRanges.ZubSixLower
import UnitaryRanges.ZubSixSmall

namespace DivRanges

/-- The prime `p` is *mighty* for the exponent `r`: `(1 + p^(-2r)) * T_p < 1 + p^(-r)`, where
`T_p` is the supremum of `σ*_{-r}` over the `p`-rough integers. -/
def Mighty (p : ℕ) (r : ℝ) : Prop :=
  (1 + ((p : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) p < 1 + (p : ℝ) ^ (-r)

theorem mighty_five_iff {r : ℝ} : Mighty 5 r ↔
    (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 < 1 + (5 : ℝ) ^ (-r) := by
  simp [Mighty]

theorem mighty_seven_iff {r : ℝ} : Mighty 7 r ↔
    (1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7 < 1 + (7 : ℝ) ^ (-r) := by
  simp [Mighty]

/-! ### Where the primes 5 and 7 are mighty -/

/-- For `1 < r ≤ 11/5` the prime `5` is not mighty. -/
theorem not_mighty_five {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 11 / 5) : ¬ Mighty 5 r := by
  rw [mighty_five_iff, not_lt]
  exact five_not_mighty hr1 hr

/-- For `r ≥ 7/3` the prime `5` is mighty. -/
theorem mighty_five {r : ℝ} (hr : 7 / 3 ≤ r) : Mighty 5 r :=
  mighty_five_iff.mpr (five_mighty hr)

/-- For `1 < r ≤ 12/5` the prime `7` is not mighty. -/
theorem not_mighty_seven {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 12 / 5) : ¬ Mighty 7 r := by
  rw [mighty_seven_iff, not_lt]
  exact seven_not_mighty hr1 hr

/-- For `r ≥ 49/20` the prime `7` is mighty. -/
theorem mighty_seven {r : ℝ} (hr : 49 / 20 ≤ r) : Mighty 7 r :=
  mighty_seven_iff.mpr (seven_mighty hr)

/-- If `7` is mighty for an exponent `r > 1`, then so is `5`. -/
theorem Mighty.five_of_seven {r : ℝ} (hr : 1 < r) (h7 : Mighty 7 r) : Mighty 5 r := by
  apply mighty_five
  by_contra hcon
  exact not_mighty_seven hr (by linarith [not_le.mp hcon]) h7

/-! ### The number of components in terms of mightiness -/

/-- If `r > 1` and the prime `5` is not mighty, then `N*(-r) ≤ 3`. -/
theorem Nstar_le_three {r : ℝ} (hr : 1 < r) (h5 : ¬ Mighty 5 r) : Nstar (-r) ≤ 3 :=
  Nstar_le_three_of_not_mighty hr (not_lt.mp (mighty_five_iff.not.mp h5))

/-- If `r > 1` and the prime `5` is mighty, then `N*(-r) ≥ 5`. -/
theorem five_le_Nstar {r : ℝ} (hr : 1 < r) (h5 : Mighty 5 r) : 5 ≤ Nstar (-r) :=
  five_le_Nstar_of_mighty hr (mighty_five_iff.mp h5)

/-- If `r > 1` and the prime `7` is not mighty, then `N*(-r) ≤ 5`. -/
theorem Nstar_le_five {r : ℝ} (hr : 1 < r) (h7 : ¬ Mighty 7 r) : Nstar (-r) ≤ 5 := by
  have h7' := not_lt.mp (mighty_seven_iff.not.mp h7)
  have hr' : r ≤ 49 / 20 := by
    by_contra hcon
    exact h7 (mighty_seven (le_of_lt (not_le.mp hcon)))
  exact usig_numComponents_le_five hr hr' h7'

/-- If `r > 1` and the prime `7` is mighty, then `N*(-r) ≥ 7`. -/
theorem seven_le_Nstar {r : ℝ} (hr : 1 < r) (h7 : Mighty 7 r) : 7 ≤ Nstar (-r) := by
  have hr' : 12 / 5 ≤ r := by
    by_contra hcon
    exact not_mighty_seven hr (le_of_lt (not_le.mp hcon)) h7
  exact usig_seven_le_numComponents hr' (mighty_seven_iff.mp h7)

/-- If `r > 1`, the prime `5` is mighty and the prime `7` is not mighty, then `N*(-r) = 5`. -/
theorem Nstar_eq_five {r : ℝ} (hr : 1 < r) (h5 : Mighty 5 r) (h7 : ¬ Mighty 7 r) :
    Nstar (-r) = 5 :=
  le_antisymm (Nstar_le_five hr h7) (five_le_Nstar hr h5)

/-- `N*(-r) = 5` for `7/3 ≤ r ≤ 12/5`; in particular the value `5` is attained. -/
theorem Nstar_eq_five_of_mem_Icc {r : ℝ} (hr1 : 7 / 3 ≤ r) (hr2 : r ≤ 12 / 5) :
    Nstar (-r) = 5 := by
  have hr : 1 < r := by linarith
  exact Nstar_eq_five hr (mighty_five hr1) (not_mighty_seven hr hr2)

/-- For `r > 1`: `N*(-r) ≤ 3`, or `N*(-r) = 5`, or `N*(-r) ≥ 7`. -/
theorem Nstar_trichotomy {r : ℝ} (hr : 1 < r) :
    Nstar (-r) ≤ 3 ∨ Nstar (-r) = 5 ∨ 7 ≤ Nstar (-r) := by
  by_cases h5 : Mighty 5 r
  · by_cases h7 : Mighty 7 r
    · exact Or.inr (Or.inr (seven_le_Nstar hr h7))
    · exact Or.inr (Or.inl (Nstar_eq_five hr h5 h7))
  · exact Or.inl (Nstar_le_three hr h5)

/-! ### The exponents `t ≥ -1` -/

/-- For `t ≥ 0` the closure of the range of `σ*_t` has infinitely many connected components. -/
theorem Nstar_eq_top_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Nstar t = ⊤ :=
  sixSmall_numComponents_eq_top_of_nonneg ht

/-- For `-1 ≤ t < 0` the closure of the range of `σ*_t` is connected (it is `[1, ∞)`). -/
theorem Nstar_eq_one {t : ℝ} (ht1 : -1 ≤ t) (ht0 : t < 0) : Nstar t = 1 :=
  unitary_numComponents_eq_one ht1 ht0

/-! ### The numbers 4 and 6 are unitary Zubrilina numbers -/

/-- **`6` is a unitary Zubrilina number**: the closure of the range of the unitary divisor
function `σ*_t` never has exactly six connected components. -/
theorem Nstar_ne_six (t : ℝ) : Nstar t ≠ 6 := by
  intro h
  rcases le_or_gt 0 t with ht | ht
  · -- `t ≥ 0`: at least seven components
    have h7 : 7 ≤ Nstar t := unitary_seven_le_numComponents_of_nonneg ht
    rw [h] at h7
    exact absurd h7 (by decide)
  · rcases le_or_gt (-1) t with ht1 | ht1
    · -- `-1 ≤ t < 0`: the closure is connected
      have h1 : Nstar t = 1 := unitary_numComponents_eq_one ht1 ht
      rw [h] at h1
      exact absurd h1 (by decide)
    · -- `t < -1`
      have hr : 1 < -t := by linarith
      have h3 := Nstar_trichotomy hr
      rw [neg_neg, h] at h3
      rcases h3 with h3 | h5 | h7
      · exact absurd h3 (by decide)
      · exact absurd h5 (by decide)
      · exact absurd h7 (by decide)

/-- Defant's set `E*_6 = {t : N*(t) = 6}` is empty. -/
theorem Nstar_levelSet_six_eq_empty : {t : ℝ | Nstar t = 6} = ∅ :=
  Set.eq_empty_of_forall_notMem fun t ht => Nstar_ne_six t ht

/-- **`4` and `6` are unitary Zubrilina numbers.** -/
theorem Nstar_ne_four_and_ne_six (t : ℝ) : Nstar t ≠ 4 ∧ Nstar t ≠ 6 :=
  ⟨Nstar_ne_four t, Nstar_ne_six t⟩

/-- The value `5`, which lies between the two missing values, is attained. -/
theorem Nstar_levelSet_five_nonempty : {t : ℝ | Nstar t = 5}.Nonempty :=
  ⟨-(12 / 5), Nstar_eq_five_of_mem_Icc (r := 12 / 5) (by norm_num) le_rfl⟩

end DivRanges
