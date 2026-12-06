/-
The number 4 is a unitary Zubrilina number: `N*(t) ≠ 4` for every real number `t`.

For `r > 1` write `T_5 = tail (unitarySigma (-r)) 5` for the supremum of `σ*_{-r}` over the
`5`-rough integers.  The prime `5` is called *mighty* for the exponent `r` if
`1 + 5^(-r) > (1 + 25^(-r)) * T_5`.  If `5` is not mighty there are at most three components,
and if `5` is mighty there are at least five.
-/
import UnitaryRanges.Main
import UnitaryRanges.ZubUpper
import UnitaryRanges.ZubLower
import UnitaryRanges.ZubMighty
import UnitaryRanges.ZubSmall

namespace DivRanges

/-- If `r > 1` and the prime `5` is not mighty, then `N*(-r) ≤ 3`. -/
theorem Nstar_le_three_of_not_mighty {r : ℝ} (hr : 1 < r)
    (h5 : 1 + (5 : ℝ) ^ (-r) ≤ (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5) :
    Nstar (-r) ≤ 3 := by
  have hr' : r ≤ 7 / 3 := by
    by_contra hcon
    have hm := five_mighty (le_of_lt (not_le.mp hcon))
    exact absurd h5 (not_le.mpr hm)
  exact usig_numComponents_le_three hr hr' h5

/-- If `r > 1` and the prime `5` is mighty, then `N*(-r) ≥ 5`. -/
theorem five_le_Nstar_of_mighty {r : ℝ} (hr : 1 < r)
    (h5 : (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 < 1 + (5 : ℝ) ^ (-r)) :
    5 ≤ Nstar (-r) := by
  have hr' : 11 / 5 ≤ r := by
    by_contra hcon
    have hn := five_not_mighty hr (le_of_lt (not_le.mp hcon))
    exact absurd h5 (not_lt.mpr hn)
  exact usig_five_le_numComponents hr' h5

/-- For `r > 1`, either `N*(-r) ≤ 3` or `N*(-r) ≥ 5`. -/
theorem Nstar_le_three_or_five_le {r : ℝ} (hr : 1 < r) : Nstar (-r) ≤ 3 ∨ 5 ≤ Nstar (-r) := by
  by_cases h5 : 1 + (5 : ℝ) ^ (-r) ≤ (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5
  · exact Or.inl (Nstar_le_three_of_not_mighty hr h5)
  · exact Or.inr (five_le_Nstar_of_mighty hr (not_le.mp h5))

/-- **`4` is a unitary Zubrilina number**: the closure of the range of the unitary divisor
function `σ*_t` never has exactly four connected components. -/
theorem Nstar_ne_four (t : ℝ) : Nstar t ≠ 4 := by
  intro h
  rcases le_or_gt 0 t with ht | ht
  · -- `t ≥ 0`: at least five components
    have h5 : 5 ≤ Nstar t := unitary_five_le_numComponents_of_nonneg ht
    rw [h] at h5
    exact absurd h5 (by decide)
  · rcases le_or_gt (-1) t with ht1 | ht1
    · -- `-1 ≤ t < 0`: the closure is connected
      have h1 : Nstar t = 1 := unitary_numComponents_eq_one ht1 ht
      rw [h] at h1
      exact absurd h1 (by decide)
    · -- `t < -1`
      have hr : 1 < -t := by linarith
      have h35 := Nstar_le_three_or_five_le hr
      rw [neg_neg, h] at h35
      rcases h35 with h3 | h5
      · exact absurd h3 (by decide)
      · exact absurd h5 (by decide)

/-- Defant's set `E*_4 = {t : N*(t) = 4}` is empty. -/
theorem Nstar_levelSet_four_eq_empty : {t : ℝ | Nstar t = 4} = ∅ :=
  Set.eq_empty_of_forall_notMem fun t ht => Nstar_ne_four t ht

end DivRanges
