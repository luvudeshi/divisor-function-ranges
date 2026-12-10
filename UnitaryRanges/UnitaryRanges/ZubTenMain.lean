/-
The number 10 is a unitary Zubrilina number: `N*(t) ≠ 10` for every real number `t`.

For `r > 1` write `T_p = tail (unitarySigma (-r)) p` for the supremum of `σ*_{-r}` over the
`p`-rough integers.  We say that the prime `5` is *strongly mighty* for the exponent `r` if
`(1 + 9^(-r)) (1 + 25^(-r)) T_5 < 1 + 5^(-r)`.  We show, for `r > 1`:

* if `5` is not strongly mighty, then `N*(-r) ≤ 9`;
* if `5` is strongly mighty, then `N*(-r) ≥ 11`.

Moreover `5` is not strongly mighty for `r ≤ 5/2` and strongly mighty for `r ≥ 21/8`, and
`9 ≤ N*(-r) ≤ 11` for `5/2 ≤ r ≤ 21/8`.  In particular `N*(-5/2) = 9` and `N*(-21/8) = 11`, so
that the value of `N*` jumps from `9` to `11` between these two exponents.
-/
import UnitaryRanges.ZubSixMain
import UnitaryRanges.ZubTenUpper
import UnitaryRanges.ZubTenLower

namespace DivRanges

/-- The prime `5` is *strongly mighty* for the exponent `r`:
`(1 + 9^(-r)) (1 + 25^(-r)) T_5 < 1 + 5^(-r)`, where `T_5` is the supremum of `σ*_{-r}` over the
`5`-rough integers. -/
def StronglyMighty (r : ℝ) : Prop :=
  (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 <
    1 + (5 : ℝ) ^ (-r)

/-- The same condition in terms of `T_7`, since `T_5 = (1 + 7^(-r)) T_7`. -/
theorem stronglyMighty_iff {r : ℝ} (hr : 1 < r) : StronglyMighty r ↔
    (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * (1 + (7 : ℝ) ^ (-r)) *
      tail (unitarySigma (-r)) 7 < 1 + (5 : ℝ) ^ (-r) := by
  unfold StronglyMighty
  rw [ten_tail_five_eq hr, ← mul_assoc]

/-! ### Where the prime 5 is strongly mighty -/

/-- For `1 < r ≤ 5/2` the prime `5` is not strongly mighty. -/
theorem not_stronglyMighty {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 5 / 2) : ¬ StronglyMighty r := by
  rw [stronglyMighty_iff hr1, not_lt]
  exact ten_not_strong hr1 hr

/-- For `r ≥ 21/8` the prime `5` is strongly mighty. -/
theorem stronglyMighty {r : ℝ} (hr : 21 / 8 ≤ r) : StronglyMighty r :=
  (stronglyMighty_iff (by linarith)).mpr (ten_strong hr)

/-- If `5` is strongly mighty for an exponent `r > 1`, then `r > 5/2`. -/
theorem StronglyMighty.lt {r : ℝ} (hr : 1 < r) (h : StronglyMighty r) : 5 / 2 < r := by
  by_contra hcon
  exact not_stronglyMighty hr (not_lt.mp hcon) h

/-- If `5` is strongly mighty for an exponent `r > 1`, then the prime `7` is mighty. -/
theorem StronglyMighty.mighty_seven {r : ℝ} (hr : 1 < r) (h : StronglyMighty r) : Mighty 7 r :=
  DivRanges.mighty_seven (by linarith [h.lt hr])

/-! ### The number of components in terms of strong mightiness -/

/-- If `r > 1` and the prime `5` is not strongly mighty, then `N*(-r) ≤ 9`. -/
theorem Nstar_le_nine {r : ℝ} (hr : 1 < r) (h : ¬ StronglyMighty r) : Nstar (-r) ≤ 9 := by
  have hr' : r ≤ 21 / 8 := by
    by_contra hcon
    exact h (stronglyMighty (le_of_lt (not_le.mp hcon)))
  exact usig_numComponents_le_nine hr hr' (not_lt.mp ((stronglyMighty_iff hr).not.mp h))

/-- If `r > 1` and the prime `5` is strongly mighty, then `N*(-r) ≥ 11`. -/
theorem eleven_le_Nstar {r : ℝ} (hr : 1 < r) (h : StronglyMighty r) : 11 ≤ Nstar (-r) :=
  usig_eleven_le_numComponents (h.lt hr).le h

/-- For `r > 1`: `N*(-r) ≤ 9` or `N*(-r) ≥ 11`. -/
theorem Nstar_le_nine_or_eleven_le {r : ℝ} (hr : 1 < r) :
    Nstar (-r) ≤ 9 ∨ 11 ≤ Nstar (-r) := by
  by_cases h : StronglyMighty r
  · exact Or.inr (eleven_le_Nstar hr h)
  · exact Or.inl (Nstar_le_nine hr h)

/-- `N*(-r) ≤ 9` for `1 < r ≤ 5/2`. -/
theorem Nstar_le_nine_of_le {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 5 / 2) : Nstar (-r) ≤ 9 :=
  Nstar_le_nine hr1 (not_stronglyMighty hr1 hr)

/-- `N*(-r) ≥ 11` for `r ≥ 21/8`. -/
theorem eleven_le_Nstar_of_ge {r : ℝ} (hr : 21 / 8 ≤ r) : 11 ≤ Nstar (-r) :=
  eleven_le_Nstar (by linarith) (stronglyMighty hr)

/-! ### The exponents `5/2 ≤ r ≤ 21/8` -/

/-- `N*(-r) ≥ 9` for `r ≥ 5/2`. -/
theorem nine_le_Nstar {r : ℝ} (hr : 5 / 2 ≤ r) : 9 ≤ Nstar (-r) :=
  usig_nine_le_numComponents hr

/-- `N*(-r) ≤ 11` for `5/2 ≤ r ≤ 21/8`. -/
theorem Nstar_le_eleven {r : ℝ} (hr1 : 5 / 2 ≤ r) (hr2 : r ≤ 21 / 8) : Nstar (-r) ≤ 11 :=
  usig_numComponents_le_eleven hr1 hr2

/-- If `r ≥ 5/2` and the prime `5` is not strongly mighty, then `N*(-r) = 9`. -/
theorem Nstar_eq_nine {r : ℝ} (hr : 5 / 2 ≤ r) (h : ¬ StronglyMighty r) : Nstar (-r) = 9 :=
  le_antisymm (Nstar_le_nine (by linarith) h) (nine_le_Nstar hr)

/-- If `1 < r ≤ 21/8` and the prime `5` is strongly mighty, then `N*(-r) = 11`. -/
theorem Nstar_eq_eleven {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) (h : StronglyMighty r) :
    Nstar (-r) = 11 :=
  le_antisymm (Nstar_le_eleven (h.lt hr1).le hr) (eleven_le_Nstar hr1 h)

/-- For `5/2 ≤ r ≤ 21/8` the number `N*(-r)` is `9` or `11`. -/
theorem Nstar_eq_nine_or_eleven {r : ℝ} (hr1 : 5 / 2 ≤ r) (hr2 : r ≤ 21 / 8) :
    Nstar (-r) = 9 ∨ Nstar (-r) = 11 := by
  by_cases h : StronglyMighty r
  · exact Or.inr (Nstar_eq_eleven (by linarith) hr2 h)
  · exact Or.inl (Nstar_eq_nine hr1 h)

/-- `N*(-5/2) = 9`. -/
theorem Nstar_five_halves : Nstar (-(5 / 2)) = 9 :=
  Nstar_eq_nine le_rfl (not_stronglyMighty (by norm_num) le_rfl)

/-- `N*(-21/8) = 11`. -/
theorem Nstar_twentyone_eighths : Nstar (-(21 / 8)) = 11 :=
  Nstar_eq_eleven (by norm_num) le_rfl (stronglyMighty le_rfl)

/-! ### The number 10 is a unitary Zubrilina number -/

/-- **`10` is a unitary Zubrilina number**: the closure of the range of the unitary divisor
function `σ*_t` never has exactly ten connected components. -/
theorem Nstar_ne_ten (t : ℝ) : Nstar t ≠ 10 := by
  intro h
  rcases le_or_gt 0 t with ht | ht
  · -- `t ≥ 0`: infinitely many components
    have h1 : Nstar t = ⊤ := Nstar_eq_top_of_nonneg ht
    rw [h] at h1
    exact absurd h1 (by decide)
  · rcases le_or_gt (-1) t with ht1 | ht1
    · -- `-1 ≤ t < 0`: the closure is connected
      have h1 : Nstar t = 1 := Nstar_eq_one ht1 ht
      rw [h] at h1
      exact absurd h1 (by decide)
    · -- `t < -1`
      have hr : 1 < -t := by linarith
      have h3 := Nstar_le_nine_or_eleven_le hr
      rw [neg_neg, h] at h3
      rcases h3 with h3 | h3
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)

/-- Defant's set `E*_10 = {t : N*(t) = 10}` is empty. -/
theorem Nstar_levelSet_ten_eq_empty : {t : ℝ | Nstar t = 10} = ∅ :=
  Set.eq_empty_of_forall_notMem fun t ht => Nstar_ne_ten t ht

/-- **`4`, `6` and `10` are unitary Zubrilina numbers.** -/
theorem Nstar_ne_four_six_ten (t : ℝ) : Nstar t ≠ 4 ∧ Nstar t ≠ 6 ∧ Nstar t ≠ 10 :=
  ⟨Nstar_ne_four t, Nstar_ne_six t, Nstar_ne_ten t⟩

/-- The values `9` and `11`, which enclose the missing value `10`, are attained. -/
theorem Nstar_levelSet_nine_eleven_nonempty :
    {t : ℝ | Nstar t = 9}.Nonempty ∧ {t : ℝ | Nstar t = 11}.Nonempty :=
  ⟨⟨-(5 / 2), Nstar_five_halves⟩, ⟨-(21 / 8), Nstar_twentyone_eighths⟩⟩

end DivRanges
