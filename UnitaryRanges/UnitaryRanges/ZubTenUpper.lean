/-
Upper bounds for the number of components of the closure of the range of `σ*_{-r}` for
`1 < r ≤ 21/8`.

The structure theorem applies with the small primes `2`, `3`, `5`, `7` (with the cutoffs
`A = 3, 2, 2, 2`), so that the closure is a union of `3 * 2 * 2 * 2 = 24` intervals.

* If `1 + 5^(-r) ≤ (1 + 9^(-r)) (1 + 25^(-r)) (1 + 7^(-r)) T_7`, then thirteen of the intervals
  form a chain and four others form a second chain; this leaves at most `1 + 1 + 7 = 9`
  components (`usig_numComponents_le_nine`).
* Without this hypothesis, but for `r ≥ 5/2`, each of the two chains splits into two chains (of
  six and seven, resp. of two and two intervals); this leaves at most eleven components
  (`usig_numComponents_le_eleven`).
-/
import UnitaryRanges.ZubTenMighty

namespace DivRanges

open Set

/-- `(7^(-r))^2 = 49^(-r)`. -/
theorem ten_seven_sq (r : ℝ) : ((7 : ℝ) ^ (-r)) ^ 2 = (49 : ℝ) ^ (-r) := by
  rw [Real.rpow_pow_comm (by norm_num)]; norm_num

/-! ### Lower bounds for the tail `T_7` when `r ≤ 21/8` -/

/-- For `1 < r ≤ 21/8` and `0 < m ≤ 8`: if `c ≤ m^(21/8)` and `K ≤ c * 0.0050429160`, then
`1 + K * m^(-r) ≤ T_7`.  (The number `0.0050429160` is a lower bound for the sum of `q^(-21/8)`
over the primes `7 < q ≤ 2000`.) -/
theorem tenUpper_tail {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) {m c K : ℝ} (hm : 0 < m)
    (hm8 : m ≤ 8) (hc : 0 ≤ c) (hcm : c ^ 8 ≤ m ^ 21) (hK : K * 10 ^ 10 ≤ c * 50429160) :
    1 + K * m ^ (-r) ≤ tail (unitarySigma (-r)) 7 := by
  have hr' : r ≤ ((21 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) := by
    push_cast
    exact hr
  refine ten_tail_ge (a := 21) (b := 8) (by norm_num) (by norm_num) tenTblB_tblOK tenTblB_sum
    hr1 hr' hm ?_ hc hcm ?_
  · push_cast
    linarith
  · push_cast
    linarith

/-- `1 + 8^(-r) ≤ T_7` for `1 < r ≤ 21/8`. -/
theorem tenUpper_tail_eight {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + (8 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 7 := by
  have h := tenUpper_tail hr1 hr (m := 8) (c := 234753 / 1000) (K := 5919 / 5000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : 0 < (8 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-! ### The merge conditions for the primes `2`, `3`, `5` and `7` -/

/-- The merge condition for the prime `2` (with `A = 3`): `1 + 8^(-r) ≤ (1 + 16^(-r)) * T_7`. -/
theorem tenUpper_merge_two {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + ((2 : ℝ) ^ (-r)) ^ 3 ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ (3 + 1)) * tail (unitarySigma (-r)) 7 := by
  rw [sixUpper_two_cube]
  exact sixUpper_le_prod_one (by positivity) (by positivity) le_rfl (tenUpper_tail_eight hr1 hr)

/-- The merge condition for the prime `3` (with `A = 2`): `1 + 9^(-r) ≤ (1 + 27^(-r)) * T_7`. -/
theorem tenUpper_merge_three {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + ((3 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((3 : ℝ) ^ (-r)) ^ (2 + 1)) * tail (unitarySigma (-r)) 7 := by
  rw [sixUpper_three_sq]
  exact sixUpper_le_prod_one (by positivity) (by positivity)
    (sixUpper_rpow_anti (by linarith) (by norm_num) (by norm_num)) (tenUpper_tail_eight hr1 hr)

/-- The merge condition for the prime `5` (with `A = 2`): `1 + 25^(-r) ≤ (1 + 125^(-r)) * T_7`. -/
theorem tenUpper_merge_five {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + ((5 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((5 : ℝ) ^ (-r)) ^ (2 + 1)) * tail (unitarySigma (-r)) 7 := by
  rw [sixUpper_five_sq]
  exact sixUpper_le_prod_one (by positivity) (by positivity)
    (sixUpper_rpow_anti (by linarith) (by norm_num) (by norm_num)) (tenUpper_tail_eight hr1 hr)

/-- The merge condition for the prime `7` (with `A = 2`): `1 + 49^(-r) ≤ (1 + 343^(-r)) * T_7`. -/
theorem tenUpper_merge_seven {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + ((7 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((7 : ℝ) ^ (-r)) ^ (2 + 1)) * tail (unitarySigma (-r)) 7 := by
  rw [ten_seven_sq]
  exact sixUpper_le_prod_one (by positivity) (by positivity)
    (sixUpper_rpow_anti (by linarith) (by norm_num) (by norm_num)) (tenUpper_tail_eight hr1 hr)

/-! ### The condition on the large primes -/

/-- For `1 < r ≤ 21/8`, every prime `q > 7` satisfies `LargeOK`. -/
theorem tenUpper_largeOK {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) {q : ℕ} (hq : q.Prime)
    (h7 : 7 < q) : LargeOK (unitarySigma (-r)) q := by
  rcases lt_or_ge q 23 with hlt | hge
  · -- `11 ≤ q < 23`: the certified table at the exponent `21/8`
    have hr' : r ≤ ((21 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) := by
      push_cast
      exact hr
    obtain ⟨F, hF, hsum⟩ := density_of_table (by norm_num : 0 < 8) (by norm_num : 0 < 10 ^ 10)
      tenTblB_tblOK tenTblB_sufOK hr' hq h7 (by omega) hlt
    exact usig_largeOK_of_sum hr1 hq F hF hsum
  · -- `q ≥ 23`
    exact usig_largeOK_of_ge hr1 (by linarith) hq hge

/-! ### The five basic inequalities

Write `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)`, `x = 7^(-r)` and `T = T_7`.  The following five
inequalities hold for `1 < r ≤ 21/8`.  Each of them compares a number `1 + m^(-r)` with a product
of larger local factors and `T`; they are proved by means of lower bounds `ℓ * m^(-r) ≤ n^(-r)`
(for `m < n`, with `ℓ ≤ (m/n)^(21/8)`) and `1 + K * m^(-r) ≤ T`. -/

/-- (B1) `1 + x ≤ (1 + v^2) (1 + x^2) T`. -/
theorem tenUpper_b1 {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + (7 : ℝ) ^ (-r) ≤
      (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7 := by
  have hr' : r ≤ ((21 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) := by
    push_cast
    exact hr
  have hx0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h9 : 517 / 1000 * (7 : ℝ) ^ (-r) ≤ (9 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hT : 1 + 4169 / 5000 * (7 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 7 :=
    tenUpper_tail hr1 hr (c := 165341 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine sixUpper_le_prod_two (s := 4169 / 5000 * (7 : ℝ) ^ (-r)) (by positivity)
    (by positivity) (by positivity) ?_ hT
  rw [sixUpper_three_sq]
  linarith [sq_nonneg ((7 : ℝ) ^ (-r))]

/-- (B2) `1 + x ≤ (1 + u^3) (1 + x^2) T`. -/
theorem tenUpper_b2 {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + (7 : ℝ) ^ (-r) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7 := by
  have hr' : r ≤ ((21 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) := by
    push_cast
    exact hr
  have hx0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h8 : 7043 / 10000 * (7 : ℝ) ^ (-r) ≤ (8 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hT : 1 + 4169 / 5000 * (7 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 7 :=
    tenUpper_tail hr1 hr (c := 165341 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine sixUpper_le_prod_two (s := 4169 / 5000 * (7 : ℝ) ^ (-r)) (by positivity)
    (by positivity) (by positivity) ?_ hT
  rw [sixUpper_two_cube]
  linarith [sq_nonneg ((7 : ℝ) ^ (-r))]

/-- (B3) `1 + w ≤ (1 + u^3) (1 + w^2) (1 + x) T`. -/
theorem tenUpper_b3 {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + (5 : ℝ) ^ (-r) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * (1 + (7 : ℝ) ^ (-r)) *
        tail (unitarySigma (-r)) 7 := by
  have hr' : r ≤ ((21 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) := by
    push_cast
    exact hr
  have hw0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hx0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h8 : 2911 / 10000 * (5 : ℝ) ^ (-r) ≤ (8 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h7 : 2067 / 5000 * (5 : ℝ) ^ (-r) ≤ (7 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hT : 1 + 3447 / 10000 * (5 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 7 :=
    tenUpper_tail hr1 hr (c := 68359 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine sixUpper_le_prod_three (s := 3447 / 10000 * (5 : ℝ) ^ (-r)) (by positivity)
    (by positivity) hx0.le (by positivity) ?_ hT
  rw [sixUpper_two_cube]
  linarith [sq_nonneg ((5 : ℝ) ^ (-r))]

/-- (B4) `1 + u^2 ≤ (1 + u^3) (1 + w) (1 + x) T`. -/
theorem tenUpper_b4 {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + ((2 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + (5 : ℝ) ^ (-r)) * (1 + (7 : ℝ) ^ (-r)) *
        tail (unitarySigma (-r)) 7 := by
  have hr' : r ≤ ((21 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) := by
    push_cast
    exact hr
  have hy0 : 0 < (4 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hw0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hx0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h8 : 1621 / 10000 * (4 : ℝ) ^ (-r) ≤ (8 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h5 : 2783 / 5000 * (4 : ℝ) ^ (-r) ≤ (5 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h7 : 2301 / 10000 * (4 : ℝ) ^ (-r) ≤ (7 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hT : 1 + 1919 / 10000 * (4 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 7 :=
    tenUpper_tail hr1 hr (c := 19027 / 500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  rw [sixUpper_two_sq, sixUpper_two_cube]
  refine sixUpper_le_prod_three (s := 1919 / 10000 * (4 : ℝ) ^ (-r)) (by positivity) hw0.le
    hx0.le (by positivity) ?_ hT
  linarith

/-- (B5) `1 + v ≤ (1 + u^2) (1 + v^2) (1 + w) (1 + x) T`.  Here the first order terms do not
suffice: with `4^(-r) ≥ 0.4699 v`, `v^2 ≥ 0.0559 v`, `5^(-r) ≥ 0.2616 v`, `7^(-r) ≥ 0.1081 v` and
`T ≥ 1 + 0.0901 v` the five coefficients add up to `0.9856` only, and the products of two of them
are needed (they add up to `0.3296…`, and `0.9856 + 0.3296 * 0.0559 > 1`). -/
theorem tenUpper_b5 {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    1 + (3 : ℝ) ^ (-r) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + (5 : ℝ) ^ (-r)) *
        (1 + (7 : ℝ) ^ (-r)) * tail (unitarySigma (-r)) 7 := by
  have hr' : r ≤ ((21 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) := by
    push_cast
    exact hr
  have hv0 : 0 < (3 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hy0 : 0 < (4 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hw0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hx0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : 4699 / 10000 * (3 : ℝ) ^ (-r) ≤ (4 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h5 : 327 / 1250 * (3 : ℝ) ^ (-r) ≤ (5 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h7 : 1081 / 10000 * (3 : ℝ) ^ (-r) ≤ (7 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hv1 : 559 / 10000 ≤ (3 : ℝ) ^ (-r) :=
    ten_le_rpow_neg (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num)
      (by norm_num)
  have hT : 1 + 901 / 10000 * (3 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 7 :=
    tenUpper_tail hr1 hr (c := 17883 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  rw [sixUpper_two_sq]
  generalize tail (unitarySigma (-r)) 7 = T at hT ⊢
  generalize (3 : ℝ) ^ (-r) = v at hv0 h4 h5 h7 hv1 hT ⊢
  generalize (4 : ℝ) ^ (-r) = y at hy0 h4 ⊢
  generalize (5 : ℝ) ^ (-r) = w at hw0 h5 ⊢
  generalize (7 : ℝ) ^ (-r) = x at hx0 h7 ⊢
  have hT0 : 0 < T := by linarith
  have f1 : 1 + 4699 / 10000 * v ≤ 1 + y := by linarith
  have f2 : 1 + 559 / 10000 * v ≤ 1 + v ^ 2 := by nlinarith
  have f3 : 1 + 327 / 1250 * v ≤ 1 + w := by linarith
  have f4 : 1 + 1081 / 10000 * v ≤ 1 + x := by linarith
  have hprod : (1 + 4699 / 10000 * v) * (1 + 559 / 10000 * v) * (1 + 327 / 1250 * v) *
      (1 + 1081 / 10000 * v) * (1 + 901 / 10000 * v) ≤
        (1 + y) * (1 + v ^ 2) * (1 + w) * (1 + x) * T :=
    mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul f1 f2 (by positivity) (by positivity)) f3
      (by positivity) (by positivity)) f4 (by positivity) (by positivity)) hT (by positivity)
      (by positivity)
  have hpoly : 1 + v ≤ (1 + 4699 / 10000 * v) * (1 + 559 / 10000 * v) * (1 + 327 / 1250 * v) *
      (1 + 1081 / 10000 * v) * (1 + 901 / 10000 * v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv1) hv0.le, pow_nonneg hv0.le 3, pow_nonneg hv0.le 4,
      pow_nonneg hv0.le 5]
  exact hpoly.trans hprod

/-! ### The flat intervals for the primes `2`, `3`, `5` and `7` -/

/-- The twenty-four flat items for the primes `2`, `3`, `5` and `7` (with `A = 3` for the prime
`2` and `A = 2` for the primes `3`, `5` and `7`). -/
theorem tenUpper_flatR (c₂ c₃ c₅ c₇ : ℝ) :
    flatR [uOptsR c₂ 3, uOptsR c₃ 2, uOptsR c₅ 2, uOptsR c₇ 2] =
      [(1, (1 + c₂ ^ 3) * (1 + c₃ ^ 2) * (1 + c₅ ^ 2) * (1 + c₇ ^ 2)),
       (1 + c₂, (1 + c₂) * (1 + c₃ ^ 2) * (1 + c₅ ^ 2) * (1 + c₇ ^ 2)),
       (1 + c₂ ^ 2, (1 + c₂ ^ 2) * (1 + c₃ ^ 2) * (1 + c₅ ^ 2) * (1 + c₇ ^ 2)),
       (1 + c₃, (1 + c₂ ^ 3) * (1 + c₃) * (1 + c₅ ^ 2) * (1 + c₇ ^ 2)),
       ((1 + c₂) * (1 + c₃), (1 + c₂) * (1 + c₃) * (1 + c₅ ^ 2) * (1 + c₇ ^ 2)),
       ((1 + c₂ ^ 2) * (1 + c₃), (1 + c₂ ^ 2) * (1 + c₃) * (1 + c₅ ^ 2) * (1 + c₇ ^ 2)),
       (1 + c₅, (1 + c₂ ^ 3) * (1 + c₃ ^ 2) * (1 + c₅) * (1 + c₇ ^ 2)),
       ((1 + c₂) * (1 + c₅), (1 + c₂) * (1 + c₃ ^ 2) * (1 + c₅) * (1 + c₇ ^ 2)),
       ((1 + c₂ ^ 2) * (1 + c₅), (1 + c₂ ^ 2) * (1 + c₃ ^ 2) * (1 + c₅) * (1 + c₇ ^ 2)),
       ((1 + c₃) * (1 + c₅), (1 + c₂ ^ 3) * (1 + c₃) * (1 + c₅) * (1 + c₇ ^ 2)),
       ((1 + c₂) * (1 + c₃) * (1 + c₅), (1 + c₂) * (1 + c₃) * (1 + c₅) * (1 + c₇ ^ 2)),
       ((1 + c₂ ^ 2) * (1 + c₃) * (1 + c₅), (1 + c₂ ^ 2) * (1 + c₃) * (1 + c₅) * (1 + c₇ ^ 2)),
       (1 + c₇, (1 + c₂ ^ 3) * (1 + c₃ ^ 2) * (1 + c₅ ^ 2) * (1 + c₇)),
       ((1 + c₂) * (1 + c₇), (1 + c₂) * (1 + c₃ ^ 2) * (1 + c₅ ^ 2) * (1 + c₇)),
       ((1 + c₂ ^ 2) * (1 + c₇), (1 + c₂ ^ 2) * (1 + c₃ ^ 2) * (1 + c₅ ^ 2) * (1 + c₇)),
       ((1 + c₃) * (1 + c₇), (1 + c₂ ^ 3) * (1 + c₃) * (1 + c₅ ^ 2) * (1 + c₇)),
       ((1 + c₂) * (1 + c₃) * (1 + c₇), (1 + c₂) * (1 + c₃) * (1 + c₅ ^ 2) * (1 + c₇)),
       ((1 + c₂ ^ 2) * (1 + c₃) * (1 + c₇), (1 + c₂ ^ 2) * (1 + c₃) * (1 + c₅ ^ 2) * (1 + c₇)),
       ((1 + c₅) * (1 + c₇), (1 + c₂ ^ 3) * (1 + c₃ ^ 2) * (1 + c₅) * (1 + c₇)),
       ((1 + c₂) * (1 + c₅) * (1 + c₇), (1 + c₂) * (1 + c₃ ^ 2) * (1 + c₅) * (1 + c₇)),
       ((1 + c₂ ^ 2) * (1 + c₅) * (1 + c₇), (1 + c₂ ^ 2) * (1 + c₃ ^ 2) * (1 + c₅) * (1 + c₇)),
       ((1 + c₃) * (1 + c₅) * (1 + c₇), (1 + c₂ ^ 3) * (1 + c₃) * (1 + c₅) * (1 + c₇)),
       ((1 + c₂) * (1 + c₃) * (1 + c₅) * (1 + c₇), (1 + c₂) * (1 + c₃) * (1 + c₅) * (1 + c₇)),
       ((1 + c₂ ^ 2) * (1 + c₃) * (1 + c₅) * (1 + c₇),
         (1 + c₂ ^ 2) * (1 + c₃) * (1 + c₅) * (1 + c₇))] := by
  simp [flatR, uOptsR, List.range_succ, mul_assoc]

/-- A union over a list of twenty-four items, regrouped into nine groups: the items number
`1, 13, 7, 19, 3, 15, 9, 21, 4, 16, 10, 22, 6`, the items number `18`, `12` and `24`, the items
number `2, 14, 8, 20`, and the items number `5`, `17`, `11` and `23`. -/
theorem tenUpper_biUnion (g : ℝ × ℝ → Set ℝ)
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉ a₂₀ a₂₁ a₂₂ a₂₃
      a₂₄ : ℝ × ℝ) :
    (⋃ xy ∈ [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈,
        a₁₉, a₂₀, a₂₁, a₂₂, a₂₃, a₂₄], g xy) =
      (g a₁ ∪ g a₁₃ ∪ g a₇ ∪ g a₁₉ ∪ g a₃ ∪ g a₁₅ ∪ g a₉ ∪ g a₂₁ ∪ g a₄ ∪ g a₁₆ ∪ g a₁₀ ∪
        g a₂₂ ∪ g a₆) ∪ g a₁₈ ∪ g a₁₂ ∪ g a₂₄ ∪ (g a₂ ∪ g a₁₄ ∪ g a₈ ∪ g a₂₀) ∪ g a₅ ∪ g a₁₇ ∪
        g a₁₁ ∪ g a₂₃ := by
  ext v
  simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
    exists_prop, or_and_right, exists_or, exists_eq_left]
  tauto

/-- The same union, regrouped into eleven groups: the items number `1, 13, 7, 19, 3, 15`, the
items number `9, 21, 4, 16, 10, 22, 6`, the items number `18`, `12` and `24`, the items number
`2, 14`, the items number `8, 20`, and the items number `5`, `17`, `11` and `23`. -/
theorem tenUpper_biUnion_eleven (g : ℝ × ℝ → Set ℝ)
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉ a₂₀ a₂₁ a₂₂ a₂₃
      a₂₄ : ℝ × ℝ) :
    (⋃ xy ∈ [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈,
        a₁₉, a₂₀, a₂₁, a₂₂, a₂₃, a₂₄], g xy) =
      (g a₁ ∪ g a₁₃ ∪ g a₇ ∪ g a₁₉ ∪ g a₃ ∪ g a₁₅) ∪
        (g a₉ ∪ g a₂₁ ∪ g a₄ ∪ g a₁₆ ∪ g a₁₀ ∪ g a₂₂ ∪ g a₆) ∪ g a₁₈ ∪ g a₁₂ ∪ g a₂₄ ∪
        (g a₂ ∪ g a₁₄) ∪ (g a₈ ∪ g a₂₀) ∪ g a₅ ∪ g a₁₇ ∪ g a₁₁ ∪ g a₂₃ := by
  ext v
  simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
    exists_prop, or_and_right, exists_or, exists_eq_left]
  tauto

/-! ### Chains of intervals and the number of components -/

/-- A chain of four intervals. -/
theorem tenUpper_chain_four {a l₁ l₂ l₃ R₀ R₁ R₂ R₃ : ℝ}
    (h₁ : a ≤ l₁) (h₁' : l₁ ≤ R₀) (h₂ : a ≤ l₂) (h₂' : l₂ ≤ R₁) (h₃ : a ≤ l₃) (h₃' : l₃ ≤ R₂) :
    IsPreconnected (Icc a R₀ ∪ Icc l₁ R₁ ∪ Icc l₂ R₂ ∪ Icc l₃ R₃) := by
  have s₀ : IsPreconnected (Icc a R₀) ∧ Icc a R₀ ⊆ Icc a R₀ := ⟨isPreconnected_Icc, Subset.rfl⟩
  have s₁ := sixUpper_step (R := R₁) s₀.1 s₀.2 h₁ h₁'
  have s₂ := sixUpper_step (R := R₂) s₁.1 s₁.2 h₂ h₂'
  exact (sixUpper_step (R := R₃) s₂.1 s₂.2 h₃ h₃').1

/-- A chain of six intervals. -/
theorem tenUpper_chain_six {a l₁ l₂ l₃ l₄ l₅ R₀ R₁ R₂ R₃ R₄ R₅ : ℝ}
    (h₁ : a ≤ l₁) (h₁' : l₁ ≤ R₀) (h₂ : a ≤ l₂) (h₂' : l₂ ≤ R₁) (h₃ : a ≤ l₃) (h₃' : l₃ ≤ R₂)
    (h₄ : a ≤ l₄) (h₄' : l₄ ≤ R₃) (h₅ : a ≤ l₅) (h₅' : l₅ ≤ R₄) :
    IsPreconnected (Icc a R₀ ∪ Icc l₁ R₁ ∪ Icc l₂ R₂ ∪ Icc l₃ R₃ ∪ Icc l₄ R₄ ∪ Icc l₅ R₅) := by
  have s₀ : IsPreconnected (Icc a R₀) ∧ Icc a R₀ ⊆ Icc a R₀ := ⟨isPreconnected_Icc, Subset.rfl⟩
  have s₁ := sixUpper_step (R := R₁) s₀.1 s₀.2 h₁ h₁'
  have s₂ := sixUpper_step (R := R₂) s₁.1 s₁.2 h₂ h₂'
  have s₃ := sixUpper_step (R := R₃) s₂.1 s₂.2 h₃ h₃'
  have s₄ := sixUpper_step (R := R₄) s₃.1 s₃.2 h₄ h₄'
  exact (sixUpper_step (R := R₅) s₄.1 s₄.2 h₅ h₅').1

/-- A chain of thirteen intervals: if the left end of every interval after the first lies between
the left end of the first interval and the right end of the preceding interval, then the union
is preconnected. -/
theorem tenUpper_chain_thirteen
    {a l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ R₀ R₁ R₂ R₃ R₄ R₅ R₆ R₇ R₈ R₉ R₁₀ R₁₁ R₁₂ : ℝ}
    (h₁ : a ≤ l₁) (h₁' : l₁ ≤ R₀) (h₂ : a ≤ l₂) (h₂' : l₂ ≤ R₁) (h₃ : a ≤ l₃) (h₃' : l₃ ≤ R₂)
    (h₄ : a ≤ l₄) (h₄' : l₄ ≤ R₃) (h₅ : a ≤ l₅) (h₅' : l₅ ≤ R₄) (h₆ : a ≤ l₆) (h₆' : l₆ ≤ R₅)
    (h₇ : a ≤ l₇) (h₇' : l₇ ≤ R₆) (h₈ : a ≤ l₈) (h₈' : l₈ ≤ R₇) (h₉ : a ≤ l₉) (h₉' : l₉ ≤ R₈)
    (h₁₀ : a ≤ l₁₀) (h₁₀' : l₁₀ ≤ R₉) (h₁₁ : a ≤ l₁₁) (h₁₁' : l₁₁ ≤ R₁₀) (h₁₂ : a ≤ l₁₂)
    (h₁₂' : l₁₂ ≤ R₁₁) :
    IsPreconnected (Icc a R₀ ∪ Icc l₁ R₁ ∪ Icc l₂ R₂ ∪ Icc l₃ R₃ ∪ Icc l₄ R₄ ∪ Icc l₅ R₅ ∪
      Icc l₆ R₆ ∪ Icc l₇ R₇ ∪ Icc l₈ R₈ ∪ Icc l₉ R₉ ∪ Icc l₁₀ R₁₀ ∪ Icc l₁₁ R₁₁ ∪
      Icc l₁₂ R₁₂) := by
  have s₀ : IsPreconnected (Icc a R₀) ∧ Icc a R₀ ⊆ Icc a R₀ := ⟨isPreconnected_Icc, Subset.rfl⟩
  have s₁ := sixUpper_step (R := R₁) s₀.1 s₀.2 h₁ h₁'
  have s₂ := sixUpper_step (R := R₂) s₁.1 s₁.2 h₂ h₂'
  have s₃ := sixUpper_step (R := R₃) s₂.1 s₂.2 h₃ h₃'
  have s₄ := sixUpper_step (R := R₄) s₃.1 s₃.2 h₄ h₄'
  have s₅ := sixUpper_step (R := R₅) s₄.1 s₄.2 h₅ h₅'
  have s₆ := sixUpper_step (R := R₆) s₅.1 s₅.2 h₆ h₆'
  have s₇ := sixUpper_step (R := R₇) s₆.1 s₆.2 h₇ h₇'
  have s₈ := sixUpper_step (R := R₈) s₇.1 s₇.2 h₈ h₈'
  have s₉ := sixUpper_step (R := R₉) s₈.1 s₈.2 h₉ h₉'
  have s₁₀ := sixUpper_step (R := R₁₀) s₉.1 s₉.2 h₁₀ h₁₀'
  have s₁₁ := sixUpper_step (R := R₁₁) s₁₀.1 s₁₀.2 h₁₁ h₁₁'
  exact (sixUpper_step (R := R₁₂) s₁₁.1 s₁₁.2 h₁₂ h₁₂').1

/-- A union of nine preconnected sets has at most nine connected components. -/
theorem tenUpper_numComponents_le_nine {K V₁ V₂ V₃ V₄ V₅ V₆ V₇ V₈ V₉ : Set ℝ}
    (hK : K = V₁ ∪ V₂ ∪ V₃ ∪ V₄ ∪ V₅ ∪ V₆ ∪ V₇ ∪ V₈ ∪ V₉) (h₁ : IsPreconnected V₁)
    (h₂ : IsPreconnected V₂) (h₃ : IsPreconnected V₃) (h₄ : IsPreconnected V₄)
    (h₅ : IsPreconnected V₅) (h₆ : IsPreconnected V₆) (h₇ : IsPreconnected V₇)
    (h₈ : IsPreconnected V₈) (h₉ : IsPreconnected V₉) : numComponents K ≤ 9 := by
  subst hK
  have h := numComponents_le_of_cover (K := V₁ ∪ V₂ ∪ V₃ ∪ V₄ ∪ V₅ ∪ V₆ ∪ V₇ ∪ V₈ ∪ V₉) (n := 9)
    ![V₁, V₂, V₃, V₄, V₅, V₆, V₇, V₈, V₉] ?_ ?_ ?_
  · exact_mod_cast h
  · intro i
    fin_cases i
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
    · exact fun x hx => Or.inl (Or.inl (Or.inr hx))
    · exact fun x hx => Or.inl (Or.inr hx)
    · exact fun x hx => Or.inr hx
  · rintro x ((((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
    · exact ⟨2, hx⟩
    · exact ⟨3, hx⟩
    · exact ⟨4, hx⟩
    · exact ⟨5, hx⟩
    · exact ⟨6, hx⟩
    · exact ⟨7, hx⟩
    · exact ⟨8, hx⟩
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
    · exact h₈
    · exact h₉

/-- A union of eleven preconnected sets has at most eleven connected components. -/
theorem tenUpper_numComponents_le_eleven {K V₁ V₂ V₃ V₄ V₅ V₆ V₇ V₈ V₉ V₁₀ V₁₁ : Set ℝ}
    (hK : K = V₁ ∪ V₂ ∪ V₃ ∪ V₄ ∪ V₅ ∪ V₆ ∪ V₇ ∪ V₈ ∪ V₉ ∪ V₁₀ ∪ V₁₁) (h₁ : IsPreconnected V₁)
    (h₂ : IsPreconnected V₂) (h₃ : IsPreconnected V₃) (h₄ : IsPreconnected V₄)
    (h₅ : IsPreconnected V₅) (h₆ : IsPreconnected V₆) (h₇ : IsPreconnected V₇)
    (h₈ : IsPreconnected V₈) (h₉ : IsPreconnected V₉) (h₁₀ : IsPreconnected V₁₀)
    (h₁₁ : IsPreconnected V₁₁) : numComponents K ≤ 11 := by
  subst hK
  have h := numComponents_le_of_cover
    (K := V₁ ∪ V₂ ∪ V₃ ∪ V₄ ∪ V₅ ∪ V₆ ∪ V₇ ∪ V₈ ∪ V₉ ∪ V₁₀ ∪ V₁₁) (n := 11)
    ![V₁, V₂, V₃, V₄, V₅, V₆, V₇, V₈, V₉, V₁₀, V₁₁] ?_ ?_ ?_
  · exact_mod_cast h
  · intro i
    fin_cases i
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (Or.inl hx)))))))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (Or.inr hx)))))))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inr hx))))))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
    · exact fun x hx => Or.inl (Or.inl (Or.inr hx))
    · exact fun x hx => Or.inl (Or.inr hx)
    · exact fun x hx => Or.inr hx
  · rintro x ((((((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
    · exact ⟨2, hx⟩
    · exact ⟨3, hx⟩
    · exact ⟨4, hx⟩
    · exact ⟨5, hx⟩
    · exact ⟨6, hx⟩
    · exact ⟨7, hx⟩
    · exact ⟨8, hx⟩
    · exact ⟨9, hx⟩
    · exact ⟨10, hx⟩
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
    · exact h₈
    · exact h₉
    · exact h₁₀
    · exact h₁₁

/-! ### The combinatorial part

The inequalities (B1)–(B5) between the positive real numbers `u`, `v`, `w`, `x` and `T`. -/

/-- The hypotheses on `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)`, `x = 7^(-r)` and `T = T_7`. -/
structure TenUpperHyp (u v w x T : ℝ) : Prop where
  u0 : 0 < u
  v0 : 0 < v
  w0 : 0 < w
  x0 : 0 < x
  b1 : 1 + x ≤ (1 + v ^ 2) * (1 + x ^ 2) * T
  b2 : 1 + x ≤ (1 + u ^ 3) * (1 + x ^ 2) * T
  b3 : 1 + w ≤ (1 + u ^ 3) * (1 + w ^ 2) * (1 + x) * T
  b4 : 1 + u ^ 2 ≤ (1 + u ^ 3) * (1 + w) * (1 + x) * T
  b5 : 1 + v ≤ (1 + u ^ 2) * (1 + v ^ 2) * (1 + w) * (1 + x) * T

/-- If `0 ≤ a ≤ B`, `c ≥ 0` and `e ≥ 1`, then `c * a ≤ c * (e * B)`; the two sides are given up
to rearrangement. -/
theorem tenUpper_link {a B c e L R : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 1 ≤ e) (h : a ≤ B)
    (hL : L = c * a) (hR : R = c * (e * B)) : L ≤ R := by
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left (h.trans (le_mul_of_one_le_left (ha.trans h) he)) hc

/-- The union of the twenty-four flat intervals has at most nine components if
`1 + w ≤ (1 + v^2) (1 + w^2) (1 + x) T`, and at most eleven components if
`(1 + u^2) (1 + w) ≤ 1 + v` and `w ≤ v`.

In the notation `U₁ = 1 + u`, `U₂ = 1 + u^2`, `U₃ = 1 + u^3`, `V₁ = 1 + v`, `V₂ = 1 + v^2`,
`W₁ = 1 + w`, `W₂ = 1 + w^2`, `X₁ = 1 + x`, `X₂ = 1 + x^2`, the first chain consists of the
intervals with the left ends

`1, X₁, W₁, W₁ X₁, U₂, U₂ X₁, U₂ W₁, U₂ W₁ X₁, V₁, V₁ X₁, V₁ W₁, V₁ W₁ X₁, U₂ V₁`

(in this order), and the second chain of the intervals with the left ends
`U₁, U₁ X₁, U₁ W₁, U₁ W₁ X₁`.  The hypothesis `1 + w ≤ (1 + v^2) (1 + w^2) (1 + x) T` is used
for the seventh interval of the first chain and for the third interval of the second chain
only; without it each of the two chains is cut into two chains at this place. -/
theorem tenUpper_of_hyp {u v w x T : ℝ} (h : TenUpperHyp u v w x T) {K : Set ℝ}
    (hK : K = ⋃ xy ∈ flatR [uOptsR u 3, uOptsR v 2, uOptsR w 2, uOptsR x 2],
      Icc xy.1 (xy.2 * T)) :
    (1 + w ≤ (1 + v ^ 2) * (1 + w ^ 2) * (1 + x) * T → numComponents K ≤ 9) ∧
    ((1 + u ^ 2) * (1 + w) ≤ 1 + v → w ≤ v → numComponents K ≤ 11) := by
  have hu0 := h.u0
  have hv0 := h.v0
  have hw0 := h.w0
  have hx0 := h.x0
  have hU2 : (1 : ℝ) ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
  have hU3 : (1 : ℝ) ≤ 1 + u ^ 3 := by linarith [pow_pos hu0 3]
  have hV1 : (1 : ℝ) ≤ 1 + v := by linarith
  have hV2 : (1 : ℝ) ≤ 1 + v ^ 2 := by linarith [sq_nonneg v]
  have hW1 : (1 : ℝ) ≤ 1 + w := by linarith
  have hW2 : (1 : ℝ) ≤ 1 + w ^ 2 := by linarith [sq_nonneg w]
  have hX1 : (1 : ℝ) ≤ 1 + x := by linarith
  have hX : (0 : ℝ) ≤ 1 + x := by linarith
  have hW : (0 : ℝ) ≤ 1 + w := by linarith
  have hV : (0 : ℝ) ≤ 1 + v := by linarith
  have hU : (0 : ℝ) ≤ 1 + u := by linarith
  have hUU : (0 : ℝ) ≤ 1 + u ^ 2 := by linarith
  -- the left ends are at least `1`
  have hWX : (1 : ℝ) ≤ (1 + w) * (1 + x) := one_le_mul_of_one_le_of_one_le hW1 hX1
  have hUX : (1 : ℝ) ≤ (1 + u ^ 2) * (1 + x) := one_le_mul_of_one_le_of_one_le hU2 hX1
  have hUW : (1 : ℝ) ≤ (1 + u ^ 2) * (1 + w) := one_le_mul_of_one_le_of_one_le hU2 hW1
  have hUWX : (1 : ℝ) ≤ (1 + u ^ 2) * (1 + w) * (1 + x) :=
    one_le_mul_of_one_le_of_one_le hUW hX1
  have hVX : (1 : ℝ) ≤ (1 + v) * (1 + x) := one_le_mul_of_one_le_of_one_le hV1 hX1
  have hVW : (1 : ℝ) ≤ (1 + v) * (1 + w) := one_le_mul_of_one_le_of_one_le hV1 hW1
  have hVWX : (1 : ℝ) ≤ (1 + v) * (1 + w) * (1 + x) := one_le_mul_of_one_le_of_one_le hVW hX1
  have hUV : (1 : ℝ) ≤ (1 + u ^ 2) * (1 + v) := one_le_mul_of_one_le_of_one_le hU2 hV1
  -- the links which do not depend on the additional hypotheses
  have l1 : 1 + x ≤ (1 + u ^ 3) * (1 + v ^ 2) * (1 + w ^ 2) * (1 + x ^ 2) * T :=
    tenUpper_link (c := 1) (e := (1 + u ^ 3) * (1 + w ^ 2)) hX zero_le_one
      (one_le_mul_of_one_le_of_one_le hU3 hW2) h.b1 (by ring) (by ring)
  have l2 : 1 + w ≤ (1 + u ^ 3) * (1 + v ^ 2) * (1 + w ^ 2) * (1 + x) * T :=
    tenUpper_link (c := 1) (e := 1 + v ^ 2) hW zero_le_one hV2 h.b3 (by ring) (by ring)
  have l3 : (1 + w) * (1 + x) ≤ (1 + u ^ 3) * (1 + v ^ 2) * (1 + w) * (1 + x ^ 2) * T :=
    tenUpper_link (c := 1 + w) (e := 1 + u ^ 3) hX hW hU3 h.b1 (by ring) (by ring)
  have l4 : 1 + u ^ 2 ≤ (1 + u ^ 3) * (1 + v ^ 2) * (1 + w) * (1 + x) * T :=
    tenUpper_link (c := 1) (e := 1 + v ^ 2) hUU zero_le_one hV2 h.b4 (by ring) (by ring)
  have l5 : (1 + u ^ 2) * (1 + x) ≤
      (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * (1 + x ^ 2) * T :=
    tenUpper_link (c := 1 + u ^ 2) (e := 1 + w ^ 2) hX hUU hW2 h.b1 (by ring) (by ring)
  have l7 : (1 + u ^ 2) * (1 + w) * (1 + x) ≤
      (1 + u ^ 2) * (1 + v ^ 2) * (1 + w) * (1 + x ^ 2) * T :=
    tenUpper_link (c := (1 + u ^ 2) * (1 + w)) (e := 1) hX (mul_nonneg hUU hW) le_rfl h.b1
      (by ring) (by ring)
  have l9 : (1 + v) * (1 + x) ≤ (1 + u ^ 3) * (1 + v) * (1 + w ^ 2) * (1 + x ^ 2) * T :=
    tenUpper_link (c := 1 + v) (e := 1 + w ^ 2) hX hV hW2 h.b2 (by ring) (by ring)
  have l10 : (1 + v) * (1 + w) ≤ (1 + u ^ 3) * (1 + v) * (1 + w ^ 2) * (1 + x) * T :=
    tenUpper_link (c := 1 + v) (e := 1) hW hV le_rfl h.b3 (by ring) (by ring)
  have l11 : (1 + v) * (1 + w) * (1 + x) ≤
      (1 + u ^ 3) * (1 + v) * (1 + w) * (1 + x ^ 2) * T :=
    tenUpper_link (c := (1 + v) * (1 + w)) (e := 1) hX (mul_nonneg hV hW) le_rfl h.b2
      (by ring) (by ring)
  have l12 : (1 + u ^ 2) * (1 + v) ≤ (1 + u ^ 3) * (1 + v) * (1 + w) * (1 + x) * T :=
    tenUpper_link (c := 1 + v) (e := 1) hUU hV le_rfl h.b4 (by ring) (by ring)
  have l13 : (1 + u) * (1 + x) ≤ (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * (1 + x ^ 2) * T :=
    tenUpper_link (c := 1 + u) (e := 1 + w ^ 2) hX hU hW2 h.b1 (by ring) (by ring)
  have l15 : (1 + u) * (1 + w) * (1 + x) ≤
      (1 + u) * (1 + v ^ 2) * (1 + w) * (1 + x ^ 2) * T :=
    tenUpper_link (c := (1 + u) * (1 + w)) (e := 1) hX (mul_nonneg hU hW) le_rfl h.b1
      (by ring) (by ring)
  -- the left ends of the second chain are at least `1 + u`
  have m13 : 1 + u ≤ (1 + u) * (1 + x) := le_mul_of_one_le_right hU hX1
  have m14 : 1 + u ≤ (1 + u) * (1 + w) := le_mul_of_one_le_right hU hW1
  have m15 : 1 + u ≤ (1 + u) * (1 + w) * (1 + x) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right hU hWX
  constructor
  · -- nine components
    intro b6
    have l6 : (1 + u ^ 2) * (1 + w) ≤
        (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * (1 + x) * T :=
      tenUpper_link (c := 1 + u ^ 2) (e := 1) hW hUU le_rfl b6 (by ring) (by ring)
    have l14 : (1 + u) * (1 + w) ≤ (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * (1 + x) * T :=
      tenUpper_link (c := 1 + u) (e := 1) hW hU le_rfl b6 (by ring) (by ring)
    rw [tenUpper_flatR, tenUpper_biUnion] at hK
    dsimp only at hK
    exact tenUpper_numComponents_le_nine hK
      (tenUpper_chain_thirteen hX1 l1 hW1 l2 hWX l3 hU2 l4 hUX l5 hUW l6 hUWX l7 hV1 h.b5
        hVX l9 hVW l10 hVWX l11 hUV l12)
      isPreconnected_Icc isPreconnected_Icc isPreconnected_Icc
      (tenUpper_chain_four m13 l13 m14 l14 m15 l15)
      isPreconnected_Icc isPreconnected_Icc isPreconnected_Icc isPreconnected_Icc
  · -- eleven components
    intro hS5 hwv
    -- the left ends of the chain which begins with `U₂ W₁` are at least `U₂ W₁`
    have n7 : (1 + u ^ 2) * (1 + w) ≤ (1 + u ^ 2) * (1 + w) * (1 + x) :=
      le_mul_of_one_le_right (mul_nonneg hUU hW) hX1
    have n9 : (1 + u ^ 2) * (1 + w) ≤ (1 + v) * (1 + x) :=
      hS5.trans (le_mul_of_one_le_right hV hX1)
    have n10 : (1 + u ^ 2) * (1 + w) ≤ (1 + v) * (1 + w) :=
      hS5.trans (le_mul_of_one_le_right hV hW1)
    have n11 : (1 + u ^ 2) * (1 + w) ≤ (1 + v) * (1 + w) * (1 + x) :=
      n10.trans (le_mul_of_one_le_right (mul_nonneg hV hW) hX1)
    have n12 : (1 + u ^ 2) * (1 + w) ≤ (1 + u ^ 2) * (1 + v) :=
      mul_le_mul_of_nonneg_left (by linarith) hUU
    have n15 : (1 + u) * (1 + w) ≤ (1 + u) * (1 + w) * (1 + x) :=
      le_mul_of_one_le_right (mul_nonneg hU hW) hX1
    rw [tenUpper_flatR, tenUpper_biUnion_eleven] at hK
    dsimp only at hK
    exact tenUpper_numComponents_le_eleven hK
      (tenUpper_chain_six hX1 l1 hW1 l2 hWX l3 hU2 l4 hUX l5)
      (sixUpper_chain_seven n7 l7 hS5 h.b5 n9 l9 n10 l10 n11 l11 n12 l12)
      isPreconnected_Icc isPreconnected_Icc isPreconnected_Icc
      (sixUpper_step isPreconnected_Icc Subset.rfl m13 l13).1
      (sixUpper_step isPreconnected_Icc Subset.rfl n15 l15).1
      isPreconnected_Icc isPreconnected_Icc isPreconnected_Icc isPreconnected_Icc

/-! ### The closure of the range for `1 < r ≤ 21/8` -/

/-- For `1 < r ≤ 21/8` the closure of the range of `σ*_{-r}` is the union of the twenty-four flat
intervals for the primes `2`, `3`, `5` and `7`. -/
theorem tenUpper_closure_eq {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    closure (posRange (unitarySigma (-r))) =
      ⋃ xy ∈ flatR [uOptsR ((2 : ℝ) ^ (-r)) 3, uOptsR ((3 : ℝ) ^ (-r)) 2,
        uOptsR ((5 : ℝ) ^ (-r)) 2, uOptsR ((7 : ℝ) ^ (-r)) 2],
        Icc xy.1 (xy.2 * tail (unitarySigma (-r)) 7) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hf := unitarySigma_isMul (-r)
  have hbd := usig_bdd hr1
  have hsmall := usig_tail_small hr1
  have h7p : Nat.Prime 7 := by norm_num
  have hT1 : 1 ≤ tail (unitarySigma (-r)) 7 := one_le_tail hf hbd 7
  have hc2 : 0 < (2 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : 0 < (3 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc5 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc7 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2' : (2 : ℝ) ^ (-r) < 1 := by exact_mod_cast uc_lt_one hr0 Nat.prime_two
  have hc3' : (3 : ℝ) ^ (-r) < 1 := by exact_mod_cast uc_lt_one hr0 Nat.prime_three
  have hc5' : (5 : ℝ) ^ (-r) < 1 := by exact_mod_cast uc_lt_one hr0 Nat.prime_five
  have hc7' : (7 : ℝ) ^ (-r) < 1 := by exact_mod_cast uc_lt_one hr0 h7p
  -- the options of the primes `2`, `3`, `5` and `7`: the block `{e = 0 or e ≥ A}` and the
  -- singletons `e = 1, …, A - 1` (with `A = 3` for the prime `2` and `A = 2` for the others)
  have hv2 : OptsValid (unitarySigma (-r)) 7 2 (uOptsR ((2 : ℝ) ^ (-r)) 3) :=
    uOpts_valid hc2 hc2' (usig_pow_zero r 2)
      (fun e he => by exact_mod_cast usig_prime_pow r Nat.prime_two he) hT1 (by norm_num)
      (tenUpper_merge_two hr1 hr)
  have hv3 : OptsValid (unitarySigma (-r)) 7 3 (uOptsR ((3 : ℝ) ^ (-r)) 2) :=
    uOpts_valid hc3 hc3' (usig_pow_zero r 3)
      (fun e he => by exact_mod_cast usig_prime_pow r Nat.prime_three he) hT1 (by norm_num)
      (tenUpper_merge_three hr1 hr)
  have hv5 : OptsValid (unitarySigma (-r)) 7 5 (uOptsR ((5 : ℝ) ^ (-r)) 2) :=
    uOpts_valid hc5 hc5' (usig_pow_zero r 5)
      (fun e he => by exact_mod_cast usig_prime_pow r Nat.prime_five he) hT1 (by norm_num)
      (tenUpper_merge_five hr1 hr)
  have hv7 : OptsValid (unitarySigma (-r)) 7 7 (uOptsR ((7 : ℝ) ^ (-r)) 2) :=
    uOpts_valid hc7 hc7' (usig_pow_zero r 7)
      (fun e he => by exact_mod_cast usig_prime_pow r h7p he) hT1 (by norm_num)
      (tenUpper_merge_seven hr1 hr)
  have hopts : List.Forall₂ (OptsValid (unitarySigma (-r)) 7) [2, 3, 5, 7]
      [uOptsR ((2 : ℝ) ^ (-r)) 3, uOptsR ((3 : ℝ) ^ (-r)) 2, uOptsR ((5 : ℝ) ^ (-r)) 2,
        uOptsR ((7 : ℝ) ^ (-r)) 2] :=
    List.Forall₂.cons hv2 (List.Forall₂.cons hv3 (List.Forall₂.cons hv5
      (List.Forall₂.cons hv7 List.Forall₂.nil)))
  have hnd : ([2, 3, 5, 7] : List ℕ).Nodup := by decide
  have hps : ∀ p ∈ ([2, 3, 5, 7] : List ℕ), p.Prime ∧ p ≤ 7 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hall : ∀ p : ℕ, p.Prime → p ≤ 7 → p ∈ ([2, 3, 5, 7] : List ℕ) := by
    intro p hp hle
    interval_cases p <;> first | (simp; done) | (exfalso; revert hp; norm_num)
  have hlarge : ∀ q : ℕ, q.Prime → 7 < q → LargeOK (unitarySigma (-r)) q :=
    fun q hq h7 => tenUpper_largeOK hr1 hr hq h7
  exact closure_posRange_eq hf hbd hnd hps hall hopts hlarge hsmall

/-- The inequalities (B1)–(B5) hold for `1 < r ≤ 21/8`. -/
theorem tenUpper_hyp {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8) :
    TenUpperHyp ((2 : ℝ) ^ (-r)) ((3 : ℝ) ^ (-r)) ((5 : ℝ) ^ (-r)) ((7 : ℝ) ^ (-r))
      (tail (unitarySigma (-r)) 7) :=
  { u0 := Real.rpow_pos_of_pos (by norm_num) _
    v0 := Real.rpow_pos_of_pos (by norm_num) _
    w0 := Real.rpow_pos_of_pos (by norm_num) _
    x0 := Real.rpow_pos_of_pos (by norm_num) _
    b1 := tenUpper_b1 hr1 hr
    b2 := tenUpper_b2 hr1 hr
    b3 := tenUpper_b3 hr1 hr
    b4 := tenUpper_b4 hr1 hr
    b5 := tenUpper_b5 hr1 hr }

/-! ### At most nine, resp. eleven components -/

/-- For `1 < r ≤ 21/8`, if `1 + 5^(-r) ≤ (1 + 9^(-r)) (1 + 25^(-r)) (1 + 7^(-r)) T_7`, then the
closure of the range of `σ*_{-r}` has at most nine connected components. -/
theorem usig_numComponents_le_nine {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 21 / 8)
    (h5 : 1 + (5 : ℝ) ^ (-r) ≤
      (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * (1 + (7 : ℝ) ^ (-r)) *
        tail (unitarySigma (-r)) 7) :
    numComponents (closure (posRange (unitarySigma (-r)))) ≤ 9 :=
  (tenUpper_of_hyp (tenUpper_hyp hr1 hr) (tenUpper_closure_eq hr1 hr)).1 h5

/-- `(1 + 4^(-r)) (1 + 5^(-r)) ≤ 1 + 3^(-r)` for `r ≥ 5/2`. -/
theorem tenUpper_S5 {r : ℝ} (hr : 5 / 2 ≤ r) :
    (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (5 : ℝ) ^ (-r)) ≤ 1 + (3 : ℝ) ^ (-r) := by
  have hr' : ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ≤ r := by
    push_cast
    exact hr
  have hv0 : 0 < (3 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hw0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : (4 : ℝ) ^ (-r) ≤ 1 / 2 * (3 : ℝ) ^ (-r) :=
    ten_ratio_le (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h5 : (5 : ℝ) ^ (-r) ≤ 7 / 25 * (3 : ℝ) ^ (-r) :=
    ten_ratio_le (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hw1 : (5 : ℝ) ^ (-r) ≤ 1 / 50 :=
    ten_rpow_neg_le (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num)
      (by norm_num)
  rw [sixUpper_two_sq]
  have h1 : (4 : ℝ) ^ (-r) * (5 : ℝ) ^ (-r) ≤ 1 / 2 * (3 : ℝ) ^ (-r) * (1 / 50) :=
    mul_le_mul h4 hw1 hw0.le (by positivity)
  nlinarith

/-- For `5/2 ≤ r ≤ 21/8` the closure of the range of `σ*_{-r}` has at most eleven connected
components. -/
theorem usig_numComponents_le_eleven {r : ℝ} (hr1 : 5 / 2 ≤ r) (hr : r ≤ 21 / 8) :
    numComponents (closure (posRange (unitarySigma (-r)))) ≤ 11 := by
  have h1 : 1 < r := by linarith
  exact (tenUpper_of_hyp (tenUpper_hyp h1 hr) (tenUpper_closure_eq h1 hr)).2 (tenUpper_S5 hr1)
    (sixUpper_rpow_anti (by linarith) (by norm_num) (by norm_num))

end DivRanges
