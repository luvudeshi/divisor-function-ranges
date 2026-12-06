/-
An upper bound for the number of components of the closure of the range of `σ*_{-r}` when the
prime `7` is not mighty: for `1 < r ≤ 49/20`, if `1 + 7^(-r) ≤ (1 + 49^(-r)) * T_7`, then the
structure theorem applies with the small primes `2`, `3` and `5` only, the closure is a union of
twelve intervals, seven of them form a chain and two others overlap.  Hence there are at most
five components.
-/
import UnitaryRanges.ZubUpper

namespace DivRanges

open Set

/-! ### Numeric lemmas at the exponent `49/20` -/

/-- If `ℓ ≤ (a/b)^(49/20)` (certified by `ℓ^20 * b^49 ≤ a^49`), `0 < a ≤ b` and `r ≤ 49/20`,
then `ℓ * a^(-r) ≤ b^(-r)`, i.e. `ℓ ≤ (a/b)^r`. -/
theorem sixUpper_ratio {r : ℝ} (hr : r ≤ 49 / 20) {a b ℓ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hℓ : 0 ≤ ℓ) (h : ℓ ^ 20 * b ^ 49 ≤ a ^ 49) : ℓ * a ^ (-r) ≤ b ^ (-r) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hx0 : 0 < a / b := div_pos ha hb
  have hx1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  -- `ℓ ≤ (a/b)^(49/20)`, because `ℓ^20 ≤ (a/b)^49 = ((a/b)^(49/20))^20`
  have h1 : ℓ ≤ (a / b) ^ ((49 : ℝ) / 20) := by
    have h0 : (0 : ℝ) ≤ (a / b) ^ ((49 : ℝ) / 20) := Real.rpow_nonneg hx0.le _
    have h1 : ((a / b) ^ ((49 : ℝ) / 20)) ^ (20 : ℕ) = (a / b) ^ (49 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
      norm_num
    have h2 : ℓ ^ (20 : ℕ) ≤ ((a / b) ^ ((49 : ℝ) / 20)) ^ (20 : ℕ) := by
      rw [h1, div_pow, le_div_iff₀ (by positivity)]
      exact h
    exact (pow_le_pow_iff_left₀ hℓ h0 (by norm_num)).mp h2
  -- `(a/b)^(49/20) ≤ (a/b)^r`, because `0 < a/b ≤ 1`
  have h2 : (a / b) ^ ((49 : ℝ) / 20) ≤ (a / b) ^ r :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hr
  have h3 : b ^ (-r) = (a / b) ^ r * a ^ (-r) := by
    rw [Real.div_rpow ha.le hb.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
    have hap := Real.rpow_pos_of_pos ha r
    have hbp := Real.rpow_pos_of_pos hb r
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg ha.le _)

/-- (i1) `1 ≤ (5/8)^r + (5/9)^r + (5/7)^r + (5/11)^r + (5/13)^r` for `r ≤ 49/20`, in the form
`5^(-r) ≤ 8^(-r) + 9^(-r) + 7^(-r) + 11^(-r) + 13^(-r)`.  (At `r = 49/20` the five terms are
`0.3161…`, `0.2369…`, `0.4385…`, `0.1448…` and `0.0962…`.) -/
theorem sixUpper_num_one {r : ℝ} (hr : r ≤ 49 / 20) :
    (5 : ℝ) ^ (-r) ≤
      (8 : ℝ) ^ (-r) + (9 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r) := by
  have h8 := sixUpper_ratio hr (a := 5) (b := 8) (ℓ := 0.316) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := sixUpper_ratio hr (a := 5) (b := 9) (ℓ := 0.236) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := sixUpper_ratio hr (a := 5) (b := 7) (ℓ := 0.438) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := sixUpper_ratio hr (a := 5) (b := 11) (ℓ := 0.144) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := sixUpper_ratio hr (a := 5) (b := 13) (ℓ := 0.096) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpos : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- (i2) `1 ≤ (1/2)^r + (4/9)^r + (4/5)^r + (4/7)^r` for `r ≤ 49/20`, in the form
`4^(-r) ≤ 8^(-r) + 9^(-r) + 5^(-r) + 7^(-r)`.  (At `r = 49/20` the four terms are `0.1830…`,
`0.1371…`, `0.5788…` and `0.2538…`.) -/
theorem sixUpper_num_two {r : ℝ} (hr : r ≤ 49 / 20) :
    (4 : ℝ) ^ (-r) ≤ (8 : ℝ) ^ (-r) + (9 : ℝ) ^ (-r) + (5 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) := by
  have h8 := sixUpper_ratio hr (a := 4) (b := 8) (ℓ := 0.183) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := sixUpper_ratio hr (a := 4) (b := 9) (ℓ := 0.137) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := sixUpper_ratio hr (a := 4) (b := 5) (ℓ := 0.578) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := sixUpper_ratio hr (a := 4) (b := 7) (ℓ := 0.253) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpos : 0 < (4 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- (i3) `1 ≤ (5/9)^r + (5/7)^r + (5/11)^r + (5/13)^r + (5/17)^r + (5/19)^r + (5/23)^r +
(5/29)^r` for `r ≤ 49/20`, in the form `5^(-r) ≤ 9^(-r) + 7^(-r) + 11^(-r) + 13^(-r) + 17^(-r) +
19^(-r) + 23^(-r) + 29^(-r)`.  (At `r = 49/20` the eight terms are `0.2369…`, `0.4385…`,
`0.1448…`, `0.0962…`, `0.0498…`, `0.0379…`, `0.0237…` and `0.0134…`.) -/
theorem sixUpper_num_three {r : ℝ} (hr : r ≤ 49 / 20) :
    (5 : ℝ) ^ (-r) ≤
      (9 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r) + (17 : ℝ) ^ (-r) +
        (19 : ℝ) ^ (-r) + (23 : ℝ) ^ (-r) + (29 : ℝ) ^ (-r) := by
  have h9 := sixUpper_ratio hr (a := 5) (b := 9) (ℓ := 0.236) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := sixUpper_ratio hr (a := 5) (b := 7) (ℓ := 0.438) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := sixUpper_ratio hr (a := 5) (b := 11) (ℓ := 0.144) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := sixUpper_ratio hr (a := 5) (b := 13) (ℓ := 0.096) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h17 := sixUpper_ratio hr (a := 5) (b := 17) (ℓ := 0.049) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h19 := sixUpper_ratio hr (a := 5) (b := 19) (ℓ := 0.037) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h23 := sixUpper_ratio hr (a := 5) (b := 23) (ℓ := 0.023) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h29 := sixUpper_ratio hr (a := 5) (b := 29) (ℓ := 0.013) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpos : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- (i4) `1 ≤ (3/4)^r + (1/3)^r + (3/5)^r + (3/7)^r + (3/11)^r + (3/13)^r` for `r ≤ 49/20`, in
the form `3^(-r) ≤ 4^(-r) + 9^(-r) + 5^(-r) + 7^(-r) + 11^(-r) + 13^(-r)`.  (At `r = 49/20` the
six terms are `0.4941…`, `0.0677…`, `0.2860…`, `0.1254…`, `0.0414…` and `0.0275…`.) -/
theorem sixUpper_num_four {r : ℝ} (hr : r ≤ 49 / 20) :
    (3 : ℝ) ^ (-r) ≤
      (4 : ℝ) ^ (-r) + (9 : ℝ) ^ (-r) + (5 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) +
        (13 : ℝ) ^ (-r) := by
  have h4 := sixUpper_ratio hr (a := 3) (b := 4) (ℓ := 0.494) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := sixUpper_ratio hr (a := 3) (b := 9) (ℓ := 0.067) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := sixUpper_ratio hr (a := 3) (b := 5) (ℓ := 0.286) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := sixUpper_ratio hr (a := 3) (b := 7) (ℓ := 0.125) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := sixUpper_ratio hr (a := 3) (b := 11) (ℓ := 0.041) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := sixUpper_ratio hr (a := 3) (b := 13) (ℓ := 0.027) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpos : 0 < (3 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- (i5) `1 ≤ (5/8)^r + (5/7)^r + (5/11)^r + (5/13)^r + (5/17)^r` for `r ≤ 49/20`, in the form
`5^(-r) ≤ 8^(-r) + 7^(-r) + 11^(-r) + 13^(-r) + 17^(-r)`.  (At `r = 49/20` the five terms are
`0.3161…`, `0.4385…`, `0.1448…`, `0.0962…` and `0.0498…`.) -/
theorem sixUpper_num_five {r : ℝ} (hr : r ≤ 49 / 20) :
    (5 : ℝ) ^ (-r) ≤
      (8 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r) + (17 : ℝ) ^ (-r) := by
  have h8 := sixUpper_ratio hr (a := 5) (b := 8) (ℓ := 0.316) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := sixUpper_ratio hr (a := 5) (b := 7) (ℓ := 0.438) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := sixUpper_ratio hr (a := 5) (b := 11) (ℓ := 0.144) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := sixUpper_ratio hr (a := 5) (b := 13) (ℓ := 0.096) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h17 := sixUpper_ratio hr (a := 5) (b := 17) (ℓ := 0.049) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpos : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- (i6) `1 ≤ (1/2)^r + (4/5)^r + (4/7)^r + (4/11)^r` for `r ≤ 49/20`, in the form
`4^(-r) ≤ 8^(-r) + 5^(-r) + 7^(-r) + 11^(-r)`.  (At `r = 49/20` the four terms are `0.1830…`,
`0.5788…`, `0.2538…` and `0.0838…`.) -/
theorem sixUpper_num_six {r : ℝ} (hr : r ≤ 49 / 20) :
    (4 : ℝ) ^ (-r) ≤ (8 : ℝ) ^ (-r) + (5 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) := by
  have h8 := sixUpper_ratio hr (a := 4) (b := 8) (ℓ := 0.183) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := sixUpper_ratio hr (a := 4) (b := 5) (ℓ := 0.578) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := sixUpper_ratio hr (a := 4) (b := 7) (ℓ := 0.253) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := sixUpper_ratio hr (a := 4) (b := 11) (ℓ := 0.083) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpos : 0 < (4 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-! ### Monotonicity in the base, and powers of `2^(-r)`, `3^(-r)` and `5^(-r)` -/

/-- `b^(-r) ≤ a^(-r)` for `0 < a ≤ b` and `r ≥ 0`. -/
theorem sixUpper_rpow_anti {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-r) ≤ a ^ (-r) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by linarith)

/-- `(2^(-r))^2 = 4^(-r)`. -/
theorem sixUpper_two_sq (r : ℝ) : ((2 : ℝ) ^ (-r)) ^ 2 = (4 : ℝ) ^ (-r) := by
  rw [Real.rpow_pow_comm (by norm_num)]; norm_num

/-- `(2^(-r))^3 = 8^(-r)`. -/
theorem sixUpper_two_cube (r : ℝ) : ((2 : ℝ) ^ (-r)) ^ 3 = (8 : ℝ) ^ (-r) := by
  rw [Real.rpow_pow_comm (by norm_num)]; norm_num

/-- `(3^(-r))^2 = 9^(-r)`. -/
theorem sixUpper_three_sq (r : ℝ) : ((3 : ℝ) ^ (-r)) ^ 2 = (9 : ℝ) ^ (-r) := by
  rw [Real.rpow_pow_comm (by norm_num)]; norm_num

/-- `(5^(-r))^2 = 25^(-r)`. -/
theorem sixUpper_five_sq (r : ℝ) : ((5 : ℝ) ^ (-r)) ^ 2 = (25 : ℝ) ^ (-r) := by
  rw [Real.rpow_pow_comm (by norm_num)]; norm_num

/-! ### Lower bounds for products -/

/-- If `x ≤ s` and `1 + s ≤ T`, then `1 + x ≤ (1 + a) * T`. -/
theorem sixUpper_le_prod_one {x a s T : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hx : x ≤ s)
    (hT : 1 + s ≤ T) : 1 + x ≤ (1 + a) * T := by
  nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ T)]

/-- If `x ≤ a + b + s` and `1 + s ≤ T`, then `1 + x ≤ (1 + a) * (1 + b) * T`. -/
theorem sixUpper_le_prod_two {x a b s T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hx : x ≤ a + b + s) (hT : 1 + s ≤ T) : 1 + x ≤ (1 + a) * (1 + b) * T := by
  have h1 : 1 + a + b ≤ (1 + a) * (1 + b) := by nlinarith [mul_nonneg ha hb]
  have h2 : (1 + a + b) * (1 + s) ≤ (1 + a) * (1 + b) * T :=
    mul_le_mul h1 hT (by linarith) (by positivity)
  nlinarith [mul_nonneg (add_nonneg ha hb) hs]

/-- If `x ≤ a + b + c + s` and `1 + s ≤ T`, then `1 + x ≤ (1 + a) * (1 + b) * (1 + c) * T`. -/
theorem sixUpper_le_prod_three {x a b c s T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (hx : x ≤ a + b + c + s) (hT : 1 + s ≤ T) :
    1 + x ≤ (1 + a) * (1 + b) * (1 + c) * T := by
  have h1 : 1 + a + b + c ≤ (1 + a) * (1 + b) * (1 + c) := by
    nlinarith [mul_nonneg ha hb, mul_nonneg (add_nonneg (add_nonneg ha hb) (mul_nonneg ha hb)) hc]
  have h2 : (1 + a + b + c) * (1 + s) ≤ (1 + a) * (1 + b) * (1 + c) * T :=
    mul_le_mul h1 hT (by linarith) (by positivity)
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) hs]

/-! ### Lower bounds for the tail at `5` -/

/-- `1 + 7^(-r) + 11^(-r) + 13^(-r) + 17^(-r) + 19^(-r) + 23^(-r) + 29^(-r) ≤ T_5`. -/
theorem sixUpper_tail_five {r : ℝ} (hr : 1 < r) :
    1 + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r) + (17 : ℝ) ^ (-r) + (19 : ℝ) ^ (-r) +
      (23 : ℝ) ^ (-r) + (29 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 5 := by
  have h := usig_one_add_sum_le_tail hr (k := 5) ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ) (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  have e : ∑ q ∈ ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (q : ℝ) ^ (-r) =
      (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r) + (17 : ℝ) ^ (-r) + (19 : ℝ) ^ (-r) +
        (23 : ℝ) ^ (-r) + (29 : ℝ) ^ (-r) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    ring
  rw [e] at h
  linarith

/-- `1 + 7^(-r) + 11^(-r) + 13^(-r) + 17^(-r) ≤ T_5`. -/
theorem sixUpper_tail_five_seventeen {r : ℝ} (hr : 1 < r) :
    1 + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r) + (17 : ℝ) ^ (-r) ≤
      tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_tail_five hr
  have h19 : 0 < (19 : ℝ) ^ (-r) := by positivity
  have h23 : 0 < (23 : ℝ) ^ (-r) := by positivity
  have h29 : 0 < (29 : ℝ) ^ (-r) := by positivity
  linarith

/-- `1 + 7^(-r) + 11^(-r) + 13^(-r) ≤ T_5`. -/
theorem sixUpper_tail_five_thirteen {r : ℝ} (hr : 1 < r) :
    1 + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_tail_five_seventeen hr
  have h17 : 0 < (17 : ℝ) ^ (-r) := by positivity
  linarith

/-- `1 + 7^(-r) + 11^(-r) ≤ T_5`. -/
theorem sixUpper_tail_five_eleven {r : ℝ} (hr : 1 < r) :
    1 + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_tail_five_thirteen hr
  have h13 : 0 < (13 : ℝ) ^ (-r) := by positivity
  linarith

/-- `1 + 7^(-r) ≤ T_5`. -/
theorem sixUpper_tail_five_seven {r : ℝ} (hr : 1 < r) :
    1 + (7 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_tail_five_eleven hr
  have h11 : 0 < (11 : ℝ) ^ (-r) := by positivity
  linarith

/-! ### The merge conditions for the primes `2`, `3` and `5` -/

/-- The merge condition for the prime `2` (with `A = 3`): `1 + 8^(-r) ≤ (1 + 16^(-r)) * T_5`. -/
theorem sixUpper_merge_two {r : ℝ} (hr1 : 1 < r) :
    1 + ((2 : ℝ) ^ (-r)) ^ 3 ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ (3 + 1)) * tail (unitarySigma (-r)) 5 := by
  rw [sixUpper_two_cube]
  exact sixUpper_le_prod_one (by positivity) (by positivity)
    (sixUpper_rpow_anti (by linarith) (by norm_num) (by norm_num)) (sixUpper_tail_five_seven hr1)

/-- The merge condition for the prime `3` (with `A = 2`): `1 + 9^(-r) ≤ (1 + 27^(-r)) * T_5`. -/
theorem sixUpper_merge_three {r : ℝ} (hr1 : 1 < r) :
    1 + ((3 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((3 : ℝ) ^ (-r)) ^ (2 + 1)) * tail (unitarySigma (-r)) 5 := by
  rw [sixUpper_three_sq]
  exact sixUpper_le_prod_one (by positivity) (by positivity)
    (sixUpper_rpow_anti (by linarith) (by norm_num) (by norm_num)) (sixUpper_tail_five_seven hr1)

/-- The merge condition for the prime `5` (with `A = 2`): `1 + 25^(-r) ≤ (1 + 125^(-r)) * T_5`. -/
theorem sixUpper_merge_five {r : ℝ} (hr1 : 1 < r) :
    1 + ((5 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((5 : ℝ) ^ (-r)) ^ (2 + 1)) * tail (unitarySigma (-r)) 5 := by
  rw [sixUpper_five_sq]
  exact sixUpper_le_prod_one (by positivity) (by positivity)
    (sixUpper_rpow_anti (by linarith) (by norm_num) (by norm_num)) (sixUpper_tail_five_seven hr1)

/-! ### The overlaps of the flat intervals

Write `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)` and `T = T_5`.  The twelve flat intervals are

* `I₁ = [1, (1 + u^3) (1 + v^2) (1 + w^2) T]`,
* `I₂ = [1 + w, (1 + u^3) (1 + v^2) (1 + w) T]`,
* `I₃ = [1 + v, (1 + u^3) (1 + v) (1 + w^2) T]`,
* `I₄ = [(1 + v) (1 + w), (1 + u^3) (1 + v) (1 + w) T]`,
* `I₅ = [1 + u^2, (1 + u^2) (1 + v^2) (1 + w^2) T]`,
* `I₆ = [(1 + u^2) (1 + w), (1 + u^2) (1 + v^2) (1 + w) T]`,
* `I₇ = [(1 + u^2) (1 + v), (1 + u^2) (1 + v) (1 + w^2) T]`,
* `I₈ = [(1 + u^2) (1 + v) (1 + w), (1 + u^2) (1 + v) (1 + w) T]`,
* `I₉ = [1 + u, (1 + u) (1 + v^2) (1 + w^2) T]`,
* `I₁₀ = [(1 + u) (1 + w), (1 + u) (1 + v^2) (1 + w) T]`,
* `I₁₁ = [(1 + u) (1 + v), (1 + u) (1 + v) (1 + w^2) T]`,
* `I₁₂ = [(1 + u) (1 + v) (1 + w), (1 + u) (1 + v) (1 + w) T]`.

The intervals `I₁, I₂, I₅, I₆, I₃, I₄, I₇` (in this order) form a chain: the left end of each of
them, after the first, is at least `1` and at most the right end of the preceding one.  Also,
the left end of `I₁₀` lies between the two ends of `I₉`.  The inequalities (I2)–(I7) below are
the six links of the chain; they follow from the numeric inequalities (i1)–(i6) and from the
lower bounds for `T_5`. -/

/-- `1 + w ≤ (1 + v^2) (1 + w^2) T`, i.e. `1 + 5^(-r) ≤ (1 + 9^(-r)) (1 + 25^(-r)) T_5`.  This is
used for the link (I6) and for the overlap of `I₉` and `I₁₀`. -/
theorem sixUpper_core_five {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20) :
    1 + (5 : ℝ) ^ (-r) ≤
      (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_num_three hr
  have hw : 0 ≤ ((5 : ℝ) ^ (-r)) ^ 2 := by positivity
  refine sixUpper_le_prod_two (s := (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r) +
    (17 : ℝ) ^ (-r) + (19 : ℝ) ^ (-r) + (23 : ℝ) ^ (-r) + (29 : ℝ) ^ (-r))
    (by positivity) hw (by positivity) ?_ ?_
  · rw [sixUpper_three_sq]
    linarith
  · linarith [sixUpper_tail_five hr1]

/-- (I2) The left end `1 + w` of `I₂` lies below the right end of `I₁`. -/
theorem sixUpper_link_two {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20) :
    1 + (5 : ℝ) ^ (-r) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) *
        tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_num_one hr
  have hw : 0 ≤ ((5 : ℝ) ^ (-r)) ^ 2 := by positivity
  refine sixUpper_le_prod_three (s := (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r))
    (by positivity) (by positivity) hw (by positivity) ?_ ?_
  · rw [sixUpper_two_cube, sixUpper_three_sq]
    linarith
  · linarith [sixUpper_tail_five_thirteen hr1]

/-- (I5) The left end `1 + u^2` of `I₅` lies below the right end of `I₂`. -/
theorem sixUpper_link_five {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20) :
    1 + ((2 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + (5 : ℝ) ^ (-r)) *
        tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_num_two hr
  refine sixUpper_le_prod_three (s := (7 : ℝ) ^ (-r)) (by positivity) (by positivity)
    (by positivity) (by positivity) ?_ (sixUpper_tail_five_seven hr1)
  rw [sixUpper_two_sq, sixUpper_two_cube, sixUpper_three_sq]
  exact h

/-- (I6) The left end `(1 + u^2) (1 + w)` of `I₆` lies below the right end of `I₅`. -/
theorem sixUpper_link_six {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20) :
    (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (5 : ℝ) ^ (-r)) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) *
        tail (unitarySigma (-r)) 5 := by
  have hu : 0 ≤ 1 + ((2 : ℝ) ^ (-r)) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left (sixUpper_core_five hr1 hr) hu
  linarith

/-- (I3) The left end `1 + v` of `I₃` lies below the right end of `I₆`. -/
theorem sixUpper_link_three {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20) :
    1 + (3 : ℝ) ^ (-r) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + (5 : ℝ) ^ (-r)) *
        tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_num_four hr
  refine sixUpper_le_prod_three (s := (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r))
    (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
  · rw [sixUpper_two_sq, sixUpper_three_sq]
    linarith
  · linarith [sixUpper_tail_five_thirteen hr1]

/-- (I4) The left end `(1 + v) (1 + w)` of `I₄` lies below the right end of `I₃`. -/
theorem sixUpper_link_four {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20) :
    (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + (3 : ℝ) ^ (-r)) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) *
        tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_num_five hr
  have hw : 0 ≤ ((5 : ℝ) ^ (-r)) ^ 2 := by positivity
  have hv : 0 ≤ 1 + (3 : ℝ) ^ (-r) := by positivity
  -- `1 + w ≤ (1 + u^3) (1 + w^2) T`
  have key : 1 + (5 : ℝ) ^ (-r) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 := by
    refine sixUpper_le_prod_two (s := (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) + (13 : ℝ) ^ (-r) +
      (17 : ℝ) ^ (-r)) (by positivity) hw (by positivity) ?_ ?_
    · rw [sixUpper_two_cube]
      linarith
    · linarith [sixUpper_tail_five_seventeen hr1]
  have h' := mul_le_mul_of_nonneg_left key hv
  linarith

/-- (I7) The left end `(1 + u^2) (1 + v)` of `I₇` lies below the right end of `I₄`. -/
theorem sixUpper_link_seven {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20) :
    (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (3 : ℝ) ^ (-r)) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) *
        tail (unitarySigma (-r)) 5 := by
  have h := sixUpper_num_six hr
  have hv : 0 ≤ 1 + (3 : ℝ) ^ (-r) := by positivity
  -- `1 + u^2 ≤ (1 + u^3) (1 + w) T`
  have key : 1 + ((2 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + (5 : ℝ) ^ (-r)) * tail (unitarySigma (-r)) 5 := by
    refine sixUpper_le_prod_two (s := (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r)) (by positivity)
      (by positivity) (by positivity) ?_ ?_
    · rw [sixUpper_two_sq, sixUpper_two_cube]
      linarith
    · linarith [sixUpper_tail_five_eleven hr1]
  have h' := mul_le_mul_of_nonneg_right key hv
  linarith

/-- The left end `(1 + u) (1 + w)` of `I₁₀` lies below the right end of `I₉`. -/
theorem sixUpper_link_ten {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20) :
    (1 + (2 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) ≤
      (1 + (2 : ℝ) ^ (-r)) * (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) *
        tail (unitarySigma (-r)) 5 := by
  have hu : 0 ≤ 1 + (2 : ℝ) ^ (-r) := by positivity
  have h := mul_le_mul_of_nonneg_left (sixUpper_core_five hr1 hr) hu
  linarith

/-! ### The primes `11 ≤ q < 23`: a certified table at the exponent `49/20` -/

/-- The scale used in the table of primes for the exponent `49/20`. -/
def sixUpperS : ℕ := 10 ^ 10

/-- The primes `q ∈ [11, 200]` with `⌊10^10 * q^(-49/20)⌋`. -/
def sixUpperTbl : List (ℕ × ℕ) :=
  [(11, 28092340), (13, 18656870), (17, 9669413), (19, 7362980), (23, 4610699), (29, 2612912),
   (31, 2219033), (37, 1438486), (41, 1118612), (43, 995410), (47, 800497), (53, 596381),
   (59, 458577), (61, 422612), (67, 335827), (71, 291351), (73, 272181), (79, 224291),
   (83, 198727), (89, 167492), (97, 135646), (101, 122860), (103, 117097), (107, 106662),
   (109, 101930), (113, 93316), (127, 70094), (131, 64965), (137, 58214), (139, 56184),
   (149, 47390), (151, 45867), (157, 41691), (163, 38031), (167, 35838), (173, 32869),
   (179, 30235), (181, 29423), (191, 25791), (193, 25141), (197, 23908), (199, 23324)]

/-- `sixUpperTbl` lists exactly the primes in `[11, 200]`, with certified values
`⌊10^10 * q^(-49/20)⌋`. -/
theorem sixUpperTbl_tblOK : tblOK 49 20 sixUpperS 10 200 15 sixUpperTbl = true := by
  decide +kernel

/-- For every entry `(q, L)` of `sixUpperTbl` with `q < 23`, the later entries have
`∑ L' ≥ L + 1`. -/
theorem sixUpperTbl_sufOK : denSufOK 23 sixUpperTbl = true := by decide +kernel

/-- The condition on the large primes: for `1 < r ≤ 49/20`, every prime `q > 5` satisfies
`LargeOK`, provided the prime `7` is not mighty. -/
theorem sixUpper_largeOK {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20)
    (h7 : 1 + (7 : ℝ) ^ (-r) ≤ (1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7)
    {q : ℕ} (hq : q.Prime) (h5 : 5 < q) : LargeOK (unitarySigma (-r)) q := by
  rcases lt_or_ge q 23 with hlt | hge
  · by_cases hq7 : q = 7
    · -- `q = 7`: the hypothesis
      subst hq7
      exact usig_largeOK_of_chain hr1 hq (by exact_mod_cast h7)
    · -- `11 ≤ q < 23`: the certified table
      have h10 : 10 < q := by
        by_contra hcon
        have : q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> norm_num at hq
      have hS : 0 < sixUpperS := by decide
      have hr' : r ≤ ((49 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := by
        push_cast
        exact hr
      obtain ⟨F, hF, hsum⟩ := density_of_table (by norm_num : 0 < 20) hS sixUpperTbl_tblOK
        sixUpperTbl_sufOK hr' hq h10 (by omega) hlt
      exact usig_largeOK_of_sum hr1 hq F hF hsum
  · -- `q ≥ 23`
    exact usig_largeOK_of_ge hr1 (by linarith) hq hge

/-! ### The flat intervals for the primes `2`, `3` and `5` -/

/-- The twelve flat items for the primes `2`, `3` and `5` (with `A = 3` for the prime `2` and
`A = 2` for the primes `3` and `5`).  In the notation above, they are listed in the order
`I₁, I₉, I₅, I₃, I₁₁, I₇, I₂, I₁₀, I₆, I₄, I₁₂, I₈`. -/
theorem sixUpper_flatR (c₂ c₃ c₅ : ℝ) :
    flatR [uOptsR c₂ 3, uOptsR c₃ 2, uOptsR c₅ 2] =
      [(1, (1 + c₂ ^ 3) * (1 + c₃ ^ 2) * (1 + c₅ ^ 2)),
       (1 + c₂, (1 + c₂) * (1 + c₃ ^ 2) * (1 + c₅ ^ 2)),
       (1 + c₂ ^ 2, (1 + c₂ ^ 2) * (1 + c₃ ^ 2) * (1 + c₅ ^ 2)),
       (1 + c₃, (1 + c₂ ^ 3) * (1 + c₃) * (1 + c₅ ^ 2)),
       ((1 + c₂) * (1 + c₃), (1 + c₂) * (1 + c₃) * (1 + c₅ ^ 2)),
       ((1 + c₂ ^ 2) * (1 + c₃), (1 + c₂ ^ 2) * (1 + c₃) * (1 + c₅ ^ 2)),
       (1 + c₅, (1 + c₂ ^ 3) * (1 + c₃ ^ 2) * (1 + c₅)),
       ((1 + c₂) * (1 + c₅), (1 + c₂) * (1 + c₃ ^ 2) * (1 + c₅)),
       ((1 + c₂ ^ 2) * (1 + c₅), (1 + c₂ ^ 2) * (1 + c₃ ^ 2) * (1 + c₅)),
       ((1 + c₃) * (1 + c₅), (1 + c₂ ^ 3) * (1 + c₃) * (1 + c₅)),
       ((1 + c₂) * (1 + c₃) * (1 + c₅), (1 + c₂) * (1 + c₃) * (1 + c₅)),
       ((1 + c₂ ^ 2) * (1 + c₃) * (1 + c₅), (1 + c₂ ^ 2) * (1 + c₃) * (1 + c₅))] := by
  simp [flatR, uOptsR, List.range_succ, mul_assoc]

/-- A union over a list of twelve items, regrouped into five groups: the items number
`1, 7, 3, 9, 4, 10, 6`, the item number `12`, the items number `2, 8`, the item number `5` and
the item number `11`. -/
theorem sixUpper_biUnion_twelve (g : ℝ × ℝ → Set ℝ)
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ : ℝ × ℝ) :
    (⋃ xy ∈ [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂], g xy) =
      (g a₁ ∪ g a₇ ∪ g a₃ ∪ g a₉ ∪ g a₄ ∪ g a₁₀ ∪ g a₆) ∪ g a₁₂ ∪ (g a₂ ∪ g a₈) ∪ g a₅ ∪
        g a₁₁ := by
  ext v
  simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
    exists_prop, or_and_right, exists_or, exists_eq_left]
  tauto

/-! ### Chains of intervals and the number of components -/

/-- Adding an interval to a preconnected set which contains `[a, M]`: if the left end `l` of
the new interval lies in `[a, M]`, then the union is preconnected and contains `[a, R]`. -/
theorem sixUpper_step {U : Set ℝ} {a M l R : ℝ} (hU : IsPreconnected U) (hM : Icc a M ⊆ U)
    (h1 : a ≤ l) (h2 : l ≤ M) :
    IsPreconnected (U ∪ Icc l R) ∧ Icc a R ⊆ U ∪ Icc l R := by
  constructor
  · rcases le_or_gt l R with h | h
    · exact IsPreconnected.union l (hM ⟨h1, h2⟩) ⟨le_rfl, h⟩ hU isPreconnected_Icc
    · rw [Icc_eq_empty (not_le.2 h), union_empty]
      exact hU
  · intro x hx
    rcases le_or_gt x l with h | h
    · exact Or.inl (hM ⟨hx.1, h.trans h2⟩)
    · exact Or.inr ⟨h.le, hx.2⟩

/-- A chain of seven intervals: if the left end of every interval after the first lies between
the left end of the first interval and the right end of the preceding interval, then the union
is preconnected. -/
theorem sixUpper_chain_seven {a l₁ l₂ l₃ l₄ l₅ l₆ R₀ R₁ R₂ R₃ R₄ R₅ R₆ : ℝ}
    (h₁ : a ≤ l₁) (h₁' : l₁ ≤ R₀) (h₂ : a ≤ l₂) (h₂' : l₂ ≤ R₁) (h₃ : a ≤ l₃) (h₃' : l₃ ≤ R₂)
    (h₄ : a ≤ l₄) (h₄' : l₄ ≤ R₃) (h₅ : a ≤ l₅) (h₅' : l₅ ≤ R₄) (h₆ : a ≤ l₆) (h₆' : l₆ ≤ R₅) :
    IsPreconnected (Icc a R₀ ∪ Icc l₁ R₁ ∪ Icc l₂ R₂ ∪ Icc l₃ R₃ ∪ Icc l₄ R₄ ∪ Icc l₅ R₅ ∪
      Icc l₆ R₆) := by
  have s₀ : IsPreconnected (Icc a R₀) ∧ Icc a R₀ ⊆ Icc a R₀ := ⟨isPreconnected_Icc, Subset.rfl⟩
  have s₁ := sixUpper_step (R := R₁) s₀.1 s₀.2 h₁ h₁'
  have s₂ := sixUpper_step (R := R₂) s₁.1 s₁.2 h₂ h₂'
  have s₃ := sixUpper_step (R := R₃) s₂.1 s₂.2 h₃ h₃'
  have s₄ := sixUpper_step (R := R₄) s₃.1 s₃.2 h₄ h₄'
  have s₅ := sixUpper_step (R := R₅) s₄.1 s₄.2 h₅ h₅'
  exact (sixUpper_step (R := R₆) s₅.1 s₅.2 h₆ h₆').1

/-- A union of five preconnected sets has at most five connected components. -/
theorem sixUpper_numComponents_le_five {K V₁ V₂ V₃ V₄ V₅ : Set ℝ}
    (hK : K = V₁ ∪ V₂ ∪ V₃ ∪ V₄ ∪ V₅) (h₁ : IsPreconnected V₁) (h₂ : IsPreconnected V₂)
    (h₃ : IsPreconnected V₃) (h₄ : IsPreconnected V₄) (h₅ : IsPreconnected V₅) :
    numComponents K ≤ 5 := by
  subst hK
  have h := numComponents_le_of_cover (K := V₁ ∪ V₂ ∪ V₃ ∪ V₄ ∪ V₅) (n := 5)
    ![V₁, V₂, V₃, V₄, V₅] ?_ ?_ ?_
  · exact_mod_cast h
  · intro i
    fin_cases i
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
    · exact fun x hx => Or.inl (Or.inl (Or.inr hx))
    · exact fun x hx => Or.inl (Or.inr hx)
    · exact fun x hx => Or.inr hx
  · rintro x ((((hx | hx) | hx) | hx) | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
    · exact ⟨2, hx⟩
    · exact ⟨3, hx⟩
    · exact ⟨4, hx⟩
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅

/-! ### At most five components -/

/-- For `1 < r ≤ 49/20`, if the prime `7` is not mighty, then the closure of the range of
`σ*_{-r}` has at most five connected components. -/
theorem usig_numComponents_le_five {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 49 / 20)
    (h7 : 1 + (7 : ℝ) ^ (-r) ≤ (1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7) :
    numComponents (closure (posRange (unitarySigma (-r)))) ≤ 5 := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hf := unitarySigma_isMul (-r)
  have hbd := usig_bdd hr1
  have hsmall := usig_tail_small hr1
  have hT1 : 1 ≤ tail (unitarySigma (-r)) 5 := one_le_tail hf hbd 5
  have hc2 : 0 < (2 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : 0 < (3 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc5 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2' : (2 : ℝ) ^ (-r) < 1 := by exact_mod_cast uc_lt_one hr0 Nat.prime_two
  have hc3' : (3 : ℝ) ^ (-r) < 1 := by exact_mod_cast uc_lt_one hr0 Nat.prime_three
  have hc5' : (5 : ℝ) ^ (-r) < 1 := by exact_mod_cast uc_lt_one hr0 Nat.prime_five
  -- the options of the primes `2`, `3` and `5`: the block `{e = 0 or e ≥ A}` and the singletons
  -- `e = 1, …, A - 1` (with `A = 3` for the prime `2` and `A = 2` for the primes `3` and `5`)
  have hv2 : OptsValid (unitarySigma (-r)) 5 2 (uOptsR ((2 : ℝ) ^ (-r)) 3) :=
    uOpts_valid hc2 hc2' (usig_pow_zero r 2)
      (fun e he => by exact_mod_cast usig_prime_pow r Nat.prime_two he) hT1 (by norm_num)
      (sixUpper_merge_two hr1)
  have hv3 : OptsValid (unitarySigma (-r)) 5 3 (uOptsR ((3 : ℝ) ^ (-r)) 2) :=
    uOpts_valid hc3 hc3' (usig_pow_zero r 3)
      (fun e he => by exact_mod_cast usig_prime_pow r Nat.prime_three he) hT1 (by norm_num)
      (sixUpper_merge_three hr1)
  have hv5 : OptsValid (unitarySigma (-r)) 5 5 (uOptsR ((5 : ℝ) ^ (-r)) 2) :=
    uOpts_valid hc5 hc5' (usig_pow_zero r 5)
      (fun e he => by exact_mod_cast usig_prime_pow r Nat.prime_five he) hT1 (by norm_num)
      (sixUpper_merge_five hr1)
  have hopts : List.Forall₂ (OptsValid (unitarySigma (-r)) 5) [2, 3, 5]
      [uOptsR ((2 : ℝ) ^ (-r)) 3, uOptsR ((3 : ℝ) ^ (-r)) 2, uOptsR ((5 : ℝ) ^ (-r)) 2] :=
    List.Forall₂.cons hv2 (List.Forall₂.cons hv3 (List.Forall₂.cons hv5 List.Forall₂.nil))
  have hnd : ([2, 3, 5] : List ℕ).Nodup := by decide
  have hps : ∀ p ∈ ([2, 3, 5] : List ℕ), p.Prime ∧ p ≤ 5 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hall : ∀ p : ℕ, p.Prime → p ≤ 5 → p ∈ ([2, 3, 5] : List ℕ) := by
    intro p hp hle
    interval_cases p <;> first | (simp; done) | (exfalso; revert hp; norm_num)
  have hlarge : ∀ q : ℕ, q.Prime → 5 < q → LargeOK (unitarySigma (-r)) q :=
    fun q hq h5 => sixUpper_largeOK hr1 hr h7 hq h5
  -- the structure theorem: the closure is the union of twelve intervals
  have hcl := closure_posRange_eq hf hbd hnd hps hall hopts hlarge hsmall
  rw [sixUpper_flatR, sixUpper_biUnion_twelve] at hcl
  dsimp only at hcl
  -- five preconnected sets (with `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)`): the chain
  -- `I₁, I₂, I₅, I₆, I₃, I₄, I₇`, the interval `I₈`, the overlapping intervals `I₉, I₁₀`, the
  -- interval `I₁₁` and the interval `I₁₂`
  have hsq2 : 0 < ((2 : ℝ) ^ (-r)) ^ 2 := pow_pos hc2 2
  refine sixUpper_numComponents_le_five hcl
    (sixUpper_chain_seven ?_ (sixUpper_link_two hr1 hr) ?_ (sixUpper_link_five hr1 hr) ?_
      (sixUpper_link_six hr1 hr) ?_ (sixUpper_link_three hr1 hr) ?_ (sixUpper_link_four hr1 hr)
      ?_ (sixUpper_link_seven hr1 hr))
    isPreconnected_Icc
    (sixUpper_step isPreconnected_Icc Subset.rfl ?_ (sixUpper_link_ten hr1 hr)).1
    isPreconnected_Icc isPreconnected_Icc
  · -- `1 ≤ 1 + w`
    linarith
  · -- `1 ≤ 1 + u^2`
    linarith
  · -- `1 ≤ (1 + u^2) (1 + w)`
    nlinarith [mul_pos hsq2 hc5]
  · -- `1 ≤ 1 + v`
    linarith
  · -- `1 ≤ (1 + v) (1 + w)`
    nlinarith [mul_pos hc3 hc5]
  · -- `1 ≤ (1 + u^2) (1 + v)`
    nlinarith [mul_pos hsq2 hc3]
  · -- `1 + u ≤ (1 + u) (1 + w)`
    nlinarith [mul_pos hc2 hc5]

end DivRanges
