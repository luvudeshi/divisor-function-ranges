/-
Four inequalities between local factors and the tail `T_7 = tail (unitarySigma (-r)) 7`.

Write `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)`, `x = 7^(-r)`.

* `ten_not_strong`: for `1 < r ≤ 5/2`, `1 + w ≤ (1 + v²)(1 + w²)(1 + x) T_7`;
* `ten_strong`: for `r ≥ 21/8`, `(1 + v²)(1 + w²)(1 + x) T_7 < 1 + w`;
* `ten_seven_strong`: for `r ≥ 5/2`, `(1 + w²)(1 + x²) T_7 < 1 + x`;
* `ten_four_strong`: for `r ≥ 5/2`, `(1 + u³)(1 + w) T_7 < 1 + u²`.

(Numerically, the inequality `(1 + v²)(1 + w²)(1 + x) T_7 < 1 + w` holds exactly for
`r > 2.61367…`, and the last two hold exactly for `r > 2.47703…` and `r > 2.47922…`; these
values are not used and not proved here.)  The proofs rest on two tables of certified floors
`⌊10^10 * q^(-a/b)⌋` for the primes `7 < q ≤ 2000`, at the exponents `5/2` and `21/8`, which
were generated with exact integer arithmetic and are checked by the kernel.
-/
import UnitaryRanges.ZubTenData
import UnitaryRanges.ZubTenBasic
import UnitaryRanges.ZubSixUpper

namespace DivRanges

open Set

/-! ### The certified tables -/

/-- `tenTblA` lists exactly the primes in `[11, 2000]`, with certified values
`⌊10^10 * q^(-5/2)⌋`. -/
theorem tenTblA_tblOK : tblOK 5 2 (10 ^ 10) 7 2000 45 tenTblA = true := by decide +kernel

/-- The sum of the entries `L` of `tenTblA`. -/
theorem tenTblA_sum : (tenTblA.map Prod.snd).sum = 71509942 := by decide +kernel

/-- The sum of the numbers `L + 1` over the entries of `tenTblA`. -/
theorem tenTblA_sum' : (tenTblA.map fun x => x.2 + 1).sum = 71510241 := by decide +kernel

/-- `tenTblB` lists exactly the primes in `[11, 2000]`, with certified values
`⌊10^10 * q^(-21/8)⌋`. -/
theorem tenTblB_tblOK : tblOK 21 8 (10 ^ 10) 7 2000 45 tenTblB = true := by decide +kernel

/-- For every entry `(q, L)` of `tenTblB` with `q < 23`, the later entries have
`∑ L' ≥ L + 1`. -/
theorem tenTblB_sufOK : denSufOK 23 tenTblB = true := by decide +kernel

/-- The sum of the entries `L` of `tenTblB`. -/
theorem tenTblB_sum : (tenTblB.map Prod.snd).sum = 50429160 := by decide +kernel

/-- The sum of the numbers `L + 1` over the entries of `tenTblB`. -/
theorem tenTblB_sum' : (tenTblB.map fun x => x.2 + 1).sum = 50429459 := by decide +kernel

/-- `x^(-5/2) ≤ (9/400) / x^2` for `x ≥ 2000` (because `2000^(-1/2) ≤ 9/400`). -/
theorem tenA_crude (x : ℝ) (hx : ((2000 : ℕ) : ℝ) ≤ x) :
    x ^ (-(((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) ≤ 9 / 400 * (x ^ 2)⁻¹ :=
  ten_rpow_le_inv_sq (a := 5) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hx

/-- `x^(-21/8) ≤ (87/10000) / x^2` for `x ≥ 2000` (because `2000^(-5/8) ≤ 87/10000`). -/
theorem tenB_crude (x : ℝ) (hx : ((2000 : ℕ) : ℝ) ≤ x) :
    x ^ (-(((21 : ℕ) : ℝ) / ((8 : ℕ) : ℝ))) ≤ 87 / 10000 * (x ^ 2)⁻¹ :=
  ten_rpow_le_inv_sq (a := 21) (b := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hx

/-- `x^(k+1) ≤ x₀^k * x` for `0 ≤ x ≤ x₀`. -/
theorem ten_pow_le {x x₀ : ℝ} (hx : 0 ≤ x) (hx₀ : x ≤ x₀) (k : ℕ) :
    x ^ (k + 1) ≤ x₀ ^ k * x := by
  calc x ^ (k + 1) = x ^ k * x := pow_succ x k
    _ ≤ x₀ ^ k * x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx₀ k) hx

/-! ### The inequality `1 + w ≤ (1 + v²)(1 + w²)(1 + x) T_7` for `r ≤ 5/2` -/

/-- For `1 < r ≤ 5/2`: `1 + 5^(-r) ≤ (1 + 9^(-r)) (1 + 25^(-r)) (1 + 7^(-r)) T_7`.  Indeed
`(5/9)^r ≥ 0.23`, `(5/7)^r ≥ 0.4312` and `T_7 ≥ 1 + 0.3997 * 5^(-r)` for `r ≤ 5/2`. -/
theorem ten_not_strong {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 5 / 2) :
    1 + (5 : ℝ) ^ (-r) ≤
      (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * (1 + (7 : ℝ) ^ (-r)) *
        tail (unitarySigma (-r)) 7 := by
  have hr' : r ≤ ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
    push_cast
    exact hr
  have hw0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hx0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h9 : 23 / 100 * (5 : ℝ) ^ (-r) ≤ (9 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h7 : 539 / 1250 * (5 : ℝ) ^ (-r) ≤ (7 : ℝ) ^ (-r) :=
    ten_ratio_ge (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hT : 1 + 3997 / 10000 * (5 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 7 :=
    ten_tail_ge (a := 5) (b := 2) (c := 55901 / 1000) (by norm_num) (by norm_num)
      tenTblA_tblOK tenTblA_sum hr1 hr' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  refine sixUpper_le_prod_three (s := 3997 / 10000 * (5 : ℝ) ^ (-r)) (by positivity)
    (by positivity) hx0.le (by positivity) ?_ hT
  rw [sixUpper_three_sq]
  linarith [sq_nonneg ((5 : ℝ) ^ (-r))]

/-! ### The inequality `(1 + w²)(1 + x²) T_7 < 1 + x` for `r ≥ 5/2` -/

/-- For `r ≥ 5/2`: `(1 + 25^(-r)) (1 + 49^(-r)) T_7 < 1 + 7^(-r)`.  Indeed, with `x = 7^(-r)`,
we have `25^(-r) ≤ 0.0415 x`, `x ≤ 0.00772` and `T_7 ≤ 1 / (1 - 0.9286 x)`. -/
theorem ten_seven_strong {r : ℝ} (hr : 5 / 2 ≤ r) :
    (1 + ((5 : ℝ) ^ (-r)) ^ 2) * (1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7 <
      1 + (7 : ℝ) ^ (-r) := by
  have hr' : ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ≤ r := by
    push_cast
    exact hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hx0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hz0 : 0 < (25 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h25 : (25 : ℝ) ^ (-r) ≤ 83 / 2000 * (7 : ℝ) ^ (-r) :=
    ten_ratio_le (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hx1 : (7 : ℝ) ^ (-r) ≤ 193 / 25000 :=
    ten_rpow_neg_le (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num)
      (by norm_num)
  have hT : tail (unitarySigma (-r)) 7 ≤ 1 / (1 - 4643 / 5000 * (7 : ℝ) ^ (-r)) :=
    ten_tail_le (a := 5) (b := 2) (C := 2593 / 20) (y₀ := 193 / 25000) (by norm_num)
      (by norm_num) tenTblA_tblOK tenTblA_sum' (by norm_num) (by norm_num) tenA_crude hr0 hr'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1
      (by norm_num)
  rw [sixUpper_five_sq]
  generalize (7 : ℝ) ^ (-r) = x at hx0 h25 hx1 hT ⊢
  generalize (25 : ℝ) ^ (-r) = z at hz0 h25 ⊢
  have hpos : 0 < 1 - 4643 / 5000 * x := by linarith
  have hx2 : x ^ 2 ≤ 193 / 25000 * x := by simpa using ten_pow_le hx0.le hx1 1
  have hx3 : x ^ 3 ≤ (193 / 25000) ^ 2 * x := by simpa using ten_pow_le hx0.le hx1 2
  calc (1 + z) * (1 + x ^ 2) * tail (unitarySigma (-r)) 7
      ≤ (1 + z) * (1 + x ^ 2) * (1 / (1 - 4643 / 5000 * x)) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ (1 + 83 / 2000 * x) * (1 + x ^ 2) * (1 / (1 - 4643 / 5000 * x)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (one_div_nonneg.mpr hpos.le)
    _ < 1 + x := by
        rw [mul_one_div, div_lt_iff₀ hpos]
        nlinarith [hx2, hx3, hx0]

/-! ### The inequality `(1 + u³)(1 + w) T_7 < 1 + u²` for `r ≥ 5/2` -/

/-- For `r ≥ 5/2`: `(1 + 8^(-r)) (1 + 5^(-r)) T_7 < 1 + 4^(-r)`.  Indeed, with `y = 4^(-r)`, we
have `8^(-r) ≤ 0.1768 y`, `5^(-r) ≤ 0.5725 y`, `y ≤ 1/32` and `T_7 ≤ 1 / (1 - 0.2292 y)`. -/
theorem ten_four_strong {r : ℝ} (hr : 5 / 2 ≤ r) :
    (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + (5 : ℝ) ^ (-r)) * tail (unitarySigma (-r)) 7 <
      1 + ((2 : ℝ) ^ (-r)) ^ 2 := by
  have hr' : ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ≤ r := by
    push_cast
    exact hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hy0 : 0 < (4 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have ha0 : 0 < (8 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hb0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h8 : (8 : ℝ) ^ (-r) ≤ 221 / 1250 * (4 : ℝ) ^ (-r) :=
    ten_ratio_le (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h5 : (5 : ℝ) ^ (-r) ≤ 229 / 400 * (4 : ℝ) ^ (-r) :=
    ten_ratio_le (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hy1 : (4 : ℝ) ^ (-r) ≤ 1 / 32 :=
    ten_rpow_neg_le (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num)
      (by norm_num)
  have hT : tail (unitarySigma (-r)) 7 ≤ 1 / (1 - 573 / 2500 * (4 : ℝ) ^ (-r)) :=
    ten_tail_le (a := 5) (b := 2) (C := 32) (y₀ := 1 / 32) (by norm_num)
      (by norm_num) tenTblA_tblOK tenTblA_sum' (by norm_num) (by norm_num) tenA_crude hr0 hr'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy1
      (by norm_num)
  rw [sixUpper_two_cube, sixUpper_two_sq]
  generalize (4 : ℝ) ^ (-r) = y at hy0 h8 h5 hy1 hT ⊢
  generalize (8 : ℝ) ^ (-r) = a at ha0 h8 ⊢
  generalize (5 : ℝ) ^ (-r) = b at hb0 h5 ⊢
  have hpos : 0 < 1 - 573 / 2500 * y := by linarith
  have hy2 : y ^ 2 ≤ 1 / 32 * y := by simpa using ten_pow_le hy0.le hy1 1
  calc (1 + a) * (1 + b) * tail (unitarySigma (-r)) 7
      ≤ (1 + a) * (1 + b) * (1 / (1 - 573 / 2500 * y)) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ (1 + 221 / 1250 * y) * (1 + 229 / 400 * y) * (1 / (1 - 573 / 2500 * y)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
          (one_div_nonneg.mpr hpos.le)
    _ < 1 + y := by
        rw [mul_one_div, div_lt_iff₀ hpos]
        nlinarith [hy2, hy0]

/-! ### The inequality `(1 + v²)(1 + w²)(1 + x) T_7 < 1 + w` for `r ≥ 21/8` -/

/-- For `r ≥ 21/8`: `(1 + 9^(-r)) (1 + 25^(-r)) (1 + 7^(-r)) T_7 < 1 + 5^(-r)`.  Indeed, with
`w = 5^(-r)`, we have `9^(-r) ≤ 0.21376 w`, `7^(-r) ≤ 0.41345 w`, `w ≤ 0.014629` and
`T_7 ≤ 1 / (1 - 0.34504 w)`. -/
theorem ten_strong {r : ℝ} (hr : 21 / 8 ≤ r) :
    (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * (1 + (7 : ℝ) ^ (-r)) *
      tail (unitarySigma (-r)) 7 < 1 + (5 : ℝ) ^ (-r) := by
  have hr' : ((21 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) ≤ r := by
    push_cast
    exact hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hw0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have ha0 : 0 < (9 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hb0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h9 : (9 : ℝ) ^ (-r) ≤ 668 / 3125 * (5 : ℝ) ^ (-r) :=
    ten_ratio_le (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h7 : (7 : ℝ) ^ (-r) ≤ 8269 / 20000 * (5 : ℝ) ^ (-r) :=
    ten_ratio_le (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hw1 : (5 : ℝ) ^ (-r) ≤ 14629 / 1000000 :=
    ten_rpow_neg_le (a := 21) (b := 8) (by norm_num) hr' (by norm_num) (by norm_num)
      (by norm_num)
  have hT : tail (unitarySigma (-r)) 7 ≤ 1 / (1 - 4313 / 12500 * (5 : ℝ) ^ (-r)) :=
    ten_tail_le (a := 21) (b := 8) (C := 1709 / 25) (y₀ := 14629 / 1000000) (by norm_num)
      (by norm_num) tenTblB_tblOK tenTblB_sum' (by norm_num) (by norm_num) tenB_crude hr0 hr'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw1
      (by norm_num)
  rw [sixUpper_three_sq]
  generalize (5 : ℝ) ^ (-r) = w at hw0 h9 h7 hw1 hT ⊢
  generalize (9 : ℝ) ^ (-r) = a at ha0 h9 ⊢
  generalize (7 : ℝ) ^ (-r) = b at hb0 h7 ⊢
  have hpos : 0 < 1 - 4313 / 12500 * w := by linarith
  have hw2 : w ^ 2 ≤ 14629 / 1000000 * w := by simpa using ten_pow_le hw0.le hw1 1
  have hw3 : w ^ 3 ≤ (14629 / 1000000) ^ 2 * w := by simpa using ten_pow_le hw0.le hw1 2
  have hw4 : w ^ 4 ≤ (14629 / 1000000) ^ 3 * w := by simpa using ten_pow_le hw0.le hw1 3
  calc (1 + a) * (1 + w ^ 2) * (1 + b) * tail (unitarySigma (-r)) 7
      ≤ (1 + a) * (1 + w ^ 2) * (1 + b) * (1 / (1 - 4313 / 12500 * w)) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ (1 + 668 / 3125 * w) * (1 + w ^ 2) * (1 + 8269 / 20000 * w) *
          (1 / (1 - 4313 / 12500 * w)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith)
            (by positivity) (by positivity))
          (one_div_nonneg.mpr hpos.le)
    _ < 1 + w := by
        rw [mul_one_div, div_lt_iff₀ hpos]
        nlinarith [hw2, hw3, hw4, hw0]

end DivRanges
