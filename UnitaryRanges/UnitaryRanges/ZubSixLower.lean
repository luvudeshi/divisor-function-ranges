/-
The lower bound `N*(-r) ≥ 7` when the prime `7` is "mighty".

Let `r ≥ 12/5`, `f = σ*_{-r}`, `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)`, `x = 7^(-r)`,
`T = tail f 5` and `T' = tail f 7` (the suprema of `f` over the numbers all of whose prime factors
exceed `5`, resp. `7`).  Since `r ≥ 7/3` the prime `5` is mighty (`five_mighty`), that is
`(1 + w²) T < 1 + w`, so the four intervals `G_D`, `G_A`, `G_B`, `G_C` of `ZubLower.lean` contain
no value of `f`.  Every positive integer is `n = 2^a * 3^b * 5^c * 7^d * m` with `m` 7-rough, and
`f n = A * B * C * D * M` where `A = f (2^a)`, `B = f (3^b)`, `C = f (5^c)`, `D = f (7^d)` and
`1 ≤ M = f m ≤ T'`; moreover `N = D * M` is the value at the 5-rough number `7^d * m`, so that
`1 ≤ N ≤ T`.  If `7` is mighty, i.e. `(1 + x²) T' < 1 + x`, then the two further intervals

* `G_F = ((1 + u²)(1 + v)(1 + w)(1 + x²) T', (1 + u²)(1 + v)(1 + w)(1 + x))`,
* `G_E = ((1 + u)(1 + v)(1 + w)(1 + x²) T', (1 + u)(1 + v)(1 + w)(1 + x))`

are nonempty and contain no value of `f` either.  The six gaps are ordered as
`G_D < G_F < G_A < G_B < G_C < G_E` and they separate the seven values
`f 1 < f 60 < f 420 < f 2 < f 6 < f 30 < f 210`.  Hence the closure of the range of `f` has at
least seven connected components.
-/
import UnitaryRanges.ZubLower
import UnitaryRanges.ZubMighty

namespace DivRanges

/-! ### Numerical bounds for `7^(-r)` when `r ≥ 12/5` -/

/-- For `0 < a ≤ b`, `r ≥ 12/5` and a constant `q ≥ 0` with `(a/b)^12 ≤ q^5` (that is,
`(a/b)^(12/5) ≤ q`) we have `b^(-r) ≤ q * a^(-r)`. -/
theorem sixLower_rpow_le {a b q r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 0 ≤ q)
    (h : (a / b) ^ 12 ≤ q ^ 5) (hr : 12 / 5 ≤ r) : b ^ (-r) ≤ q * a ^ (-r) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hx0 : 0 < a / b := div_pos ha hb
  have hx1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  have h0 : (0 : ℝ) ≤ (a / b) ^ ((12 : ℝ) / 5) := Real.rpow_nonneg hx0.le _
  have h1 : ((a / b) ^ ((12 : ℝ) / 5)) ^ (5 : ℕ) = (a / b) ^ (12 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
    norm_num
  have h2 : ((a / b) ^ ((12 : ℝ) / 5)) ^ (5 : ℕ) ≤ q ^ (5 : ℕ) := by rw [h1]; exact h
  have h3 : (a / b) ^ ((12 : ℝ) / 5) ≤ q := (pow_le_pow_iff_left₀ h0 hq (by norm_num)).mp h2
  have h4 : (a / b) ^ r ≤ q := (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hr).trans h3
  have h5 : b ^ (-r) = (a / b) ^ r * a ^ (-r) := by
    rw [Real.div_rpow ha.le hb.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
    have : a ^ r ≠ 0 := (Real.rpow_pos_of_pos ha r).ne'
    field_simp
  rw [h5]
  exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ha.le _)

/-- `7^(-r) ≤ 0.05 * 2^(-r)` (`(2/7)^2.4 = 0.0494…`). -/
theorem sixLower_c7_two {r : ℝ} (hr : 12 / 5 ≤ r) :
    (7 : ℝ) ^ (-r) ≤ 1 / 20 * (2 : ℝ) ^ (-r) :=
  sixLower_rpow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr

/-- `7^(-r) ≤ 0.131 * 3^(-r)` (`(3/7)^2.4 = 0.1308…`). -/
theorem sixLower_c7_three {r : ℝ} (hr : 12 / 5 ≤ r) :
    (7 : ℝ) ^ (-r) ≤ 131 / 1000 * (3 : ℝ) ^ (-r) :=
  sixLower_rpow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr

/-- `7^(-r) ≤ 0.45 * 5^(-r)` (`(5/7)^2.4 = 0.4459…`). -/
theorem sixLower_c7_five {r : ℝ} (hr : 12 / 5 ≤ r) :
    (7 : ℝ) ^ (-r) ≤ 9 / 20 * (5 : ℝ) ^ (-r) :=
  sixLower_rpow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr

/-- `7^(-r) ≤ 0.262 * (2^(-r))^2` (`(4/7)^2.4 = 0.2610…`). -/
theorem sixLower_c7_four {r : ℝ} (hr : 12 / 5 ≤ r) :
    (7 : ℝ) ^ (-r) ≤ 131 / 500 * ((2 : ℝ) ^ (-r)) ^ 2 := by
  have h := sixLower_rpow_le (a := 4) (b := 7) (q := 131 / 500) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hr
  have h4 : (4 : ℝ) ^ (-r) = ((2 : ℝ) ^ (-r)) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]
  rwa [h4] at h

/-! ### Splitting off the primes `2`, `3`, `5`, `7` -/

/-- Every positive integer is `2^a * 3^b * 5^c * (7^d * m)` with `m` 7-rough (so that `7^d * m`
is 5-rough), and `σ*_{-r}` factors accordingly. -/
theorem sixLower_decomp (r : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ a b c d m : ℕ, Rough 5 (7 ^ d * m) ∧ Rough 7 m ∧
      unitarySigma (-r) (7 ^ d * m) = unitarySigma (-r) (7 ^ d) * unitarySigma (-r) m ∧
      unitarySigma (-r) n = unitarySigma (-r) (2 ^ a) * unitarySigma (-r) (3 ^ b) *
        unitarySigma (-r) (5 ^ c) * (unitarySigma (-r) (7 ^ d) * unitarySigma (-r) m) := by
  have hf := unitarySigma_isMul (-r)
  have h7p : Nat.Prime 7 := by norm_num
  obtain ⟨a, b, c, m₅, hm₅, hfn⟩ := zubLower_decomp r hn
  obtain ⟨d, m, h7, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm₅.1.ne' 7 (by norm_num)
  have hm : m ≠ 0 := by
    rintro rfl
    have h0 := hm₅.1
    simp at h0
  have hc7 : Nat.Coprime (7 ^ d) m :=
    Nat.Coprime.pow_left d ((Nat.Prime.coprime_iff_not_dvd h7p).mpr h7)
  have hfm := hf.map_mul _ _ hc7
  refine ⟨a, b, c, d, m, hm₅, ⟨Nat.pos_of_ne_zero hm, fun p hp hdvd => ?_⟩, hfm, ?_⟩
  · -- a prime factor of `m` is `> 5` and is neither `6` nor `7`
    have h5p : 5 < p := hm₅.2 p hp (Dvd.dvd.mul_left hdvd _)
    by_contra hle
    have hp67 : p = 6 ∨ p = 7 := by omega
    rcases hp67 with rfl | rfl
    · exact absurd hp (by norm_num)
    · exact h7 hdvd
  · rw [hfn, hfm]

/-! ### The inequalities between real numbers -/

/-- The numerical hypotheses on `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)`, `x = 7^(-r)`,
`T = tail f 5` and `T' = tail f 7`: the hypotheses of `ZubLower.lean` on `u`, `v`, `w`, `T` (in
particular, the prime `5` is mighty), bounds for `x`, and the last one says that the prime `7` is
mighty. -/
structure SixLowerHyp (u v w x T T' : ℝ) : Prop where
  h5 : ZubLowerHyp u v w T
  x0 : 0 < x
  x_le_u : x ≤ 1 / 20 * u
  x_le_v : x ≤ 131 / 1000 * v
  x_le_w : x ≤ 9 / 20 * w
  x_le_uu : x ≤ 131 / 500 * u ^ 2
  x_le_T : 1 + x ≤ T
  T1' : 1 ≤ T'
  hT' : (1 + x ^ 2) * T' < 1 + x

/-- `(1 + c²)(1 + x) ≤ (1 + c)(1 + x²)` when `x ≤ c/2` and `c ≤ 1/4` (roughly, this says that
`x + c² ≤ c`). -/
theorem sixLower_swap {c x : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 4) (hx : x ≤ 1 / 2 * c) :
    (1 + c ^ 2) * (1 + x) ≤ (1 + c) * (1 + x ^ 2) := by
  have hx1 : x ≤ 1 := by linarith
  have h2 : c * c ≤ c * (1 / 4) := mul_le_mul_of_nonneg_left hc hc0.le
  have h3 : c * c * x ≤ c * c * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
  nlinarith [mul_nonneg hc0.le (sq_nonneg x), sq_nonneg x]

/-- `(1 + c³)(1 + x) ≤ (1 + c²)(1 + x²)` when `x ≤ c²/2` and `c ≤ 1/4` (roughly, this says that
`x + c³ ≤ c²`). -/
theorem sixLower_swap3 {c x : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 4) (hx : x ≤ 1 / 2 * c ^ 2) :
    (1 + c ^ 3) * (1 + x) ≤ (1 + c ^ 2) * (1 + x ^ 2) := by
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le (by linarith)
  have hx1 : x ≤ 1 := by linarith
  have h2 : c ^ 2 * c ≤ c ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hc (by positivity)
  have h3 : c ^ 3 * x ≤ c ^ 3 * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg x), sq_nonneg x]

/-- (Q1): `(1 + w²)(1 + x) ≤ (1 + w)(1 + x²)`. -/
theorem sixLower_Q1 {u v w x T T' : ℝ} (h : SixLowerHyp u v w x T T') :
    (1 + w ^ 2) * (1 + x) ≤ (1 + w) * (1 + x ^ 2) :=
  sixLower_swap h.h5.w0 (by linarith [h.h5.w_le_u, h.h5.u_le])
    (by linarith [h.x_le_w, h.h5.w0])

/-- (Q2): `(1 + v²)(1 + x) ≤ (1 + v)(1 + x²)`. -/
theorem sixLower_Q2 {u v w x T T' : ℝ} (h : SixLowerHyp u v w x T T') :
    (1 + v ^ 2) * (1 + x) ≤ (1 + v) * (1 + x ^ 2) :=
  sixLower_swap h.h5.v0 (by linarith [h.h5.v_le, h.h5.u_le])
    (by linarith [h.x_le_v, h.h5.v0])

/-- (Q3): `(1 + u²)(1 + x) ≤ (1 + u)(1 + x²)`. -/
theorem sixLower_Q3 {u v w x T T' : ℝ} (h : SixLowerHyp u v w x T T') :
    (1 + u ^ 2) * (1 + x) ≤ (1 + u) * (1 + x ^ 2) :=
  sixLower_swap h.h5.u0 (by linarith [h.h5.u_le]) (by linarith [h.x_le_u, h.h5.u0])

/-- (Q4): `(1 + u³)(1 + x) ≤ (1 + u²)(1 + x²)`. -/
theorem sixLower_Q4 {u v w x T T' : ℝ} (h : SixLowerHyp u v w x T T') :
    (1 + u ^ 3) * (1 + x) ≤ (1 + u ^ 2) * (1 + x ^ 2) :=
  sixLower_swap3 h.h5.u0 (by linarith [h.h5.u_le]) (by linarith [h.x_le_uu, sq_nonneg u])

/-- The value `N = D * M` at the 5-rough part `7^d * m`, where `D` is the local factor at `7` and
`M` is the value at the 7-rough part: `N ≥ 1 + x` if `7 ∥ n`, and `N ≤ (1 + x²) T'` otherwise;
in all cases `1 ≤ N ≤ (1 + x) T'`. -/
theorem sixLower_rough {x T' D M : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hD : D = 1 + x ∨ (1 ≤ D ∧ D ≤ 1 + x ^ 2)) (hM : 1 ≤ M ∧ M ≤ T') :
    (1 + x ≤ D * M ∨ D * M ≤ (1 + x ^ 2) * T') ∧ 1 ≤ D * M ∧ D * M ≤ (1 + x) * T' := by
  obtain ⟨hM1, hM2⟩ := hM
  obtain ⟨hD1, hD2⟩ := zubLower_bounds hx0 hx1 hD
  refine ⟨?_, ?_, ?_⟩
  · rcases hD with rfl | ⟨-, hD2'⟩
    · left
      calc 1 + x = (1 + x) * 1 := by ring
        _ ≤ (1 + x) * M := mul_le_mul_of_nonneg_left hM1 (by linarith)
    · right
      exact mul_le_mul hD2' hM2 (by linarith) (by positivity)
  · calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ D * M := mul_le_mul hD1 hM1 zero_le_one (by linarith)
  · exact mul_le_mul hD2 hM2 (by linarith) (by linarith)

/-! ### The two new gaps

In the following two lemmas `A`, `B`, `C` are the local factors at `2`, `3`, `5` and `N` is the
value at the 5-rough part (see `sixLower_rough`). -/

/-- The gap `G_E` between `(1 + u)(1 + v)(1 + w)(1 + x²) T'` and `(1 + u)(1 + v)(1 + w)(1 + x)`. -/
theorem sixLower_gapE {u v w x T T' A B C N : ℝ} (h : SixLowerHyp u v w x T T')
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2))
    (hN : (1 + x ≤ N ∨ N ≤ (1 + x ^ 2) * T') ∧ 1 ≤ N ∧ N ≤ (1 + x) * T') :
    A * B * C * N ≤ (1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') ∨
      (1 + u) * (1 + v) * (1 + w) * (1 + x) ≤ A * B * C * N := by
  have h5 := h.h5
  have hu0 := h5.u0
  have hv0 := h5.v0
  have hw0 := h5.w0
  have hx0 := h.x0
  have hT1 := h.T1'
  have hu1 : u ≤ 1 := by linarith [h5.u_le]
  have hv1 : v ≤ 1 := by linarith [h5.v_le, h5.u_le]
  have hw1 : w ≤ 1 := by linarith [h5.w_le_u, h5.u_le]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hN', hN1, hN2⟩ := hN
  rcases zubLower_weaken hu0 hu1 hA with rfl | ⟨hA1, hA2⟩
  · rcases hB with rfl | ⟨-, hB2'⟩
    · rcases hC with rfl | ⟨-, hC2'⟩
      · rcases hN' with hN' | hN'
        · -- `2 ∥ n`, `3 ∥ n`, `5 ∥ n`, `7 ∥ n`
          right
          exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
            le_rfl le_rfl le_rfl hN'
        · -- `2 ∥ n`, `3 ∥ n`, `5 ∥ n`, not `7 ∥ n`
          left
          exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
            le_rfl le_rfl le_rfl hN'
      · -- `2 ∥ n`, `3 ∥ n`, not `5 ∥ n`: use (Q1)
        left
        calc (1 + u) * (1 + v) * C * N ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x) * T') :=
              zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
                le_rfl le_rfl hC2' hN2
          _ = (1 + w ^ 2) * (1 + x) * ((1 + u) * (1 + v) * T') := by ring
          _ ≤ (1 + w) * (1 + x ^ 2) * ((1 + u) * (1 + v) * T') :=
              mul_le_mul_of_nonneg_right (sixLower_Q1 h) (by positivity)
          _ = (1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') := by ring
    · -- `2 ∥ n`, not `3 ∥ n`: use (Q2)
      left
      calc (1 + u) * B * C * N ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * ((1 + x) * T') :=
            zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
              le_rfl hB2' hC2 hN2
        _ = (1 + v ^ 2) * (1 + x) * ((1 + u) * (1 + w) * T') := by ring
        _ ≤ (1 + v) * (1 + x ^ 2) * ((1 + u) * (1 + w) * T') :=
            mul_le_mul_of_nonneg_right (sixLower_Q2 h) (by positivity)
        _ = (1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') := by ring
  · -- not `2 ∥ n`: use (Q3)
    left
    calc A * B * C * N ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x) * T') :=
          zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith) hA2 hB2 hC2 hN2
      _ = (1 + u ^ 2) * (1 + x) * ((1 + v) * (1 + w) * T') := by ring
      _ ≤ (1 + u) * (1 + x ^ 2) * ((1 + v) * (1 + w) * T') :=
          mul_le_mul_of_nonneg_right (sixLower_Q3 h) (by positivity)
      _ = (1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') := by ring

/-- The gap `G_F` between `(1 + u²)(1 + v)(1 + w)(1 + x²) T'` and
`(1 + u²)(1 + v)(1 + w)(1 + x)`. -/
theorem sixLower_gapF {u v w x T T' A B C N : ℝ} (h : SixLowerHyp u v w x T T')
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2))
    (hN : (1 + x ≤ N ∨ N ≤ (1 + x ^ 2) * T') ∧ 1 ≤ N ∧ N ≤ (1 + x) * T') :
    A * B * C * N ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') ∨
      (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x) ≤ A * B * C * N := by
  have h5 := h.h5
  have hu0 := h5.u0
  have hv0 := h5.v0
  have hw0 := h5.w0
  have hx0 := h.x0
  have hT1 := h.T1'
  have hu1 : u ≤ 1 := by linarith [h5.u_le]
  have hv1 : v ≤ 1 := by linarith [h5.v_le, h5.u_le]
  have hw1 : w ≤ 1 := by linarith [h5.w_le_u, h5.u_le]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hN', hN1, hN2⟩ := hN
  have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  rcases hA with rfl | rfl | ⟨hA1, hA3⟩
  · -- `2 ∥ n`: the value is at least `1 + u`, which is above the gap `G_A`
    right
    have h1 : (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x) ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T :=
      zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
        le_rfl le_rfl le_rfl h.x_le_T
    have h2 : 1 + u ≤ (1 + u) * B * C * N := by
      calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
        _ ≤ (1 + u) * B * C * N :=
          zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl hB1 hC1 hN1
    linarith [zubLower_keyA h5]
  · -- `4 ∥ n`
    rcases hB with rfl | ⟨-, hB2'⟩
    · rcases hC with rfl | ⟨-, hC2'⟩
      · rcases hN' with hN' | hN'
        · -- `4 ∥ n`, `3 ∥ n`, `5 ∥ n`, `7 ∥ n`
          right
          exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
            le_rfl le_rfl le_rfl hN'
        · -- `4 ∥ n`, `3 ∥ n`, `5 ∥ n`, not `7 ∥ n`
          left
          exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
            le_rfl le_rfl le_rfl hN'
      · -- `4 ∥ n`, `3 ∥ n`, not `5 ∥ n`: use (Q1)
        left
        calc (1 + u ^ 2) * (1 + v) * C * N
            ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x) * T') :=
              zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
                le_rfl le_rfl hC2' hN2
          _ = (1 + w ^ 2) * (1 + x) * ((1 + u ^ 2) * (1 + v) * T') := by ring
          _ ≤ (1 + w) * (1 + x ^ 2) * ((1 + u ^ 2) * (1 + v) * T') :=
              mul_le_mul_of_nonneg_right (sixLower_Q1 h) (by positivity)
          _ = (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') := by ring
    · -- `4 ∥ n`, not `3 ∥ n`: use (Q2)
      left
      calc (1 + u ^ 2) * B * C * N ≤ (1 + u ^ 2) * (1 + v ^ 2) * (1 + w) * ((1 + x) * T') :=
            zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
              le_rfl hB2' hC2 hN2
        _ = (1 + v ^ 2) * (1 + x) * ((1 + u ^ 2) * (1 + w) * T') := by ring
        _ ≤ (1 + v) * (1 + x ^ 2) * ((1 + u ^ 2) * (1 + w) * T') :=
            mul_le_mul_of_nonneg_right (sixLower_Q2 h) (by positivity)
        _ = (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') := by ring
  · -- `n` odd or `8 ∣ n`: use (Q4)
    left
    calc A * B * C * N ≤ (1 + u ^ 3) * (1 + v) * (1 + w) * ((1 + x) * T') :=
          zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith) hA3 hB2 hC2 hN2
      _ = (1 + u ^ 3) * (1 + x) * ((1 + v) * (1 + w) * T') := by ring
      _ ≤ (1 + u ^ 2) * (1 + x ^ 2) * ((1 + v) * (1 + w) * T') :=
          mul_le_mul_of_nonneg_right (sixLower_Q4 h) (by positivity)
      _ = (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') := by ring

/-- The position of the two new gaps: `hi_D ≤ lo_F < hi_F ≤ lo_A` and `hi_C ≤ lo_E < hi_E`. -/
theorem sixLower_order {u v w x T T' : ℝ} (h : SixLowerHyp u v w x T T') :
    (1 + u ^ 2) * (1 + v) * (1 + w) ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') ∧
    (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') <
      (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x) ∧
    (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x) ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T ∧
    (1 + u) * (1 + v) * (1 + w) ≤ (1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') ∧
    (1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') <
      (1 + u) * (1 + v) * (1 + w) * (1 + x) := by
  have hu0 := h.h5.u0
  have hv0 := h.h5.v0
  have hw0 := h.h5.w0
  have hT1 := h.T1'
  have hT := h.hT'
  have h1 : 1 ≤ (1 + x ^ 2) * T' := by
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ T')]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_mul_of_one_le_right (by positivity) h1
  · exact mul_lt_mul_of_pos_left hT (by positivity)
  · exact mul_le_mul_of_nonneg_left h.x_le_T (by positivity)
  · exact le_mul_of_one_le_right (by positivity) h1
  · exact mul_lt_mul_of_pos_left hT (by positivity)

/-! ### Seven components -/

/-- Seven points of `K` separated by six points outside `K`: at least seven components. -/
theorem sixLower_seven_le_numComponents {K : Set ℝ}
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ g₁ g₂ g₃ g₄ g₅ g₆ : ℝ}
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hx₃ : x₃ ∈ K) (hx₄ : x₄ ∈ K) (hx₅ : x₅ ∈ K)
    (hx₆ : x₆ ∈ K)
    (hg₁ : g₁ ∉ K) (hg₂ : g₂ ∉ K) (hg₃ : g₃ ∉ K) (hg₄ : g₄ ∉ K) (hg₅ : g₅ ∉ K) (hg₆ : g₆ ∉ K)
    (h₁ : x₀ < g₁) (h₂ : g₁ < x₁) (h₃ : x₁ < g₂) (h₄ : g₂ < x₂) (h₅ : x₂ < g₃) (h₆ : g₃ < x₃)
    (h₇ : x₃ < g₄) (h₈ : g₄ < x₄) (h₉ : x₄ < g₅) (h₁₀ : g₅ < x₅) (h₁₁ : x₅ < g₆)
    (h₁₂ : g₆ < x₆) : 7 ≤ numComponents K := by
  have h := le_numComponents_of_separated (K := K) (n := 7) ![x₀, x₁, x₂, x₃, x₄, x₅, x₆] ?_ ?_
  · exact_mod_cast h
  · intro i
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hx₄
    · exact hx₅
    · exact hx₆
  · -- the point `x i` is separated from all later points by `g (i + 1)`
    intro i j hij
    fin_cases i
    · refine ⟨g₁, hg₁, h₁, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact h₂
      · exact show g₁ < x₂ by linarith
      · exact show g₁ < x₃ by linarith
      · exact show g₁ < x₄ by linarith
      · exact show g₁ < x₅ by linarith
      · exact show g₁ < x₆ by linarith
    · refine ⟨g₂, hg₂, h₃, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact h₄
      · exact show g₂ < x₃ by linarith
      · exact show g₂ < x₄ by linarith
      · exact show g₂ < x₅ by linarith
      · exact show g₂ < x₆ by linarith
    · refine ⟨g₃, hg₃, h₅, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact h₆
      · exact show g₃ < x₄ by linarith
      · exact show g₃ < x₅ by linarith
      · exact show g₃ < x₆ by linarith
    · refine ⟨g₄, hg₄, h₇, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact h₈
      · exact show g₄ < x₅ by linarith
      · exact show g₄ < x₆ by linarith
    · refine ⟨g₅, hg₅, h₉, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact h₁₀
      · exact show g₅ < x₆ by linarith
    · refine ⟨g₆, hg₆, h₁₁, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact h₁₂
    · exfalso
      fin_cases j <;> exact absurd hij (by decide)

/-- The abstract form of the lower bound: the seven values
`f 1 < f 60 < f 420 < f 2 < f 6 < f 30 < f 210` are separated by the midpoints of the six gaps
`G_D`, `G_F`, `G_A`, `G_B`, `G_C`, `G_E`. -/
theorem sixLower_final {f : ℕ → ℝ} {u v w x T T' : ℝ} (h : SixLowerHyp u v w x T T')
    (hf1 : f 1 = 1) (hf2 : f 2 = 1 + u) (hf6 : f 6 = (1 + u) * (1 + v))
    (hf30 : f 30 = (1 + u) * (1 + v) * (1 + w))
    (hf60 : f 60 = (1 + u ^ 2) * (1 + v) * (1 + w))
    (hf210 : f 210 = (1 + u) * (1 + v) * (1 + w) * (1 + x))
    (hf420 : f 420 = (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x))
    (key : ∀ n : ℕ, 0 < n → ∃ A B C D M : ℝ, f n = A * B * C * (D * M) ∧
      (A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3)) ∧
      (B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2)) ∧
      (C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) ∧
      (D = 1 + x ∨ (1 ≤ D ∧ D ≤ 1 + x ^ 2)) ∧ (1 ≤ M ∧ M ≤ T') ∧ D * M ≤ T) :
    7 ≤ numComponents (closure (posRange f)) := by
  have h5 := h.h5
  have hx1 : x ≤ 1 := by linarith [h.x_le_u, h5.u_le, h5.u0]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := zubLower_order h5
  obtain ⟨p1, p2, p3, p4, p5⟩ := sixLower_order h
  -- every value is `A * B * C * N`, where `N = D * M` is the value at the 5-rough part
  have key' : ∀ n : ℕ, 0 < n → ∃ A B C N : ℝ, f n = A * B * C * N ∧
      (A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3)) ∧
      (B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2)) ∧
      (C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) ∧ (1 ≤ N ∧ N ≤ T) ∧
      ((1 + x ≤ N ∨ N ≤ (1 + x ^ 2) * T') ∧ 1 ≤ N ∧ N ≤ (1 + x) * T') := by
    intro n hn
    obtain ⟨A, B, C, D, M, hfn, hA, hB, hC, hD, hM, hDM⟩ := key n hn
    have hN := sixLower_rough h.x0 hx1 hD hM
    exact ⟨A, B, C, D * M, hfn, hA, hB, hC, ⟨hN.2.1, hDM⟩, hN⟩
  have gD : ∀ n : ℕ, 0 < n → f n ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T ∨
      (1 + u ^ 2) * (1 + v) * (1 + w) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key' n hn
    rw [hfn]
    exact zubLower_gapD h5 hA hB hC hN
  have gF : ∀ n : ℕ, 0 < n →
      f n ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') ∨
      (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, -, hN⟩ := key' n hn
    rw [hfn]
    exact sixLower_gapF h hA hB hC hN
  have gA : ∀ n : ℕ, 0 < n → f n ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T ∨ 1 + u ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key' n hn
    rw [hfn]
    exact zubLower_gapA h5 hA hB hC hN
  have gB : ∀ n : ℕ, 0 < n → f n ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T ∨
      (1 + u) * (1 + v) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key' n hn
    rw [hfn]
    exact zubLower_gapB h5 hA hB hC hN
  have gC : ∀ n : ℕ, 0 < n → f n ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T ∨
      (1 + u) * (1 + v) * (1 + w) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key' n hn
    rw [hfn]
    exact zubLower_gapC h5 hA hB hC hN
  have gE : ∀ n : ℕ, 0 < n →
      f n ≤ (1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') ∨
      (1 + u) * (1 + v) * (1 + w) * (1 + x) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, -, hN⟩ := key' n hn
    rw [hfn]
    exact sixLower_gapE h hA hB hC hN
  refine sixLower_seven_le_numComponents
    (mem_closure_posRange (f := f) (n := 1) one_pos)
    (mem_closure_posRange (f := f) (n := 60) (by norm_num))
    (mem_closure_posRange (f := f) (n := 420) (by norm_num))
    (mem_closure_posRange (f := f) (n := 2) (by norm_num))
    (mem_closure_posRange (f := f) (n := 6) (by norm_num))
    (mem_closure_posRange (f := f) (n := 30) (by norm_num))
    (mem_closure_posRange (f := f) (n := 210) (by norm_num))
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T + (1 + u ^ 2) * (1 + v) * (1 + w)) / 2)
      ?_ ?_ gD)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') +
        (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x)) / 2) ?_ ?_ gF)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w) * T + (1 + u)) / 2) ?_ ?_ gA)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v ^ 2) * (1 + w) * T + (1 + u) * (1 + v)) / 2) ?_ ?_ gB)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v) * (1 + w ^ 2) * T + (1 + u) * (1 + v) * (1 + w)) / 2)
      ?_ ?_ gC)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') +
        (1 + u) * (1 + v) * (1 + w) * (1 + x)) / 2) ?_ ?_ gE)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals linarith

/-- For `r ≥ 12/5`, if the prime `7` is mighty then the closure of the range of `σ*_{-r}` has at
least seven connected components. -/
theorem usig_seven_le_numComponents {r : ℝ} (hr : 12 / 5 ≤ r)
    (h7 : (1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7 < 1 + (7 : ℝ) ^ (-r)) :
    7 ≤ numComponents (closure (posRange (unitarySigma (-r)))) := by
  have hr0 : 0 < r := by linarith
  have hr5 : 11 / 5 ≤ r := by linarith
  have hmul := unitarySigma_isMul (-r)
  have hb := usig_bdd (by linarith : 1 < r)
  have h7p : Nat.Prime 7 := by norm_num
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have e5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  have e7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  -- the seven values
  have hf1 : unitarySigma (-r) 1 = 1 := hmul.map_one
  have hf2 : unitarySigma (-r) 2 = 1 + (2 : ℝ) ^ (-r) := by
    rw [usig_prime r Nat.prime_two, e2]
  have hf3 : unitarySigma (-r) 3 = 1 + (3 : ℝ) ^ (-r) := by
    rw [usig_prime r Nat.prime_three, e3]
  have hf5 : unitarySigma (-r) 5 = 1 + (5 : ℝ) ^ (-r) := by
    rw [usig_prime r Nat.prime_five, e5]
  have hf7 : unitarySigma (-r) 7 = 1 + (7 : ℝ) ^ (-r) := by
    rw [usig_prime r h7p, e7]
  have hf4 : unitarySigma (-r) (2 ^ 2) = 1 + ((2 : ℝ) ^ (-r)) ^ 2 := by
    rw [usig_prime_pow r Nat.prime_two two_pos, e2]
  have hf6 : unitarySigma (-r) 6 = (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, hmul.map_mul 2 3 (by norm_num), hf2, hf3]
  have hf30 : unitarySigma (-r) 30 =
      (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, hmul.map_mul (2 * 3) 5 (by norm_num),
      hmul.map_mul 2 3 (by norm_num), hf2, hf3, hf5]
  have hf60 : unitarySigma (-r) 60 =
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) := by
    rw [show (60 : ℕ) = 2 ^ 2 * 3 * 5 by norm_num, hmul.map_mul (2 ^ 2 * 3) 5 (by norm_num),
      hmul.map_mul (2 ^ 2) 3 (by norm_num), hf4, hf3, hf5]
  have hf210 : unitarySigma (-r) 210 =
      (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) *
        (1 + (7 : ℝ) ^ (-r)) := by
    rw [show (210 : ℕ) = 30 * 7 by norm_num, hmul.map_mul 30 7 (by norm_num), hf30, hf7]
  have hf420 : unitarySigma (-r) 420 =
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) *
        (1 + (7 : ℝ) ^ (-r)) := by
    rw [show (420 : ℕ) = 60 * 7 by norm_num, hmul.map_mul 60 7 (by norm_num), hf60, hf7]
  -- `7` is 5-rough, hence `1 + 7^(-r) = f 7 ≤ T`
  have hr7 : Rough 5 7 := by
    refine ⟨by norm_num, fun p hp hdvd => ?_⟩
    have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp h7p).mp hdvd
    omega
  have hxT : 1 + (7 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 5 := by
    rw [← hf7]
    exact le_tail hb hr7
  -- the numerical hypotheses; the prime `5` is mighty because `r ≥ 7/3`
  have hyp5 : ZubLowerHyp ((2 : ℝ) ^ (-r)) ((3 : ℝ) ^ (-r)) ((5 : ℝ) ^ (-r))
      (tail (unitarySigma (-r)) 5) :=
    { u0 := Real.rpow_pos_of_pos (by norm_num) _
      u_le := zubLower_c2 hr5
      v0 := Real.rpow_pos_of_pos (by norm_num) _
      v_le := zubLower_c3 hr5
      w0 := Real.rpow_pos_of_pos (by norm_num) _
      w_le_u := zubLower_c5_two hr5
      w_le_v := zubLower_c5_three hr5
      w_le_uu := zubLower_c5_four hr5
      T1 := one_le_tail hmul hb 5
      hT := five_mighty (by linarith) }
  have hyp : SixLowerHyp ((2 : ℝ) ^ (-r)) ((3 : ℝ) ^ (-r)) ((5 : ℝ) ^ (-r)) ((7 : ℝ) ^ (-r))
      (tail (unitarySigma (-r)) 5) (tail (unitarySigma (-r)) 7) :=
    { h5 := hyp5
      x0 := Real.rpow_pos_of_pos (by norm_num) _
      x_le_u := sixLower_c7_two hr
      x_le_v := sixLower_c7_three hr
      x_le_w := sixLower_c7_five hr
      x_le_uu := sixLower_c7_four hr
      x_le_T := hxT
      T1' := one_le_tail hmul hb 7
      hT' := h7 }
  -- the factorization of an arbitrary value
  refine sixLower_final hyp hf1 hf2 hf6 hf30 hf60 hf210 hf420 fun n hn => ?_
  obtain ⟨a, b, c, d, m, hm5, hm7, hfm, hfn⟩ := sixLower_decomp r hn
  refine ⟨_, _, _, _, _, hfn, ?_, ?_, ?_, ?_, ⟨hmul.one_le m hm7.1, le_tail hb hm7⟩, ?_⟩
  · have h := zubLower_local hr0 Nat.prime_two a
    rwa [e2] at h
  · have h := zubLower_weaken (uc_pos r Nat.prime_three) (uc_lt_one hr0 Nat.prime_three).le
      (zubLower_local hr0 Nat.prime_three b)
    rwa [e3] at h
  · have h := zubLower_weaken (uc_pos r Nat.prime_five) (uc_lt_one hr0 Nat.prime_five).le
      (zubLower_local hr0 Nat.prime_five c)
    rwa [e5] at h
  · have h := zubLower_weaken (uc_pos r h7p) (uc_lt_one hr0 h7p).le
      (zubLower_local hr0 h7p d)
    rwa [e7] at h
  · rw [← hfm]
    exact le_tail hb hm5

end DivRanges
