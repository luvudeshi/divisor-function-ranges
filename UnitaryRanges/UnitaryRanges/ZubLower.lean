/-
The lower bound `N*(-r) ≥ 5` when the prime `5` is "mighty".

Let `r ≥ 11/5`, `f = σ*_{-r}`, `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)` and `T = tail f 5` (the
supremum of `f` over the numbers all of whose prime factors exceed `5`).  Every positive integer
is `n = 2^a * 3^b * 5^c * m` with `m` 5-rough, and `f n = A * B * C * M` where `A = f (2^a)` is
`1` (`a = 0`) or `1 + u^a` (`a ≥ 1`), similarly for `B = f (3^b)` and `C = f (5^c)`, and
`1 ≤ M = f m ≤ T`.  If `5` is mighty, i.e. `(1 + w²) T < 1 + w`, then none of the four intervals

* `G_D = ((1 + u²)(1 + v)(1 + w²) T, (1 + u²)(1 + v)(1 + w))`,
* `G_A = ((1 + u²)(1 + v)(1 + w) T, 1 + u)`,
* `G_B = ((1 + u)(1 + v²)(1 + w) T, (1 + u)(1 + v))`,
* `G_C = ((1 + u)(1 + v)(1 + w²) T, (1 + u)(1 + v)(1 + w))`

contains a value of `f`, and they separate the five values
`f 1 < f 60 < f 2 < f 6 < f 30`.  Hence the closure of the range of `f` has at least five
connected components.
-/
import UnitaryRanges.ZubBasic

namespace DivRanges

/-! ### Numerical bounds for `2^(-r)`, `3^(-r)`, `5^(-r)` when `r ≥ 11/5` -/

/-- For `0 < a ≤ b`, `r ≥ 11/5` and a constant `q ≥ 0` with `(a/b)^11 ≤ q^5` (that is,
`(a/b)^(11/5) ≤ q`) we have `b^(-r) ≤ q * a^(-r)`. -/
theorem zubLower_rpow_le {a b q r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 0 ≤ q)
    (h : (a / b) ^ 11 ≤ q ^ 5) (hr : 11 / 5 ≤ r) : b ^ (-r) ≤ q * a ^ (-r) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hx0 : 0 < a / b := div_pos ha hb
  have hx1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  have h0 : (0 : ℝ) ≤ (a / b) ^ ((11 : ℝ) / 5) := Real.rpow_nonneg hx0.le _
  have h1 : ((a / b) ^ ((11 : ℝ) / 5)) ^ (5 : ℕ) = (a / b) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
    norm_num
  have h2 : ((a / b) ^ ((11 : ℝ) / 5)) ^ (5 : ℕ) ≤ q ^ (5 : ℕ) := by rw [h1]; exact h
  have h3 : (a / b) ^ ((11 : ℝ) / 5) ≤ q := (pow_le_pow_iff_left₀ h0 hq (by norm_num)).mp h2
  have h4 : (a / b) ^ r ≤ q := (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hr).trans h3
  have h5 : b ^ (-r) = (a / b) ^ r * a ^ (-r) := by
    rw [Real.div_rpow ha.le hb.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
    have : a ^ r ≠ 0 := (Real.rpow_pos_of_pos ha r).ne'
    field_simp
  rw [h5]
  exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ha.le _)

/-- `2^(-r) ≤ 0.218` (`2^(-2.2) = 0.2176…`). -/
theorem zubLower_c2 {r : ℝ} (hr : 11 / 5 ≤ r) : (2 : ℝ) ^ (-r) ≤ 109 / 500 := by
  have h := zubLower_rpow_le (a := 1) (b := 2) (q := 109 / 500) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hr
  simpa using h

/-- `3^(-r) ≤ 0.41 * 2^(-r)` (`(2/3)^2.2 = 0.4098…`). -/
theorem zubLower_c3 {r : ℝ} (hr : 11 / 5 ≤ r) : (3 : ℝ) ^ (-r) ≤ 41 / 100 * (2 : ℝ) ^ (-r) :=
  zubLower_rpow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr

/-- `5^(-r) ≤ 0.134 * 2^(-r)` (`(2/5)^2.2 = 0.1332…`). -/
theorem zubLower_c5_two {r : ℝ} (hr : 11 / 5 ≤ r) :
    (5 : ℝ) ^ (-r) ≤ 67 / 500 * (2 : ℝ) ^ (-r) :=
  zubLower_rpow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr

/-- `5^(-r) ≤ 0.33 * 3^(-r)` (`(3/5)^2.2 = 0.3250…`). -/
theorem zubLower_c5_three {r : ℝ} (hr : 11 / 5 ≤ r) :
    (5 : ℝ) ^ (-r) ≤ 33 / 100 * (3 : ℝ) ^ (-r) :=
  zubLower_rpow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr

/-- `5^(-r) ≤ 0.62 * (2^(-r))^2` (`(4/5)^2.2 = 0.6120…`). -/
theorem zubLower_c5_four {r : ℝ} (hr : 11 / 5 ≤ r) :
    (5 : ℝ) ^ (-r) ≤ 31 / 50 * ((2 : ℝ) ^ (-r)) ^ 2 := by
  have h := zubLower_rpow_le (a := 4) (b := 5) (q := 31 / 50) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hr
  have h4 : (4 : ℝ) ^ (-r) = ((2 : ℝ) ^ (-r)) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]
  rwa [h4] at h

/-! ### Splitting off the primes `2`, `3`, `5` -/

/-- Every positive integer is `2^a * 3^b * 5^c * m` with `m` 5-rough, and `σ*_{-r}` factors
accordingly. -/
theorem zubLower_decomp (r : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ a b c m : ℕ, Rough 5 m ∧
      unitarySigma (-r) n = unitarySigma (-r) (2 ^ a) * unitarySigma (-r) (3 ^ b) *
        unitarySigma (-r) (5 ^ c) * unitarySigma (-r) m := by
  have hf := unitarySigma_isMul (-r)
  obtain ⟨a, n₁, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
  have hn₁ : n₁ ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨b, n₂, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₁ 3 (by norm_num)
  have hn₂ : n₂ ≠ 0 := by
    rintro rfl
    simp at hn₁
  obtain ⟨c, m, h5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₂ 5 (by norm_num)
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hn₂
  have h2m : ¬ 2 ∣ m := fun h => h2 (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)
  have h3m : ¬ 3 ∣ m := fun h => h3 (Dvd.dvd.mul_left h _)
  refine ⟨a, b, c, m, ⟨Nat.pos_of_ne_zero hm, fun p hp hdvd => ?_⟩, ?_⟩
  · -- a prime factor of `m` is none of `2`, `3`, `5`, hence it is `> 5`
    by_contra hle
    have hp5 : p ≤ 5 := by omega
    interval_cases p
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact h2m hdvd
    · exact h3m hdvd
    · exact absurd hp (by norm_num)
    · exact h5 hdvd
  · have hc2 : Nat.Coprime (2 ^ a) (3 ^ b * (5 ^ c * m)) :=
      Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
    have hc3 : Nat.Coprime (3 ^ b) (5 ^ c * m) :=
      Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
    have hc5 : Nat.Coprime (5 ^ c) m :=
      Nat.Coprime.pow_left c ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5)
    rw [hf.map_mul _ _ hc2, hf.map_mul _ _ hc3, hf.map_mul _ _ hc5]
    ring

/-- The possible local factors at a prime `p`, with `x = p^(-r)`: the factor is `1 + x`
(exponent `1`), or `1 + x²` (exponent `2`), or it lies in `[1, 1 + x³]` (exponent `0` or `≥ 3`). -/
theorem zubLower_local {r : ℝ} (hr : 0 < r) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    unitarySigma (-r) (p ^ e) = 1 + (p : ℝ) ^ (-r) ∨
      unitarySigma (-r) (p ^ e) = 1 + ((p : ℝ) ^ (-r)) ^ 2 ∨
      (1 ≤ unitarySigma (-r) (p ^ e) ∧
        unitarySigma (-r) (p ^ e) ≤ 1 + ((p : ℝ) ^ (-r)) ^ 3) := by
  have hc0 := uc_pos r hp
  have hc1 := uc_lt_one hr hp
  rcases Nat.lt_or_ge e 3 with he | he
  · interval_cases e
    · right; right
      rw [usig_pow_zero]
      exact ⟨le_refl _, by linarith [pow_pos hc0 3]⟩
    · left
      rw [usig_prime_pow r hp one_pos, pow_one]
    · right; left
      rw [usig_prime_pow r hp two_pos]
  · right; right
    rw [usig_prime_pow r hp (by omega)]
    have h1 : ((p : ℝ) ^ (-r)) ^ e ≤ ((p : ℝ) ^ (-r)) ^ 3 :=
      pow_le_pow_of_le_one hc0.le hc1.le he
    have h2 : 0 < ((p : ℝ) ^ (-r)) ^ e := pow_pos hc0 e
    exact ⟨by linarith, by linarith⟩

/-! ### The inequalities between real numbers -/

/-- The numerical hypotheses on `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)` and `T = tail f 5`
(the last one says that the prime `5` is mighty). -/
structure ZubLowerHyp (u v w T : ℝ) : Prop where
  u0 : 0 < u
  u_le : u ≤ 109 / 500
  v0 : 0 < v
  v_le : v ≤ 41 / 100 * u
  w0 : 0 < w
  w_le_u : w ≤ 67 / 500 * u
  w_le_v : w ≤ 33 / 100 * v
  w_le_uu : w ≤ 31 / 50 * u ^ 2
  T1 : 1 ≤ T
  hT : (1 + w ^ 2) * T < 1 + w

/-- Monotonicity of a product of four nonnegative factors. -/
theorem zubLower_mul4 {a b c d a' b' c' d' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d') :
    a * b * c * d ≤ a' * b' * c' * d' := by
  have ha' : 0 ≤ a' := ha.trans h1
  have hb' : 0 ≤ b' := hb.trans h2
  have hc' : 0 ≤ c' := hc.trans h3
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hb ha') h3 hc (mul_nonneg ha' hb')) h4 hd
    (mul_nonneg (mul_nonneg ha' hb') hc')

/-- (a): `(1 + u²)(1 + v)(1 + w) T < 1 + u`.  This follows from `(1 + w²) T < 1 + w` and the
polynomial inequality `(1 + u²)(1 + v)(1 + w)² ≤ 1 + u`. -/
theorem zubLower_keyA {u v w T : ℝ} (h : ZubLowerHyp u v w T) :
    (1 + u ^ 2) * (1 + v) * (1 + w) * T < 1 + u := by
  obtain ⟨hu0, hu, hv0, hv, hw0, hwu, hwv, hwuu, hT1, hT⟩ := h
  have hw2 : (1 + w) * (1 + w) ≤ 1 + 7 / 25 * u := by
    nlinarith [mul_le_mul hwu hwu hw0.le (by positivity : (0 : ℝ) ≤ 67 / 500 * u),
      mul_le_mul_of_nonneg_left hu hu0.le]
  have hvw : (1 + v) * ((1 + w) * (1 + w)) ≤ 1 + 18 / 25 * u := by
    have h1 : (1 + v) * ((1 + w) * (1 + w)) ≤ (1 + 41 / 100 * u) * (1 + 7 / 25 * u) :=
      mul_le_mul (by linarith) hw2 (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hu hu0.le]
  have hP : (1 + u ^ 2) * ((1 + v) * ((1 + w) * (1 + w))) ≤ 1 + u := by
    have h1 : (1 + u ^ 2) * ((1 + v) * ((1 + w) * (1 + w))) ≤
        (1 + u ^ 2) * (1 + 18 / 25 * u) :=
      mul_le_mul_of_nonneg_left hvw (by positivity)
    have h2 : u * u ≤ u * (109 / 500) := mul_le_mul_of_nonneg_left hu hu0.le
    have h3 : u * u * u ≤ u * (109 / 500) * (109 / 500) := by
      calc u * u * u ≤ u * (109 / 500) * u := mul_le_mul_of_nonneg_right h2 hu0.le
        _ ≤ u * (109 / 500) * (109 / 500) := mul_le_mul_of_nonneg_left hu (by positivity)
    nlinarith
  have hpos : 0 < (1 + u ^ 2) * (1 + v) * (1 + w) := by positivity
  have h1 : (1 + w ^ 2) * ((1 + u ^ 2) * (1 + v) * (1 + w) * T) < (1 + w ^ 2) * (1 + u) := by
    calc (1 + w ^ 2) * ((1 + u ^ 2) * (1 + v) * (1 + w) * T)
        = (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + w ^ 2) * T) := by ring
      _ < (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + w) := mul_lt_mul_of_pos_left hT hpos
      _ = (1 + u ^ 2) * ((1 + v) * ((1 + w) * (1 + w))) := by ring
      _ ≤ 1 + u := hP
      _ ≤ (1 + w ^ 2) * (1 + u) := by nlinarith [mul_nonneg (sq_nonneg w) hu0.le, sq_nonneg w]
  exact lt_of_mul_lt_mul_left h1 (by positivity)

/-- (b): `(1 + v²)(1 + w) T < 1 + v`.  This follows from `(1 + w²) T < 1 + w` and the
polynomial inequality `(1 + v²)(1 + w)² ≤ 1 + v`. -/
theorem zubLower_keyB {u v w T : ℝ} (h : ZubLowerHyp u v w T) :
    (1 + v ^ 2) * (1 + w) * T < 1 + v := by
  obtain ⟨hu0, hu, hv0, hv, hw0, hwu, hwv, hwuu, hT1, hT⟩ := h
  have hv1 : v ≤ 9 / 100 := by linarith
  have hw2 : (1 + w) * (1 + w) ≤ 1 + 17 / 25 * v := by
    nlinarith [mul_le_mul hwv hwv hw0.le (by positivity : (0 : ℝ) ≤ 33 / 100 * v),
      mul_le_mul_of_nonneg_left hv1 hv0.le]
  have hP : (1 + v ^ 2) * ((1 + w) * (1 + w)) ≤ 1 + v := by
    have h1 : (1 + v ^ 2) * ((1 + w) * (1 + w)) ≤ (1 + v ^ 2) * (1 + 17 / 25 * v) :=
      mul_le_mul_of_nonneg_left hw2 (by positivity)
    have h2 : v * v ≤ v * (9 / 100) := mul_le_mul_of_nonneg_left hv1 hv0.le
    have h3 : v * v * v ≤ v * (9 / 100) * (9 / 100) := by
      calc v * v * v ≤ v * (9 / 100) * v := mul_le_mul_of_nonneg_right h2 hv0.le
        _ ≤ v * (9 / 100) * (9 / 100) := mul_le_mul_of_nonneg_left hv1 (by positivity)
    nlinarith
  have hpos : 0 < (1 + v ^ 2) * (1 + w) := by positivity
  have h1 : (1 + w ^ 2) * ((1 + v ^ 2) * (1 + w) * T) < (1 + w ^ 2) * (1 + v) := by
    calc (1 + w ^ 2) * ((1 + v ^ 2) * (1 + w) * T)
        = (1 + v ^ 2) * (1 + w) * ((1 + w ^ 2) * T) := by ring
      _ < (1 + v ^ 2) * (1 + w) * (1 + w) := mul_lt_mul_of_pos_left hT hpos
      _ = (1 + v ^ 2) * ((1 + w) * (1 + w)) := by ring
      _ ≤ 1 + v := hP
      _ ≤ (1 + w ^ 2) * (1 + v) := by nlinarith [mul_nonneg (sq_nonneg w) hv0.le, sq_nonneg w]
  exact lt_of_mul_lt_mul_left h1 (by positivity)

/-- (E1): `(1 + v²)(1 + w) ≤ (1 + v)(1 + w²)`. -/
theorem zubLower_E1 {u v w T : ℝ} (h : ZubLowerHyp u v w T) :
    (1 + v ^ 2) * (1 + w) ≤ (1 + v) * (1 + w ^ 2) := by
  obtain ⟨hu0, hu, hv0, hv, hw0, hwu, hwv, hwuu, hT1, hT⟩ := h
  have hv1 : v ≤ 9 / 100 := by linarith
  have hw1 : w ≤ 1 := by linarith
  have h2 : v * v ≤ v * (9 / 100) := mul_le_mul_of_nonneg_left hv1 hv0.le
  have h3 : v * v * w ≤ v * v * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
  nlinarith [mul_nonneg hv0.le (sq_nonneg w), sq_nonneg w]

/-- (E3): `(1 + u³)(1 + w) ≤ (1 + u²)(1 + w²)`. -/
theorem zubLower_E3 {u v w T : ℝ} (h : ZubLowerHyp u v w T) :
    (1 + u ^ 3) * (1 + w) ≤ (1 + u ^ 2) * (1 + w ^ 2) := by
  obtain ⟨hu0, hu, hv0, hv, hw0, hwu, hwv, hwuu, hT1, hT⟩ := h
  have hw1 : w ≤ 3 / 100 := by linarith
  have h2 : u ^ 3 ≤ 109 / 500 * u ^ 2 := by
    have : u ^ 2 * u ≤ u ^ 2 * (109 / 500) := mul_le_mul_of_nonneg_left hu (by positivity)
    nlinarith
  have h3 : u ^ 3 * w ≤ u ^ 3 * (3 / 100) := mul_le_mul_of_nonneg_left hw1 (by positivity)
  nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg w), sq_nonneg w]

/-- A local factor which is not `1 + x` lies in `[1, 1 + x²]`. -/
theorem zubLower_weaken {x A : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hA : A = 1 + x ∨ A = 1 + x ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + x ^ 3)) :
    A = 1 + x ∨ (1 ≤ A ∧ A ≤ 1 + x ^ 2) := by
  rcases hA with h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨by rw [h]; nlinarith [sq_nonneg x], h.le⟩
  · refine Or.inr ⟨h1, h2.trans ?_⟩
    have : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
    linarith

/-- Every local factor lies in `[1, 1 + x]`. -/
theorem zubLower_bounds {x A : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hA : A = 1 + x ∨ (1 ≤ A ∧ A ≤ 1 + x ^ 2)) : 1 ≤ A ∧ A ≤ 1 + x := by
  rcases hA with h | ⟨h1, h2⟩
  · exact ⟨by linarith, h.le⟩
  · refine ⟨h1, h2.trans ?_⟩
    have : x ^ 2 ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
    linarith [pow_one x]

/-! ### The four gaps

In the following four lemmas `A`, `B`, `C` are the local factors at `2`, `3`, `5` and `M` is the
value at the 5-rough part. -/

/-- The gap `G_A` between `(1 + u²)(1 + v)(1 + w) T` and `1 + u`: the value is at least `1 + u`
if `2 ∥ n`, and at most `(1 + u²)(1 + v)(1 + w) T` otherwise. -/
theorem zubLower_gapA {u v w T A B C M : ℝ} (h : ZubLowerHyp u v w T)
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) (hM : 1 ≤ M ∧ M ≤ T) :
    A * B * C * M ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T ∨ 1 + u ≤ A * B * C * M := by
  have hu0 := h.u0
  have hv0 := h.v0
  have hw0 := h.w0
  have hu1 : u ≤ 1 := by linarith [h.u_le]
  have hv1 : v ≤ 1 := by linarith [h.v_le, h.u_le]
  have hw1 : w ≤ 1 := by linarith [h.w_le_u, h.u_le]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hM1, hM2⟩ := hM
  rcases zubLower_weaken hu0 hu1 hA with rfl | ⟨hA1, hA2⟩
  · right
    calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
      _ ≤ (1 + u) * B * C * M :=
        zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl hB1 hC1 hM1
  · left
    exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith) hA2 hB2 hC2 hM2

/-- The gap `G_B` between `(1 + u)(1 + v²)(1 + w) T` and `(1 + u)(1 + v)`. -/
theorem zubLower_gapB {u v w T A B C M : ℝ} (h : ZubLowerHyp u v w T)
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) (hM : 1 ≤ M ∧ M ≤ T) :
    A * B * C * M ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T ∨
      (1 + u) * (1 + v) ≤ A * B * C * M := by
  have hu0 := h.u0
  have hv0 := h.v0
  have hw0 := h.w0
  have hu1 : u ≤ 1 := by linarith [h.u_le]
  have hv1 : v ≤ 1 := by linarith [h.v_le, h.u_le]
  have hw1 : w ≤ 1 := by linarith [h.w_le_u, h.u_le]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hM1, hM2⟩ := hM
  rcases zubLower_weaken hu0 hu1 hA with rfl | ⟨hA1, hA2⟩
  · rcases hB with rfl | ⟨-, hB2'⟩
    · -- `2 ∥ n` and `3 ∥ n`
      right
      calc (1 + u) * (1 + v) = (1 + u) * (1 + v) * 1 * 1 := by ring
        _ ≤ (1 + u) * (1 + v) * C * M :=
          zubLower_mul4 (by linarith) (by linarith) zero_le_one zero_le_one le_rfl le_rfl hC1 hM1
    · -- `2 ∥ n`, not `3 ∥ n`
      left
      exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
        le_rfl hB2' hC2 hM2
  · -- not `2 ∥ n`: the value is below `1 + u`
    left
    have h1 : A * B * C * M ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T :=
      zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith) hA2 hB2 hC2 hM2
    have h2 : 1 + u ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T := by
      calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
        _ ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T :=
          zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl
            (by nlinarith [sq_nonneg v]) (by linarith) h.T1
    linarith [zubLower_keyA h]

/-- The gap `G_C` between `(1 + u)(1 + v)(1 + w²) T` and `(1 + u)(1 + v)(1 + w)`. -/
theorem zubLower_gapC {u v w T A B C M : ℝ} (h : ZubLowerHyp u v w T)
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) (hM : 1 ≤ M ∧ M ≤ T) :
    A * B * C * M ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T ∨
      (1 + u) * (1 + v) * (1 + w) ≤ A * B * C * M := by
  have hu0 := h.u0
  have hv0 := h.v0
  have hw0 := h.w0
  have hu1 : u ≤ 1 := by linarith [h.u_le]
  have hv1 : v ≤ 1 := by linarith [h.v_le, h.u_le]
  have hw1 : w ≤ 1 := by linarith [h.w_le_u, h.u_le]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hM1, hM2⟩ := hM
  rcases zubLower_weaken hu0 hu1 hA with rfl | ⟨hA1, hA2⟩
  · rcases hB with rfl | ⟨-, hB2'⟩
    · rcases hC with rfl | ⟨-, hC2'⟩
      · -- `2 ∥ n`, `3 ∥ n`, `5 ∥ n`
        right
        calc (1 + u) * (1 + v) * (1 + w) = (1 + u) * (1 + v) * (1 + w) * 1 := by ring
          _ ≤ (1 + u) * (1 + v) * (1 + w) * M :=
            zubLower_mul4 (by linarith) (by linarith) (by linarith) zero_le_one
              le_rfl le_rfl le_rfl hM1
      · -- `2 ∥ n`, `3 ∥ n`, not `5 ∥ n`
        left
        exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
          le_rfl le_rfl hC2' hM2
    · -- `2 ∥ n`, not `3 ∥ n`: the value is below `(1 + u)(1 + v)`
      left
      have h1 : (1 + u) * B * C * M ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T :=
        zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
          le_rfl hB2' hC2 hM2
      have h2 : (1 + u) * (1 + v ^ 2) * (1 + w) * T ≤ (1 + u) * (1 + v) := by
        calc (1 + u) * (1 + v ^ 2) * (1 + w) * T
            = (1 + u) * ((1 + v ^ 2) * (1 + w) * T) := by ring
          _ ≤ (1 + u) * (1 + v) :=
            mul_le_mul_of_nonneg_left (zubLower_keyB h).le (by linarith)
      have h3 : (1 + u) * (1 + v) ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T := by
        calc (1 + u) * (1 + v) = (1 + u) * (1 + v) * 1 * 1 := by ring
          _ ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T :=
            zubLower_mul4 (by linarith) (by linarith) zero_le_one zero_le_one le_rfl le_rfl
              (by nlinarith [sq_nonneg w]) h.T1
      linarith
  · -- not `2 ∥ n`: the value is below `1 + u`
    left
    have h1 : A * B * C * M ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T :=
      zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith) hA2 hB2 hC2 hM2
    have h2 : 1 + u ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T := by
      calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
        _ ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T :=
          zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl
            (by linarith) (by nlinarith [sq_nonneg w]) h.T1
    linarith [zubLower_keyA h]

/-- The gap `G_D` between `(1 + u²)(1 + v)(1 + w²) T` and `(1 + u²)(1 + v)(1 + w)`. -/
theorem zubLower_gapD {u v w T A B C M : ℝ} (h : ZubLowerHyp u v w T)
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) (hM : 1 ≤ M ∧ M ≤ T) :
    A * B * C * M ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T ∨
      (1 + u ^ 2) * (1 + v) * (1 + w) ≤ A * B * C * M := by
  have hu0 := h.u0
  have hv0 := h.v0
  have hw0 := h.w0
  have hT1 := h.T1
  have hu1 : u ≤ 1 := by linarith [h.u_le]
  have hv1 : v ≤ 1 := by linarith [h.v_le, h.u_le]
  have hw1 : w ≤ 1 := by linarith [h.w_le_u, h.u_le]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hM1, hM2⟩ := hM
  have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  rcases hA with rfl | rfl | ⟨hA1, hA3⟩
  · -- `2 ∥ n`: the value is at least `1 + u`, which is above the gap
    right
    have h1 : (1 + u ^ 2) * (1 + v) * (1 + w) * 1 ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T :=
      zubLower_mul4 (by linarith) (by linarith) (by linarith) zero_le_one
        le_rfl le_rfl le_rfl hT1
    have h2 : 1 + u ≤ (1 + u) * B * C * M := by
      calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
        _ ≤ (1 + u) * B * C * M :=
          zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl hB1 hC1 hM1
    linarith [zubLower_keyA h]
  · -- `4 ∥ n`
    rcases hB with rfl | ⟨-, hB2'⟩
    · rcases hC with rfl | ⟨-, hC2'⟩
      · -- `4 ∥ n`, `3 ∥ n`, `5 ∥ n`
        right
        calc (1 + u ^ 2) * (1 + v) * (1 + w) = (1 + u ^ 2) * (1 + v) * (1 + w) * 1 := by ring
          _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * M :=
            zubLower_mul4 (by linarith) (by linarith) (by linarith) zero_le_one
              le_rfl le_rfl le_rfl hM1
      · -- `4 ∥ n`, `3 ∥ n`, not `5 ∥ n`
        left
        exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
          le_rfl le_rfl hC2' hM2
    · -- `4 ∥ n`, not `3 ∥ n`: use (E1)
      left
      calc (1 + u ^ 2) * B * C * M ≤ (1 + u ^ 2) * (1 + v ^ 2) * (1 + w) * T :=
            zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
              le_rfl hB2' hC2 hM2
        _ = (1 + v ^ 2) * (1 + w) * ((1 + u ^ 2) * T) := by ring
        _ ≤ (1 + v) * (1 + w ^ 2) * ((1 + u ^ 2) * T) :=
            mul_le_mul_of_nonneg_right (zubLower_E1 h) (by positivity)
        _ = (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T := by ring
  · -- `n` odd or `8 ∣ n`: use (E3)
    left
    calc A * B * C * M ≤ (1 + u ^ 3) * (1 + v) * (1 + w) * T :=
          zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith) hA3 hB2 hC2 hM2
      _ = (1 + u ^ 3) * (1 + w) * ((1 + v) * T) := by ring
      _ ≤ (1 + u ^ 2) * (1 + w ^ 2) * ((1 + v) * T) :=
          mul_le_mul_of_nonneg_right (zubLower_E3 h) (by positivity)
      _ = (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T := by ring

/-- The order of the endpoints of the four gaps:
`1 ≤ lo_D < hi_D ≤ lo_A < hi_A ≤ lo_B < hi_B ≤ lo_C < hi_C`. -/
theorem zubLower_order {u v w T : ℝ} (h : ZubLowerHyp u v w T) :
    1 ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T ∧
    (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T < (1 + u ^ 2) * (1 + v) * (1 + w) ∧
    (1 + u ^ 2) * (1 + v) * (1 + w) ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T ∧
    (1 + u ^ 2) * (1 + v) * (1 + w) * T < 1 + u ∧
    1 + u ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T ∧
    (1 + u) * (1 + v ^ 2) * (1 + w) * T < (1 + u) * (1 + v) ∧
    (1 + u) * (1 + v) ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T ∧
    (1 + u) * (1 + v) * (1 + w ^ 2) * T < (1 + u) * (1 + v) * (1 + w) := by
  have hu0 := h.u0
  have hv0 := h.v0
  have hw0 := h.w0
  have hT1 := h.T1
  have hT := h.hT
  have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  have hv2 : (0 : ℝ) ≤ v ^ 2 := sq_nonneg v
  have hw2 : (0 : ℝ) ≤ w ^ 2 := sq_nonneg w
  refine ⟨?_, ?_, ?_, zubLower_keyA h, ?_, ?_, ?_, ?_⟩
  · calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T :=
        zubLower_mul4 zero_le_one zero_le_one zero_le_one zero_le_one
          (by linarith) (by linarith) (by linarith) hT1
  · calc (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T
        = (1 + u ^ 2) * (1 + v) * ((1 + w ^ 2) * T) := by ring
      _ < (1 + u ^ 2) * (1 + v) * (1 + w) := mul_lt_mul_of_pos_left hT (by positivity)
  · calc (1 + u ^ 2) * (1 + v) * (1 + w) = (1 + u ^ 2) * (1 + v) * (1 + w) * 1 := by ring
      _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T :=
        zubLower_mul4 (by linarith) (by linarith) (by linarith) zero_le_one
          le_rfl le_rfl le_rfl hT1
  · calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
      _ ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T :=
        zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl
          (by linarith) (by linarith) hT1
  · calc (1 + u) * (1 + v ^ 2) * (1 + w) * T
        = (1 + u) * ((1 + v ^ 2) * (1 + w) * T) := by ring
      _ < (1 + u) * (1 + v) := mul_lt_mul_of_pos_left (zubLower_keyB h) (by positivity)
  · calc (1 + u) * (1 + v) = (1 + u) * (1 + v) * 1 * 1 := by ring
      _ ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T :=
        zubLower_mul4 (by linarith) (by linarith) zero_le_one zero_le_one le_rfl le_rfl
          (by linarith) hT1
  · calc (1 + u) * (1 + v) * (1 + w ^ 2) * T
        = (1 + u) * (1 + v) * ((1 + w ^ 2) * T) := by ring
      _ < (1 + u) * (1 + v) * (1 + w) := mul_lt_mul_of_pos_left hT (by positivity)

/-! ### Five components -/

/-- The abstract form of the lower bound: the five values `f 1 < f 60 < f 2 < f 6 < f 30` are
separated by the midpoints of the four gaps. -/
theorem zubLower_final {f : ℕ → ℝ} {u v w T : ℝ} (h : ZubLowerHyp u v w T)
    (hf1 : f 1 = 1) (hf2 : f 2 = 1 + u) (hf6 : f 6 = (1 + u) * (1 + v))
    (hf30 : f 30 = (1 + u) * (1 + v) * (1 + w))
    (hf60 : f 60 = (1 + u ^ 2) * (1 + v) * (1 + w))
    (key : ∀ n : ℕ, 0 < n → ∃ A B C M : ℝ, f n = A * B * C * M ∧
      (A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3)) ∧
      (B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2)) ∧
      (C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) ∧ (1 ≤ M ∧ M ≤ T)) :
    5 ≤ numComponents (closure (posRange f)) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := zubLower_order h
  have gD : ∀ n : ℕ, 0 < n → f n ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T ∨
      (1 + u ^ 2) * (1 + v) * (1 + w) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, M, hfn, hA, hB, hC, hM⟩ := key n hn
    rw [hfn]
    exact zubLower_gapD h hA hB hC hM
  have gA : ∀ n : ℕ, 0 < n → f n ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T ∨ 1 + u ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, M, hfn, hA, hB, hC, hM⟩ := key n hn
    rw [hfn]
    exact zubLower_gapA h hA hB hC hM
  have gB : ∀ n : ℕ, 0 < n → f n ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T ∨
      (1 + u) * (1 + v) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, M, hfn, hA, hB, hC, hM⟩ := key n hn
    rw [hfn]
    exact zubLower_gapB h hA hB hC hM
  have gC : ∀ n : ℕ, 0 < n → f n ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T ∨
      (1 + u) * (1 + v) * (1 + w) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, M, hfn, hA, hB, hC, hM⟩ := key n hn
    rw [hfn]
    exact zubLower_gapC h hA hB hC hM
  refine five_le_numComponents
    (mem_closure_posRange (f := f) (n := 1) one_pos)
    (mem_closure_posRange (f := f) (n := 60) (by norm_num))
    (mem_closure_posRange (f := f) (n := 2) (by norm_num))
    (mem_closure_posRange (f := f) (n := 6) (by norm_num))
    (mem_closure_posRange (f := f) (n := 30) (by norm_num))
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T + (1 + u ^ 2) * (1 + v) * (1 + w)) / 2)
      ?_ ?_ gD)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w) * T + (1 + u)) / 2) ?_ ?_ gA)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v ^ 2) * (1 + w) * T + (1 + u) * (1 + v)) / 2) ?_ ?_ gB)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v) * (1 + w ^ 2) * T + (1 + u) * (1 + v) * (1 + w)) / 2)
      ?_ ?_ gC)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals linarith

/-- For `r ≥ 11/5`, if the prime `5` is mighty then the closure of the range of `σ*_{-r}` has at
least five connected components. -/
theorem usig_five_le_numComponents {r : ℝ} (hr : 11 / 5 ≤ r)
    (h5 : (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 < 1 + (5 : ℝ) ^ (-r)) :
    5 ≤ numComponents (closure (posRange (unitarySigma (-r)))) := by
  have hr0 : 0 < r := by linarith
  have hmul := unitarySigma_isMul (-r)
  have hb := usig_bdd (by linarith : 1 < r)
  have hyp : ZubLowerHyp ((2 : ℝ) ^ (-r)) ((3 : ℝ) ^ (-r)) ((5 : ℝ) ^ (-r))
      (tail (unitarySigma (-r)) 5) :=
    { u0 := Real.rpow_pos_of_pos (by norm_num) _
      u_le := zubLower_c2 hr
      v0 := Real.rpow_pos_of_pos (by norm_num) _
      v_le := zubLower_c3 hr
      w0 := Real.rpow_pos_of_pos (by norm_num) _
      w_le_u := zubLower_c5_two hr
      w_le_v := zubLower_c5_three hr
      w_le_uu := zubLower_c5_four hr
      T1 := one_le_tail hmul hb 5
      hT := h5 }
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have e5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  -- the five values
  have hf1 : unitarySigma (-r) 1 = 1 := hmul.map_one
  have hf2 : unitarySigma (-r) 2 = 1 + (2 : ℝ) ^ (-r) := by
    rw [usig_prime r Nat.prime_two, e2]
  have hf3 : unitarySigma (-r) 3 = 1 + (3 : ℝ) ^ (-r) := by
    rw [usig_prime r Nat.prime_three, e3]
  have hf5 : unitarySigma (-r) 5 = 1 + (5 : ℝ) ^ (-r) := by
    rw [usig_prime r Nat.prime_five, e5]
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
  -- the factorization of an arbitrary value
  refine zubLower_final hyp hf1 hf2 hf6 hf30 hf60 fun n hn => ?_
  obtain ⟨a, b, c, m, hm, hfn⟩ := zubLower_decomp r hn
  refine ⟨_, _, _, _, hfn, ?_, ?_, ?_, hmul.one_le m hm.1, le_tail hb hm⟩
  · have h := zubLower_local hr0 Nat.prime_two a
    rwa [e2] at h
  · have h := zubLower_weaken (uc_pos r Nat.prime_three) (uc_lt_one hr0 Nat.prime_three).le
      (zubLower_local hr0 Nat.prime_three b)
    rwa [e3] at h
  · have h := zubLower_weaken (uc_pos r Nat.prime_five) (uc_lt_one hr0 Nat.prime_five).le
      (zubLower_local hr0 Nat.prime_five c)
    rwa [e5] at h

end DivRanges
