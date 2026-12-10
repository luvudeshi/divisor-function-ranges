/-
General tools for the proof that `10` is a unitary Zubrilina number.

* Comparison of `x^(-r)` for two exponents: for `0 < m ≤ x`, the quotient `(m/x)^r` is a
  decreasing function of `r`.  Hence an inequality between `m^(-r)` and `x^(-r)` at a rational
  exponent `a/b` (certified by an inequality between integer powers) extends to all `r ≤ a/b`,
  resp. to all `r ≥ a/b`.
* Bounds for the tails of `σ*_{-r}` from a certified table of the primes in `(P, X]` at the
  exponent `a/b`: a lower bound for `r ≤ a/b` and an upper bound for `r ≥ a/b`.
* The identity `T_5 = (1 + 7^(-r)) T_7`.
-/
import UnitaryRanges.ZubSixMighty

namespace DivRanges

open Set

/-! ### Comparison of two exponents -/

/-- `x^(-r) = m^(-r) * (m/x)^r`. -/
theorem ten_rpow_neg_eq {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (r : ℝ) :
    x ^ (-r) = m ^ (-r) * (m / x) ^ r := by
  have hmr : (0 : ℝ) < m ^ r := Real.rpow_pos_of_pos hm r
  have hxr : (0 : ℝ) < x ^ r := Real.rpow_pos_of_pos hx r
  rw [Real.div_rpow hm.le hx.le, Real.rpow_neg hm.le, Real.rpow_neg hx.le]
  field_simp

/-- `(m/x)^s = m^s * x^(-s)`. -/
theorem ten_div_rpow_eq {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (s : ℝ) :
    (m / x) ^ s = m ^ s * x ^ (-s) := by
  rw [Real.div_rpow hm.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]

/-- For `0 < m ≤ x` and `s ≤ r`: `x^(-r) ≤ m^(-r) * (m^s * x^(-s))`. -/
theorem ten_rpow_le {m x r s : ℝ} (hm : 0 < m) (hmx : m ≤ x) (hsr : s ≤ r) :
    x ^ (-r) ≤ m ^ (-r) * (m ^ s * x ^ (-s)) := by
  have hx : 0 < x := lt_of_lt_of_le hm hmx
  have hbase0 : 0 < m / x := div_pos hm hx
  have hbase1 : m / x ≤ 1 := (div_le_one hx).mpr hmx
  have h1 : (m / x) ^ r ≤ (m / x) ^ s := Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hsr
  calc x ^ (-r) = m ^ (-r) * (m / x) ^ r := ten_rpow_neg_eq hm hx r
    _ ≤ m ^ (-r) * (m / x) ^ s := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hm.le _)
    _ = m ^ (-r) * (m ^ s * x ^ (-s)) := by rw [ten_div_rpow_eq hm hx s]

/-- For `0 < m ≤ x` and `r ≤ s`: `m^(-r) * (m^s * x^(-s)) ≤ x^(-r)`. -/
theorem ten_rpow_ge {m x r s : ℝ} (hm : 0 < m) (hmx : m ≤ x) (hrs : r ≤ s) :
    m ^ (-r) * (m ^ s * x ^ (-s)) ≤ x ^ (-r) := by
  have hx : 0 < x := lt_of_lt_of_le hm hmx
  have hbase0 : 0 < m / x := div_pos hm hx
  have hbase1 : m / x ≤ 1 := (div_le_one hx).mpr hmx
  have h1 : (m / x) ^ s ≤ (m / x) ^ r := Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hrs
  calc m ^ (-r) * (m ^ s * x ^ (-s)) = m ^ (-r) * (m / x) ^ s := by
        rw [ten_div_rpow_eq hm hx s]
    _ ≤ m ^ (-r) * (m / x) ^ r := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hm.le _)
    _ = x ^ (-r) := (ten_rpow_neg_eq hm hx r).symm

/-! ### Rational bounds for powers with a rational exponent -/

/-- `(m^(a/b))^b = m^a`. -/
theorem ten_rpow_div_pow {a b : ℕ} (hb : 0 < b) {m : ℝ} (hm : 0 < m) :
    (m ^ ((a : ℝ) / b)) ^ b = m ^ a := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : (a : ℝ) / b * (b : ℝ) = (a : ℝ) := by field_simp
  rw [← Real.rpow_natCast (m ^ ((a : ℝ) / b)) b, ← Real.rpow_mul hm.le, e, Real.rpow_natCast]

/-- `c ≤ m^(a/b)` if `c^b ≤ m^a`. -/
theorem ten_le_rpow_div {a b : ℕ} (hb : 0 < b) {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c)
    (h : c ^ b ≤ m ^ a) : c ≤ m ^ ((a : ℝ) / b) := by
  have h0 : (0 : ℝ) ≤ m ^ ((a : ℝ) / b) := Real.rpow_nonneg hm.le _
  have h2 : c ^ b ≤ (m ^ ((a : ℝ) / b)) ^ b := by
    rw [ten_rpow_div_pow hb hm]
    exact h
  exact (pow_le_pow_iff_left₀ hc h0 hb.ne').mp h2

/-- `m^(a/b) ≤ C` if `m^a ≤ C^b`. -/
theorem ten_rpow_div_le {a b : ℕ} (hb : 0 < b) {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (h : m ^ a ≤ C ^ b) : m ^ ((a : ℝ) / b) ≤ C := by
  have h0 : (0 : ℝ) ≤ m ^ ((a : ℝ) / b) := Real.rpow_nonneg hm.le _
  have h2 : (m ^ ((a : ℝ) / b)) ^ b ≤ C ^ b := by
    rw [ten_rpow_div_pow hb hm]
    exact h
  exact (pow_le_pow_iff_left₀ h0 hC hb.ne').mp h2

/-- If `ℓ^b * m^a ≤ m₀^a` (that is, `ℓ ≤ (m₀/m)^(a/b)`), `0 < m₀ ≤ m` and `r ≤ a/b`, then
`ℓ * m₀^(-r) ≤ m^(-r)`. -/
theorem ten_ratio_ge {a b : ℕ} (hb : 0 < b) {r : ℝ} (hr : r ≤ (a : ℝ) / b) {m₀ m ℓ : ℝ}
    (h0 : 0 < m₀) (hm : m₀ ≤ m) (hℓ : 0 ≤ ℓ) (h : ℓ ^ b * m ^ a ≤ m₀ ^ a) :
    ℓ * m₀ ^ (-r) ≤ m ^ (-r) := by
  have hm0 : 0 < m := lt_of_lt_of_le h0 hm
  have hx0 : 0 < m₀ / m := div_pos h0 hm0
  have hx1 : m₀ / m ≤ 1 := (div_le_one hm0).mpr hm
  have h1 : ℓ ≤ (m₀ / m) ^ ((a : ℝ) / b) := by
    refine ten_le_rpow_div hb hx0 hℓ ?_
    rw [div_pow, le_div_iff₀ (pow_pos hm0 a)]
    exact h
  have h2 : (m₀ / m) ^ ((a : ℝ) / b) ≤ (m₀ / m) ^ r :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hr
  calc ℓ * m₀ ^ (-r) = m₀ ^ (-r) * ℓ := mul_comm _ _
    _ ≤ m₀ ^ (-r) * (m₀ / m) ^ r :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg h0.le _)
    _ = m ^ (-r) := (ten_rpow_neg_eq h0 hm0 r).symm

/-- If `m₀^a ≤ q^b * m^a` (that is, `(m₀/m)^(a/b) ≤ q`), `0 < m₀ ≤ m` and `a/b ≤ r`, then
`m^(-r) ≤ q * m₀^(-r)`. -/
theorem ten_ratio_le {a b : ℕ} (hb : 0 < b) {r : ℝ} (hr : (a : ℝ) / b ≤ r) {m₀ m q : ℝ}
    (h0 : 0 < m₀) (hm : m₀ ≤ m) (hq : 0 ≤ q) (h : m₀ ^ a ≤ q ^ b * m ^ a) :
    m ^ (-r) ≤ q * m₀ ^ (-r) := by
  have hm0 : 0 < m := lt_of_lt_of_le h0 hm
  have hx0 : 0 < m₀ / m := div_pos h0 hm0
  have hx1 : m₀ / m ≤ 1 := (div_le_one hm0).mpr hm
  have h1 : (m₀ / m) ^ ((a : ℝ) / b) ≤ q := by
    refine ten_rpow_div_le hb hx0 hq ?_
    rw [div_pow, div_le_iff₀ (pow_pos hm0 a)]
    exact h
  have h2 : (m₀ / m) ^ r ≤ (m₀ / m) ^ ((a : ℝ) / b) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hr
  calc m ^ (-r) = m₀ ^ (-r) * (m₀ / m) ^ r := ten_rpow_neg_eq h0 hm0 r
    _ ≤ m₀ ^ (-r) * q :=
        mul_le_mul_of_nonneg_left (h2.trans h1) (Real.rpow_nonneg h0.le _)
    _ = q * m₀ ^ (-r) := mul_comm _ _

/-- If `1 ≤ q^b * m^a` (that is, `m^(-a/b) ≤ q`), `1 ≤ m` and `a/b ≤ r`, then `m^(-r) ≤ q`. -/
theorem ten_rpow_neg_le {a b : ℕ} (hb : 0 < b) {r : ℝ} (hr : (a : ℝ) / b ≤ r) {m q : ℝ}
    (hm : 1 ≤ m) (hq : 0 ≤ q) (h : 1 ≤ q ^ b * m ^ a) : m ^ (-r) ≤ q := by
  have h1 := ten_ratio_le hb hr (m₀ := 1) (m := m) (q := q) one_pos hm hq (by simpa using h)
  simpa using h1

/-- If `ℓ^b * m^a ≤ 1` (that is, `ℓ ≤ m^(-a/b)`), `1 ≤ m` and `r ≤ a/b`, then `ℓ ≤ m^(-r)`. -/
theorem ten_le_rpow_neg {a b : ℕ} (hb : 0 < b) {r : ℝ} (hr : r ≤ (a : ℝ) / b) {m ℓ : ℝ}
    (hm : 1 ≤ m) (hℓ : 0 ≤ ℓ) (h : ℓ ^ b * m ^ a ≤ 1) : ℓ ≤ m ^ (-r) := by
  have h1 := ten_ratio_ge hb hr (m₀ := 1) (m := m) (ℓ := ℓ) one_pos hm hℓ (by simpa using h)
  simpa using h1

/-- `x^(-a/b) ≤ c / x^2` for `x ≥ X`, provided `2 b ≤ a` and `1 ≤ c^b * X^(a - 2 b)`. -/
theorem ten_rpow_le_inv_sq {a b : ℕ} (hb : 0 < b) (hab : 2 * b ≤ a) {c X : ℝ} (hc : 0 ≤ c)
    (hX : 0 < X) (h : 1 ≤ c ^ b * X ^ (a - 2 * b)) {x : ℝ} (hx : X ≤ x) :
    x ^ (-((a : ℝ) / b)) ≤ c * (x ^ 2)⁻¹ := by
  have hx0 : 0 < x := lt_of_lt_of_le hX hx
  have h0 : 0 ≤ x ^ (-((a : ℝ) / b)) := Real.rpow_nonneg hx0.le _
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  -- compare the `b`-th powers
  have h1 : (x ^ (-((a : ℝ) / b))) ^ b = (x ^ a)⁻¹ := by
    have e : -((a : ℝ) / b) * (b : ℝ) = -(a : ℝ) := by field_simp
    rw [← Real.rpow_natCast (x ^ (-((a : ℝ) / b))) b, ← Real.rpow_mul hx0.le, e,
      Real.rpow_neg hx0.le, Real.rpow_natCast]
  have h2 : (x ^ (-((a : ℝ) / b))) ^ b ≤ (c * (x ^ 2)⁻¹) ^ b := by
    have h3 : (1 : ℝ) ≤ c ^ b * x ^ (a - 2 * b) :=
      h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hx _) (pow_nonneg hc b))
    have e : (c * (x ^ 2)⁻¹) ^ b = (c ^ b * x ^ (a - 2 * b)) * (x ^ a)⁻¹ := by
      have ea : x ^ a = x ^ (a - 2 * b) * (x ^ 2) ^ b := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have hx9 : x ^ (a - 2 * b) ≠ 0 := (pow_pos hx0 _).ne'
      rw [ea, mul_pow, inv_pow, mul_inv, mul_assoc, mul_inv_cancel_left₀ hx9]
    rw [h1, e]
    exact le_mul_of_one_le_left (inv_nonneg.mpr (pow_nonneg hx0.le a)) h3
  exact (pow_le_pow_iff_left₀ h0 (mul_nonneg hc (inv_nonneg.mpr (sq_nonneg x))) hb.ne').mp h2

/-! ### Bounds for the tail from a certified table of primes -/

/-- A lower bound for the tail from a certified table at the exponent `a/b`: for `1 < r ≤ a/b`
and a real number `0 < m ≤ P + 1`, we have `1 + m^(-r) * (m^(a/b) * (∑ L) / S) ≤ T_P`, where the
sum is over the entries `(q, L)` of the table. -/
theorem ten_tail_ge_of_table {a b S P X bd : ℕ} {tbl : List (ℕ × ℕ)} (hb : 0 < b) (hS : 0 < S)
    (htbl : tblOK a b S P X bd tbl = true) {r : ℝ} (hr1 : 1 < r) (hr : r ≤ (a : ℝ) / b)
    {m : ℝ} (hm : 0 < m) (hmP : m ≤ (P : ℝ) + 1) :
    1 + m ^ (-r) * (m ^ ((a : ℝ) / b) * ((((tbl.map Prod.snd).sum : ℕ) : ℝ) / S)) ≤
      tail (unitarySigma (-r)) P := by
  obtain ⟨hnd, hmem, hval⟩ := tblOK_sound hb htbl
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hF : ∀ q ∈ (tbl.map Prod.fst).toFinset, q.Prime ∧ P < q := by
    intro q hq
    rw [List.mem_toFinset] at hq
    have h := (hmem q).mp hq
    exact ⟨h.1, h.2.1⟩
  have h1 := usig_one_add_sum_le_tail hr1 (tbl.map Prod.fst).toFinset hF
  -- the sum over the table at the exponent `a/b`
  have h3 : (((tbl.map Prod.snd).sum : ℕ) : ℝ) ≤
      (S : ℝ) * ((tbl.map Prod.fst).map fun q : ℕ => (q : ℝ) ^ (-((a : ℝ) / b))).sum :=
    density_list_sum_le (fun q : ℕ => (q : ℝ) ^ (-((a : ℝ) / b))) tbl fun x hx => (hval x hx).1
  have h4 : (((tbl.map Prod.snd).sum : ℕ) : ℝ) / S ≤
      ∑ q ∈ (tbl.map Prod.fst).toFinset, (q : ℝ) ^ (-((a : ℝ) / b)) := by
    rw [List.sum_toFinset _ hnd, div_le_iff₀ hSpos]
    linarith [h3]
  -- termwise comparison of the exponents `r` and `a/b`
  have h5 : m ^ (-r) * (m ^ ((a : ℝ) / b) *
      ∑ q ∈ (tbl.map Prod.fst).toFinset, (q : ℝ) ^ (-((a : ℝ) / b))) ≤
        ∑ q ∈ (tbl.map Prod.fst).toFinset, (q : ℝ) ^ (-r) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hPq : P < q := (hF q hq).2
    have hmq : m ≤ (q : ℝ) := by
      have h : (P : ℝ) + 1 ≤ q := by exact_mod_cast hPq
      linarith
    exact ten_rpow_ge hm hmq hr
  have h6 : m ^ (-r) * (m ^ ((a : ℝ) / b) * ((((tbl.map Prod.snd).sum : ℕ) : ℝ) / S)) ≤
      m ^ (-r) * (m ^ ((a : ℝ) / b) *
        ∑ q ∈ (tbl.map Prod.fst).toFinset, (q : ℝ) ^ (-((a : ℝ) / b))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hm.le _))
      (Real.rpow_nonneg hm.le _)
  linarith

/-- The form of `ten_tail_ge_of_table` with explicit constants: if `c ≤ m^(a/b)`, `∑ L = N` and
`K * S ≤ c * N`, then `1 + K * m^(-r) ≤ T_P`. -/
theorem ten_tail_ge {a b S P X bd N : ℕ} {tbl : List (ℕ × ℕ)} (hb : 0 < b) (hS : 0 < S)
    (htbl : tblOK a b S P X bd tbl = true) (hN : (tbl.map Prod.snd).sum = N)
    {r : ℝ} (hr1 : 1 < r) (hr : r ≤ (a : ℝ) / b) {m c K : ℝ} (hm : 0 < m)
    (hmP : m ≤ (P : ℝ) + 1) (hc : 0 ≤ c) (hcm : c ^ b ≤ m ^ a) (hK : K * S ≤ c * N) :
    1 + K * m ^ (-r) ≤ tail (unitarySigma (-r)) P := by
  have h := ten_tail_ge_of_table hb hS htbl hr1 hr hm hmP
  rw [hN] at h
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hcm' : c ≤ m ^ ((a : ℝ) / b) := ten_le_rpow_div hb hm hc hcm
  have hy : 0 ≤ m ^ (-r) := Real.rpow_nonneg hm.le _
  have hN0 : (0 : ℝ) ≤ (N : ℝ) / S := div_nonneg (Nat.cast_nonneg N) hSpos.le
  have h1 : K ≤ m ^ ((a : ℝ) / b) * ((N : ℝ) / S) := by
    have h2 : K ≤ c * ((N : ℝ) / S) := by
      rw [← mul_div_assoc, le_div_iff₀ hSpos]
      exact hK
    exact h2.trans (mul_le_mul_of_nonneg_right hcm' hN0)
  have h3 : K * m ^ (-r) ≤ m ^ (-r) * (m ^ ((a : ℝ) / b) * ((N : ℝ) / S)) := by
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left h1 hy
  linarith

/-- An upper bound for the sum of `p^(-a/b)` over the prime factors of a `P`-rough number, from a
certified table of the primes in `(P, X]`: the primes `> X` are bounded by means of
`x^(-a/b) ≤ c / x^2` (`x ≥ X`) and `∑_{k > X} 1/k^2 ≤ 1/X`. -/
theorem ten_sum_le_of_table {a b S P X bd : ℕ} {tbl : List (ℕ × ℕ)} (hb : 0 < b)
    (htbl : tblOK a b S P X bd tbl = true) (hX : 0 < X) {c : ℝ} (hc : 0 ≤ c)
    (hcX : ∀ x : ℝ, (X : ℝ) ≤ x → x ^ (-((a : ℝ) / b)) ≤ c * (x ^ 2)⁻¹) {n : ℕ}
    (hn : Rough P n) :
    (S : ℝ) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((a : ℝ) / b)) ≤
      (((tbl.map fun x => x.2 + 1).sum : ℕ) : ℝ) + S * (c / X) := by
  obtain ⟨hnd, hmem, hval⟩ := tblOK_sound hb htbl
  obtain ⟨hn0, hrough⟩ := hn
  have hg0 : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ (-((a : ℝ) / b)) := fun m =>
    Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  -- the prime factors `≤ X`: the table
  have hsmall : (S : ℝ) *
      ∑ p ∈ n.primeFactors.filter (fun p => p ≤ X), (p : ℝ) ^ (-((a : ℝ) / b)) ≤
        (((tbl.map fun x => x.2 + 1).sum : ℕ) : ℝ) := by
    have hsub : n.primeFactors.filter (fun p => p ≤ X) ⊆ (tbl.map Prod.fst).toFinset := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp.1
      have hpd := Nat.dvd_of_mem_primeFactors hp.1
      exact List.mem_toFinset.mpr ((hmem p).mpr ⟨hpp, hrough p hpp hpd, hp.2⟩)
    calc (S : ℝ) * ∑ p ∈ n.primeFactors.filter (fun p => p ≤ X), (p : ℝ) ^ (-((a : ℝ) / b))
        ≤ (S : ℝ) * ∑ p ∈ (tbl.map Prod.fst).toFinset, (p : ℝ) ^ (-((a : ℝ) / b)) := by
          apply mul_le_mul_of_nonneg_left _ hS0
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hg0 i
      _ = (S : ℝ) * ((tbl.map Prod.fst).map fun m : ℕ => (m : ℝ) ^ (-((a : ℝ) / b))).sum := by
          rw [List.sum_toFinset _ hnd]
      _ ≤ _ := mighty_list_sum_le _ tbl fun x hx => (hval x hx).2
  -- the prime factors `> X`: comparison with `∑_{k > X} 1/k^2 ≤ 1/X`
  have hlarge : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ X),
      (p : ℝ) ^ (-((a : ℝ) / b)) ≤ c / X := by
    have hsub : n.primeFactors.filter (fun p => ¬ p ≤ X) ⊆ Finset.Ioc X n := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpd := Nat.dvd_of_mem_primeFactors hp.1
      exact Finset.mem_Ioc.mpr ⟨by omega, Nat.le_of_dvd hn0 hpd⟩
    have hterm : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ X),
        (p : ℝ) ^ (-((a : ℝ) / b)) ≤ c * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hXp : (X : ℝ) ≤ p := by exact_mod_cast (by omega : X ≤ p)
      exact hcX p hXp
    have hsum : ∑ k ∈ Finset.Ioc X n, ((k : ℝ) ^ 2)⁻¹ ≤ 1 / X := by
      rcases le_total X n with h | h
      · have h1 := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := X) (n := n) hX.ne' h
        have hn' : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
        rw [one_div]
        linarith
      · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]
        positivity
    calc ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ X), (p : ℝ) ^ (-((a : ℝ) / b))
        ≤ ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ X), c * ((p : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.Ioc X n, c * ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
            mul_nonneg hc (inv_nonneg.mpr (sq_nonneg _))
      _ = c * ∑ k ∈ Finset.Ioc X n, ((k : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ c * (1 / X) := mul_le_mul_of_nonneg_left hsum hc
      _ = c / X := by ring
  rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ X), mul_add]
  have h10 := mul_le_mul_of_nonneg_left hlarge hS0
  linarith

/-- An upper bound for the tail from a certified table at the exponent `a/b`: for `r ≥ a/b`, a
real number `0 < m ≤ P + 1` and a constant `K` with
`m^(a/b) * (∑ (L + 1) + S c / X) ≤ K S`, we have `T_P ≤ exp (m^(-r) * K)`. -/
theorem ten_tail_le_of_table {a b S P X bd : ℕ} {tbl : List (ℕ × ℕ)} (hb : 0 < b) (hS : 0 < S)
    (htbl : tblOK a b S P X bd tbl = true) (hX : 0 < X) {c : ℝ} (hc : 0 ≤ c)
    (hcX : ∀ x : ℝ, (X : ℝ) ≤ x → x ^ (-((a : ℝ) / b)) ≤ c * (x ^ 2)⁻¹)
    {r : ℝ} (hr0 : 0 < r) (hr : (a : ℝ) / b ≤ r) {m : ℝ} (hm : 0 < m) (hmP : m ≤ (P : ℝ) + 1)
    {K : ℝ} (hK : m ^ ((a : ℝ) / b) *
      ((((tbl.map fun x => x.2 + 1).sum : ℕ) : ℝ) + S * (c / X)) ≤ K * S) :
    tail (unitarySigma (-r)) P ≤ Real.exp (m ^ (-r) * K) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hms : 0 < m ^ ((a : ℝ) / b) := Real.rpow_pos_of_pos hm _
  refine tail_le_of_forall fun n hn => ?_
  have hsum := ten_sum_le_of_table (S := S) hb htbl hX hc hcX hn
  -- `m^(a/b) * ∑_{p ∣ n} p^(-a/b) ≤ K`
  have h2 : m ^ ((a : ℝ) / b) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((a : ℝ) / b)) ≤ K := by
    have h3 : (m ^ ((a : ℝ) / b) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((a : ℝ) / b))) * S ≤
        K * S := by
      calc (m ^ ((a : ℝ) / b) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((a : ℝ) / b))) * S
          = m ^ ((a : ℝ) / b) *
            ((S : ℝ) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((a : ℝ) / b))) := by ring
        _ ≤ m ^ ((a : ℝ) / b) *
            ((((tbl.map fun x => x.2 + 1).sum : ℕ) : ℝ) + S * (c / X)) :=
            mul_le_mul_of_nonneg_left hsum hms.le
        _ ≤ K * S := hK
    exact le_of_mul_le_mul_right h3 hSpos
  -- termwise comparison of the exponents `r` and `a/b`
  have hterm : ∀ p ∈ n.primeFactors, (p : ℝ) ^ (-r) ≤
      m ^ (-r) * (m ^ ((a : ℝ) / b) * (p : ℝ) ^ (-((a : ℝ) / b))) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hPp : P < p := hn.2 p hpp hpd
    have hmp : m ≤ (p : ℝ) := by
      have h : (P : ℝ) + 1 ≤ p := by exact_mod_cast hPp
      linarith
    exact ten_rpow_le hm hmp hr
  have h4 : ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r) ≤ m ^ (-r) * K := by
    calc ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r)
        ≤ ∑ p ∈ n.primeFactors,
            m ^ (-r) * (m ^ ((a : ℝ) / b) * (p : ℝ) ^ (-((a : ℝ) / b))) :=
          Finset.sum_le_sum hterm
      _ = m ^ (-r) *
            (m ^ ((a : ℝ) / b) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((a : ℝ) / b))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ m ^ (-r) * K := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hm.le _)
  calc unitarySigma (-r) n ≤ Real.exp (∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r)) :=
        usig_le_exp_sum hr0 hn.1
    _ ≤ Real.exp (m ^ (-r) * K) := Real.exp_le_exp.mpr h4

/-- The form of `ten_tail_le_of_table` with explicit constants: if `m^a ≤ C^b`, `∑ (L + 1) = N`,
`C * (N + S c / X) ≤ K S` and `K y₀ < 1` for an upper bound `y₀` of `m^(-r)`, then
`T_P ≤ 1 / (1 - K * m^(-r))`. -/
theorem ten_tail_le {a b S P X bd N : ℕ} {tbl : List (ℕ × ℕ)} (hb : 0 < b) (hS : 0 < S)
    (htbl : tblOK a b S P X bd tbl = true) (hN : (tbl.map fun x => x.2 + 1).sum = N)
    (hX : 0 < X) {c : ℝ} (hc : 0 ≤ c)
    (hcX : ∀ x : ℝ, (X : ℝ) ≤ x → x ^ (-((a : ℝ) / b)) ≤ c * (x ^ 2)⁻¹)
    {r : ℝ} (hr0 : 0 < r) (hr : (a : ℝ) / b ≤ r) {m C K y₀ : ℝ} (hm : 0 < m)
    (hmP : m ≤ (P : ℝ) + 1) (hC : 0 ≤ C) (hCm : m ^ a ≤ C ^ b)
    (hK : C * ((N : ℝ) + S * (c / X)) ≤ K * S) (hK0 : 0 ≤ K) (hy : m ^ (-r) ≤ y₀)
    (hKy : K * y₀ < 1) :
    tail (unitarySigma (-r)) P ≤ 1 / (1 - K * m ^ (-r)) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hCm' : m ^ ((a : ℝ) / b) ≤ C := ten_rpow_div_le hb hm hC hCm
  have hy0 : 0 ≤ m ^ (-r) := Real.rpow_nonneg hm.le _
  have hsum0 : (0 : ℝ) ≤ (N : ℝ) + S * (c / X) :=
    add_nonneg (Nat.cast_nonneg N) (mul_nonneg hSpos.le (div_nonneg hc hXpos.le))
  have hK' : m ^ ((a : ℝ) / b) *
      ((((tbl.map fun x => x.2 + 1).sum : ℕ) : ℝ) + S * (c / X)) ≤ K * S := by
    rw [hN]
    exact (mul_le_mul_of_nonneg_right hCm' hsum0).trans hK
  have h := ten_tail_le_of_table hb hS htbl hX hc hcX hr0 hr hm hmP hK'
  have h1 : K * m ^ (-r) ≤ K * y₀ := mul_le_mul_of_nonneg_left hy hK0
  have h2 : m ^ (-r) * K = K * m ^ (-r) := mul_comm _ _
  rw [h2] at h
  exact h.trans (Real.exp_bound_div_one_sub_of_interval (mul_nonneg hK0 hy0) (by linarith))

/-! ### The tails at `5` and at `7` -/

/-- `T_5 = (1 + 7^(-r)) T_7`. -/
theorem ten_tail_five_eq {r : ℝ} (hr : 1 < r) :
    tail (unitarySigma (-r)) 5 = (1 + (7 : ℝ) ^ (-r)) * tail (unitarySigma (-r)) 7 := by
  have hf := unitarySigma_isMul (-r)
  have hb := usig_bdd hr
  have hr0 : (0 : ℝ) < r := by linarith
  have h7p : Nat.Prime 7 := by norm_num
  have e7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  have hx0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos : 0 < 1 + (7 : ℝ) ^ (-r) := by linarith
  apply le_antisymm
  · -- `T_5 = T_6 ≤ (1 + 7^(-r)) T_7`
    have h6 : tail (unitarySigma (-r)) 5 = tail (unitarySigma (-r)) 6 :=
      tail_pred_eq (k := 6) (by norm_num)
    have h7 : tail (unitarySigma (-r)) 6 ≤
        (1 + ((7 : ℕ) : ℝ) ^ (-r)) * tail (unitarySigma (-r)) 7 :=
      tail_pred_le hf hb h7p (usig_prime_pow_le hr0 h7p)
    rw [e7] at h7
    rw [h6]
    exact h7
  · -- `(1 + 7^(-r)) σ*(m) = σ*(7 m) ≤ T_5` for every 7-rough number `m`
    have h : tail (unitarySigma (-r)) 7 ≤
        tail (unitarySigma (-r)) 5 / (1 + (7 : ℝ) ^ (-r)) := by
      refine tail_le_of_forall fun m hm => ?_
      rw [le_div_iff₀ hpos]
      have hcop : Nat.Coprime 7 m := by
        rw [Nat.Prime.coprime_iff_not_dvd h7p]
        intro hdvd
        exact absurd (hm.2 7 h7p hdvd) (lt_irrefl 7)
      have h7m : Rough 5 (7 * m) := by
        refine ⟨Nat.mul_pos (by norm_num) hm.1, fun p hp hdvd => ?_⟩
        rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
        · have h' : p = 7 := (Nat.prime_dvd_prime_iff_eq hp h7p).mp h
          omega
        · have h' := hm.2 p hp h
          omega
      have hval : unitarySigma (-r) (7 * m) =
          (1 + (7 : ℝ) ^ (-r)) * unitarySigma (-r) m := by
        rw [hf.map_mul 7 m hcop, usig_prime r h7p, e7]
      have h5 := le_tail hb h7m
      rw [hval] at h5
      linarith
    calc (1 + (7 : ℝ) ^ (-r)) * tail (unitarySigma (-r)) 7
        ≤ (1 + (7 : ℝ) ^ (-r)) * (tail (unitarySigma (-r)) 5 / (1 + (7 : ℝ) ^ (-r))) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = tail (unitarySigma (-r)) 5 := by field_simp

end DivRanges
