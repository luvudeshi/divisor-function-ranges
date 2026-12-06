/-
Shared numeric lemmas: certified floors of `S * m^(-a/b)`, a kernel-friendly primality test,
prime tables, and crude bounds for the tails.
-/
import UnitaryRanges.Tail

namespace DivRanges

open Set

/-- Check that `L = ⌊S * m^(-a/b)⌋`, i.e. `L^b * m^a ≤ S^b < (L+1)^b * m^a`. -/
def lOK (a b S m L : ℕ) : Bool :=
  decide (L ^ b * m ^ a ≤ S ^ b ∧ S ^ b < (L + 1) ^ b * m ^ a)

theorem lOK_sound {a b S m L : ℕ} (hb : 0 < b) (hm : 0 < m) (h : lOK a b S m L = true) :
    (L : ℝ) ≤ S * (m : ℝ) ^ (-((a : ℝ) / b)) ∧
      (S : ℝ) * (m : ℝ) ^ (-((a : ℝ) / b)) ≤ L + 1 := by
  unfold lOK at h
  rw [decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hma : (0 : ℝ) < (m : ℝ) ^ a := by positivity
  -- `y = S * m ^ (-(a/b))` satisfies `y ^ b * m ^ a = S ^ b`
  have hyb : ((S : ℝ) * (m : ℝ) ^ (-((a : ℝ) / b))) ^ b * (m : ℝ) ^ a = (S : ℝ) ^ b := by
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (-((a : ℝ) / b))) b, ← Real.rpow_mul hm'.le]
    have e : -((a : ℝ) / b) * (b : ℝ) = -(a : ℝ) := by field_simp
    rw [e, Real.rpow_neg hm'.le, Real.rpow_natCast, mul_assoc, inv_mul_cancel₀ hma.ne', mul_one]
  have hy0 : (0 : ℝ) ≤ (S : ℝ) * (m : ℝ) ^ (-((a : ℝ) / b)) := by positivity
  have h1' : (L : ℝ) ^ b * (m : ℝ) ^ a ≤ (S : ℝ) ^ b := by exact_mod_cast h1
  have h2' : (S : ℝ) ^ b < ((L : ℝ) + 1) ^ b * (m : ℝ) ^ a := by exact_mod_cast h2
  constructor
  · have h3 : (L : ℝ) ^ b ≤ ((S : ℝ) * (m : ℝ) ^ (-((a : ℝ) / b))) ^ b := by
      rw [← hyb] at h1'
      exact le_of_mul_le_mul_right h1' hma
    exact le_of_pow_le_pow_left₀ hb.ne' hy0 h3
  · have h3 : ((S : ℝ) * (m : ℝ) ^ (-((a : ℝ) / b))) ^ b < ((L : ℝ) + 1) ^ b := by
      rw [← hyb] at h2'
      exact lt_of_mul_lt_mul_right h2' hma.le
    exact (lt_of_pow_lt_pow_left₀ b (by positivity) h3).le

/-- Trial division by all `d < bd`; correct for `n < bd * bd`. -/
def isPrimeB (bd n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < bd * bd) &&
    (List.range' 2 (bd - 2)).all fun d => decide (n < d * d) || decide (n % d ≠ 0)

theorem isPrimeB_iff {bd n : ℕ} (h : n < bd * bd) : isPrimeB bd n = true ↔ n.Prime := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.mem_range'_1]
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨⟨h2, -⟩, hall⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    rw [Nat.le_sqrt] at hms
    have hmbd : m < bd := by
      by_contra hcon
      have : bd * bd ≤ m * m := Nat.mul_le_mul (Nat.le_of_not_lt hcon) (Nat.le_of_not_lt hcon)
      omega
    rcases hall m ⟨hm, by omega⟩ with h3 | h3
    · omega
    · exact h3 (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, hall⟩
    refine ⟨⟨h2, h⟩, fun d hd => ?_⟩
    by_cases hdd : n < d * d
    · exact Or.inl hdd
    · right
      intro hmod
      exact hall d hd.1 (Nat.le_sqrt.2 (Nat.le_of_not_lt hdd)) (Nat.dvd_of_mod_eq_zero hmod)

/-- `tbl` lists exactly the primes in `(P, X]`, in increasing order, each with a certified
value `L = ⌊S * q^(-a/b)⌋`. -/
def tblOK (a b S P X bd : ℕ) (tbl : List (ℕ × ℕ)) : Bool :=
  decide (X < bd * bd) &&
  decide (tbl.map Prod.fst = (List.range' (P + 1) (X - P)).filter (isPrimeB bd)) &&
  tbl.all fun qL => lOK a b S qL.1 qL.2

theorem tblOK_sound {a b S P X bd : ℕ} {tbl : List (ℕ × ℕ)} (hb : 0 < b)
    (h : tblOK a b S P X bd tbl = true) :
    (tbl.map Prod.fst).Nodup ∧
    (∀ q : ℕ, q ∈ tbl.map Prod.fst ↔ (q.Prime ∧ P < q ∧ q ≤ X)) ∧
    ∀ qL ∈ tbl, (qL.2 : ℝ) ≤ S * (qL.1 : ℝ) ^ (-((a : ℝ) / b)) ∧
      (S : ℝ) * (qL.1 : ℝ) ^ (-((a : ℝ) / b)) ≤ qL.2 + 1 := by
  unfold tblOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hX, hmap⟩, hall⟩ := h
  have hmem : ∀ q : ℕ, q ∈ tbl.map Prod.fst ↔ (q.Prime ∧ P < q ∧ q ≤ X) := by
    intro q
    rw [hmap, List.mem_filter, List.mem_range'_1]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hqX : q ≤ X := by omega
      exact ⟨(isPrimeB_iff (lt_of_le_of_lt hqX hX)).1 h3, by omega, hqX⟩
    · rintro ⟨hq, h1, h2⟩
      exact ⟨⟨by omega, by omega⟩, (isPrimeB_iff (lt_of_le_of_lt h2 hX)).2 hq⟩
  refine ⟨?_, hmem, ?_⟩
  · rw [hmap]
    exact (List.nodup_range' ..).filter _
  · intro qL hqL
    have hin : qL.1 ∈ tbl.map Prod.fst := List.mem_map.2 ⟨qL, hqL, rfl⟩
    have hq := ((hmem qL.1).1 hin).1
    exact lOK_sound hb hq.pos (hall qL hqL)

/-- A product over the primes in `(P, X]` as a product over the table. -/
theorem prod_primes_eq_tbl {P X : ℕ} {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    (hmem : ∀ q : ℕ, q ∈ tbl.map Prod.fst ↔ (q.Prime ∧ P < q ∧ q ≤ X)) (g : ℕ → ℝ) :
    ∏ q ∈ (Finset.Ioc P X).filter Nat.Prime, g q = (tbl.map fun qL => g qL.1).prod := by
  have hset : (Finset.Ioc P X).filter Nat.Prime = (tbl.map Prod.fst).toFinset := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ioc, List.mem_toFinset, hmem]
    tauto
  rw [hset, List.prod_toFinset _ hnd, List.map_map]
  rfl

set_option linter.unusedVariables false in
/-- Bounding a product of reals over a table by products of integer bounds. -/
theorem list_prod_bounds {S : ℝ} (hS : 0 < S) (l : List (ℕ × ℕ)) (g : ℕ → ℝ)
    (lo hi : ℕ × ℕ → ℕ)
    (h : ∀ qL ∈ l, (lo qL : ℝ) ≤ S * g qL.1 ∧ S * g qL.1 ≤ hi qL) :
    (((l.map lo).prod : ℕ) : ℝ) ≤ S ^ l.length * (l.map fun qL => g qL.1).prod ∧
      S ^ l.length * (l.map fun qL => g qL.1).prod ≤ (((l.map hi).prod : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have ih' := ih (fun qL hqL => h qL (List.mem_cons_of_mem _ hqL))
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul]
    have e : S ^ (l.length + 1) * (g x.1 * (l.map fun qL => g qL.1).prod) =
        (S * g x.1) * (S ^ l.length * (l.map fun qL => g qL.1).prod) := by ring
    rw [e]
    have h0 : (0 : ℝ) ≤ lo x := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ ((l.map lo).prod : ℕ) := Nat.cast_nonneg _
    constructor
    · exact mul_le_mul hx.1 ih'.1 h0' (h0.trans hx.1)
    · exact mul_le_mul hx.2 ih'.2 (h0'.trans ih'.1) (h0.trans (hx.1.trans hx.2))

variable {f : ℕ → ℝ}

/-- A multiplicative function is the product of its local factors. -/
theorem isMul_eq_prod (hf : IsMul f) {n : ℕ} (hn : 0 < n) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization f hf.map_mul hf.map_one hn.ne',
    Nat.prod_factorization_eq_prod_primeFactors]

/-- A multiplicative function of a product of pairwise coprime numbers. -/
theorem isMul_prod_coprime (hf : IsMul f) (s : Finset ℕ) (g : ℕ → ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j)) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, hf.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hf.map_mul, ih]
    · intro i hi j hj hij
      exact h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    · apply Nat.Coprime.prod_right
      intro i hi
      exact h a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        (by rintro rfl; exact ha hi)

/-- The factors `k^4 / (k^4 - 1)`, `k ≥ 1`, are nonnegative, hence so are their products. -/
theorem telescope4_prod_nonneg (X N : ℕ) :
    0 ≤ ∏ k ∈ Finset.Ioc X N, ((k : ℝ) ^ 4 / ((k : ℝ) ^ 4 - 1)) := by
  apply Finset.prod_nonneg
  intro k hk
  have hk1 : (1 : ℝ) ≤ k := by
    have := (Finset.mem_Ioc.1 hk).1
    exact_mod_cast (by omega : 1 ≤ k)
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  exact div_nonneg (by positivity) (by linarith)

/-- The elementary inequality behind `telescope4`:
`k^4 / (k^4 - 1) * (1 + 1 / k^3) ≤ 1 + 1 / (k - 1)^3` with `k = m + 1`. -/
theorem telescope4_step (m : ℝ) (hm : 1 ≤ m) :
    (m + 1) ^ 4 / ((m + 1) ^ 4 - 1) * (1 + 1 / (m + 1) ^ 3) ≤ 1 + 1 / m ^ 3 := by
  have hm0 : 0 < m := by linarith
  have h1 : 0 < (m + 1) ^ 4 - 1 := by nlinarith [pow_pos hm0 4, pow_pos hm0 3, pow_pos hm0 2]
  have h2 : 0 < (m + 1) ^ 3 := by positivity
  have h3 : 0 < m ^ 3 := by positivity
  have e1 : (m + 1) ^ 4 / ((m + 1) ^ 4 - 1) * (1 + 1 / (m + 1) ^ 3) =
      ((m + 1) * ((m + 1) ^ 3 + 1)) / ((m + 1) ^ 4 - 1) := by
    field_simp
  have e2 : 1 + 1 / m ^ 3 = (m ^ 3 + 1) / m ^ 3 := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ h1 h3]
  nlinarith [pow_pos hm0 4, pow_pos hm0 3, pow_pos hm0 2]

/-- The telescoping bound in its inductive form:
`∏_{X < k ≤ N} k^4 / (k^4 - 1) ≤ (1 + 1 / X^3) / (1 + 1 / N^3)`. -/
theorem telescope4_strong (X N : ℕ) (hX : 1 ≤ X) (hXN : X ≤ N) :
    (∏ k ∈ Finset.Ioc X N, ((k : ℝ) ^ 4 / ((k : ℝ) ^ 4 - 1))) * (1 + 1 / (N : ℝ) ^ 3) ≤
      1 + 1 / (X : ℝ) ^ 3 := by
  induction N, hXN using Nat.le_induction with
  | base => rw [Finset.Ioc_self, Finset.prod_empty, one_mul]
  | succ N hXN ih =>
    rw [Finset.prod_Ioc_succ_top hXN, mul_assoc]
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hX.trans hXN
    have hstep := telescope4_step (N : ℝ) hN
    push_cast
    exact (mul_le_mul_of_nonneg_left hstep (telescope4_prod_nonneg X N)).trans ih

theorem telescope4 (X N : ℕ) (hX : 1 ≤ X) :
    ∏ k ∈ Finset.Ioc X N, ((k : ℝ) ^ 4 / ((k : ℝ) ^ 4 - 1)) ≤ 1 + 1 / (X : ℝ) ^ 3 := by
  rcases le_total N X with hNX | hXN
  · rw [Finset.Ioc_eq_empty_of_le hNX, Finset.prod_empty]
    have : (0 : ℝ) ≤ 1 / (X : ℝ) ^ 3 := by positivity
    linarith
  · have h1 : (1 : ℝ) ≤ 1 + 1 / (N : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 3 := by positivity
      linarith
    calc ∏ k ∈ Finset.Ioc X N, ((k : ℝ) ^ 4 / ((k : ℝ) ^ 4 - 1))
        ≤ (∏ k ∈ Finset.Ioc X N, ((k : ℝ) ^ 4 / ((k : ℝ) ^ 4 - 1))) * (1 + 1 / (N : ℝ) ^ 3) :=
          le_mul_of_one_le_right (telescope4_prod_nonneg X N) h1
      _ ≤ 1 + 1 / (X : ℝ) ^ 3 := telescope4_strong X N hX hXN

theorem rough_le (hf : IsMul f) (h4 : LocalBound4 f) {X n : ℕ} (hX : 1 ≤ X) (hn : Rough X n) :
    f n ≤ 1 + 1 / (X : ℝ) ^ 3 := by
  obtain ⟨hn0, hrough⟩ := hn
  rw [isMul_eq_prod hf hn0]
  have hsub : n.primeFactors ⊆ Finset.Ioc X n := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_Ioc.2 ⟨hrough p hpp hpd, Nat.le_of_dvd hn0 hpd⟩
  have hnn : ∀ p ∈ n.primeFactors, 0 ≤ f (p ^ n.factorization p) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact zero_le_one.trans (hf.one_le _ (pow_pos hpp.pos _))
  calc ∏ p ∈ n.primeFactors, f (p ^ n.factorization p)
      ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ 4 / ((p : ℝ) ^ 4 - 1)) := by
        apply Finset.prod_le_prod₀ hnn
        intro p hp
        exact h4 p (Nat.prime_of_mem_primeFactors hp) _
    _ ≤ ∏ k ∈ Finset.Ioc X n, ((k : ℝ) ^ 4 / ((k : ℝ) ^ 4 - 1)) := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        · intro p hp
          exact (hnn p hp).trans (h4 p (Nat.prime_of_mem_primeFactors hp) _)
        · intro k hk _
          have hk1 : (1 : ℝ) < k := by
            have := (Finset.mem_Ioc.1 hk).1
            exact_mod_cast (by omega : 1 < k)
          have hk4 : (1 : ℝ) < (k : ℝ) ^ 4 := one_lt_pow₀ hk1 (by norm_num)
          rw [le_div_iff₀ (by linarith)]
          linarith
    _ ≤ 1 + 1 / (X : ℝ) ^ 3 := telescope4 X n hX

theorem bdd_of_localBound4 (hf : IsMul f) (h4 : LocalBound4 f) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B := by
  refine ⟨2, fun n hn => ?_⟩
  have h := rough_le hf h4 (le_refl 1) (⟨hn, fun p hp _ => hp.one_lt⟩ : Rough 1 n)
  norm_num at h
  exact h

theorem tail_le_of_localBound4 (hf : IsMul f) (h4 : LocalBound4 f) {X : ℕ} (hX : 1 ≤ X) :
    tail f X ≤ 1 + 1 / (X : ℝ) ^ 3 := by
  exact tail_le_of_forall fun _ hn => rough_le hf h4 hX hn

theorem hsmall_of_localBound4 (hf : IsMul f) (h4 : LocalBound4 f) :
    ∀ ρ : ℝ, 1 < ρ → ∃ M : ℕ, tail f M ≤ ρ := by
  intro ρ hρ
  have hρ' : 0 < ρ - 1 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (ρ - 1))
  have hM0 : (0 : ℝ) < M := lt_trans (one_div_pos.2 hρ') hM
  have hM1 : 1 ≤ M := by exact_mod_cast hM0
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  refine ⟨M, (tail_le_of_localBound4 hf h4 hM1).trans ?_⟩
  have h1 : 1 / (M : ℝ) < ρ - 1 := by
    rw [div_lt_iff₀ hM0]
    rw [div_lt_iff₀ hρ'] at hM
    linarith
  have h2 : 1 / (M : ℝ) ^ 3 ≤ 1 / (M : ℝ) := by
    apply div_le_div_of_nonneg_left zero_le_one hM0
    calc (M : ℝ) = (M : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (M : ℝ) ^ 3 := pow_le_pow_right₀ hM1' (by norm_num)
  linarith

/-- The tail at `P` is at most the product of the local suprema over the primes in `(P, X]`
times the tail at `X`. -/
theorem tail_le_prod (hf : IsMul f) (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B) (ω : ℕ → ℝ)
    (hω : ∀ q : ℕ, q.Prime → ∀ e : ℕ, f (q ^ e) ≤ ω q) {P X : ℕ} (hPX : P ≤ X) :
    tail f P ≤ (∏ q ∈ (Finset.Ioc P X).filter Nat.Prime, ω q) * tail f X := by
  induction X, hPX using Nat.le_induction with
  | base => rw [Finset.Ioc_self, Finset.filter_empty, Finset.prod_empty, one_mul]
  | succ X hPX ih =>
    -- the product over the primes in `(P, X]` is nonnegative since `1 = f (q ^ 0) ≤ ω q`
    have hnn : 0 ≤ ∏ q ∈ (Finset.Ioc P X).filter Nat.Prime, ω q := by
      apply Finset.prod_nonneg
      intro q hq
      have hqp := (Finset.mem_filter.1 hq).2
      have h1 := hω q hqp 0
      rw [pow_zero, hf.map_one] at h1
      linarith
    rw [Finset.prod_filter, Finset.prod_Ioc_succ_top hPX, ← Finset.prod_filter]
    by_cases hp : (X + 1).Prime
    · rw [ite_eq_left hp]
      have h1 : tail f X ≤ ω (X + 1) * tail f (X + 1) := by
        have h2 := tail_pred_le hf hb hp (hω (X + 1) hp)
        rwa [Nat.add_sub_cancel] at h2
      calc tail f P ≤ (∏ q ∈ (Finset.Ioc P X).filter Nat.Prime, ω q) * tail f X := ih
        _ ≤ (∏ q ∈ (Finset.Ioc P X).filter Nat.Prime, ω q) * (ω (X + 1) * tail f (X + 1)) :=
          mul_le_mul_of_nonneg_left h1 hnn
        _ = (∏ q ∈ (Finset.Ioc P X).filter Nat.Prime, ω q) * ω (X + 1) * tail f (X + 1) := by
          ring
    · rw [ite_eq_right hp, mul_one]
      have h1 : tail f X = tail f (X + 1) := by
        have h2 := tail_pred_eq (f := f) hp
        rwa [Nat.add_sub_cancel] at h2
      rw [← h1]
      exact ih

end DivRanges
