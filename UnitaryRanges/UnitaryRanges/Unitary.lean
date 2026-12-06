/-
The unitary divisor function `σ*_{-r}`: multiplicativity, local factors, and the soundness of the
certificate checker.
-/
import UnitaryRanges.Count
import UnitaryRanges.Structure
import UnitaryRanges.Numeric
import UnitaryRanges.Density

namespace DivRanges

open Set

/-! ### Certificate checker (definitions only; evaluated by the kernel) -/

/-- The small primes. -/
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

/-- Integer bounds for the options of a small prime `p` in the unitary case, computed from
`Ls = [L(p), L(p^2), …, L(p^(A+1))]` where `L(m) = ⌊S * m^(-r)⌋`.  The options are the block
`{0} ∪ {e ≥ A}`, giving the interval `[1, 1 + p^(-A r)]`, and the singletons `e = 1, …, A-1`. -/
def uOptsB (S : ℕ) (Ls : List ℕ) : List Bnd :=
  ⟨S, S, S + Ls.getD (Ls.length - 2) 0, S + Ls.getD (Ls.length - 2) 0 + 1⟩ ::
    (Ls.take (Ls.length - 2)).map fun L => ⟨S + L, S + L + 1, S + L, S + L + 1⟩

/-- Checks for one small prime: the `L`-values are certified floors, and the merge condition
`1 + p^(-A r) ≤ (1 + p^(-(A+1) r)) * Tail` holds. -/
def uPrimeOK (a b S tLo p : ℕ) (Ls : List ℕ) : Bool :=
  decide (2 ≤ Ls.length) &&
  ((List.range Ls.length).all fun j => lOK a b S (p ^ (j + 1)) (Ls.getD j 0)) &&
  decide ((S + Ls.getD (Ls.length - 2) 0 + 1) * S ≤ (S + Ls.getD (Ls.length - 1) 0) * tLo)

/-- Check of the bounds `tLo ≤ S * Tail ≤ tHi` against the table of primes in `(19, X]`. -/
def uTailOK (S X : ℕ) (tbl : List (ℕ × ℕ)) (tLo tHi : ℕ) : Bool :=
  decide (tLo * S ^ tbl.length ≤ S * (tbl.map fun qL => S + qL.2).prod) &&
  decide (S * (tbl.map fun qL => S + qL.2 + 1).prod * (X ^ 3 + 1) ≤ tHi * S ^ tbl.length * X ^ 3)

/-- A certificate for the number of components of the closure of the range of `σ*_{-a/b}`. -/
structure UCert where
  /-- the scale -/
  S : ℕ
  /-- for each of the primes `2, 3, 5, 7, 11, 13, 17, 19`, the list `[L(p), …, L(p^(A+1))]` -/
  small : List (List ℕ)
  /-- primes up to `X` are treated exactly in the tail -/
  X : ℕ
  /-- trial division bound, `X < bd * bd` -/
  bd : ℕ
  /-- the primes `q` in `(19, X]` with `L(q)` -/
  tbl : List (ℕ × ℕ)
  /-- lower bound for `S * Tail` -/
  tLo : ℕ
  /-- upper bound for `S * Tail` -/
  tHi : ℕ
  /-- the number of components -/
  N : ℕ

/-- The certificate check for the exponent `-a/b`. -/
def UCert.check (a b : ℕ) (c : UCert) : Bool :=
  decide (0 < c.S) && decide (19 ≤ c.X) && decide (c.small.length = 8) &&
  ((List.zip smallPrimes c.small).all fun pl => uPrimeOK a b c.S c.tLo pl.1 pl.2) &&
  tblOK a b c.S 19 c.X c.bd c.tbl &&
  uTailOK c.S c.X c.tbl c.tLo c.tHi &&
  decide (countB c.S c.tLo c.tHi (c.small.map (uOptsB c.S)) = some c.N)

/-! ### Properties of the unitary divisor function -/

theorem unitarySigma_isMul (t : ℝ) : IsMul (unitarySigma t) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [unitarySigma, Finset.filter_singleton]
  · intro a b hab
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have hb1 : b = 1 := by simpa using hab
      subst hb1
      simp [unitarySigma]
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have ha1 : a = 1 := by simpa using hab
      subst ha1
      simp [unitarySigma]
    unfold unitarySigma
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_nbij' (fun p => p.1 * p.2) (fun d => (Nat.gcd d a, Nat.gcd d b))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d₁, d₂⟩ hd
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨hd₁, -⟩, hc₁⟩, ⟨hd₂, -⟩, hc₂⟩ := hd
      refine ⟨⟨Nat.mul_dvd_mul hd₁ hd₂, Nat.mul_ne_zero ha.ne' hb.ne'⟩, ?_⟩
      rw [Nat.mul_div_mul_comm hd₁ hd₂]
      have h12 : Nat.Coprime d₁ (b / d₂) :=
        Nat.Coprime.coprime_dvd_left hd₁
          (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hd₂) hab)
      have h21 : Nat.Coprime d₂ (a / d₁) :=
        Nat.Coprime.coprime_dvd_left hd₂
          (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hd₁) hab.symm)
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hc₁ h12) (Nat.Coprime.mul_right h21 hc₂)
    · intro d hd
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hd, -⟩, hc⟩ := hd
      have hdd : d = Nat.gcd d a * Nat.gcd d b := by
        rw [← Nat.Coprime.gcd_mul d hab]
        exact (Nat.gcd_eq_left hd).symm
      have h1 : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
      have h2 : Nat.gcd d b ∣ b := Nat.gcd_dvd_right d b
      have hq : a * b / d = a / Nat.gcd d a * (b / Nat.gcd d b) := by
        conv_lhs => rw [hdd]
        exact Nat.mul_div_mul_comm h1 h2
      rw [hq] at hc
      refine ⟨⟨⟨h1, ha.ne'⟩, ?_⟩, ⟨h2, hb.ne'⟩, ?_⟩
      · exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d a)
          (Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right _ _) hc)
      · exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d b)
          (Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ _) hc)
    · rintro ⟨d₁, d₂⟩ hd
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨⟨hd₁, -⟩, hc₁⟩, ⟨hd₂, -⟩, hc₂⟩ := hd
      have h2a : Nat.Coprime d₂ a := Nat.Coprime.coprime_dvd_left hd₂ hab.symm
      have h1b : Nat.Coprime d₁ b := Nat.Coprime.coprime_dvd_left hd₁ hab
      simp only [Prod.mk.injEq]
      constructor
      · rw [Nat.Coprime.gcd_mul_right_cancel d₁ h2a]
        exact Nat.gcd_eq_left hd₁
      · rw [Nat.Coprime.gcd_mul_left_cancel d₂ h1b]
        exact Nat.gcd_eq_left hd₂
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hd, -⟩, hc⟩ := hd
      change Nat.gcd d a * Nat.gcd d b = d
      rw [← Nat.Coprime.gcd_mul d hab]
      exact Nat.gcd_eq_left hd
    · rintro ⟨d₁, d₂⟩ hd
      simp only [Nat.cast_mul]
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  · intro n hn
    unfold unitarySigma
    have h1 : (1 : ℕ) ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
      simp [hn.ne']
    have := Finset.single_le_sum (f := fun d : ℕ => (d : ℝ) ^ t)
      (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) t) h1
    simpa using this

theorem unitarySigma_prime_pow (t : ℝ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    unitarySigma t (p ^ e) = 1 + ((p : ℝ) ^ e) ^ t := by
  unfold unitarySigma
  rw [Finset.sum_filter, Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_eq_add (0 : ℕ) e he.ne]
  · simp [Nat.div_self (pow_pos hp.pos e)]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have hie : i ≤ e := by omega
    have hnc : ¬ Nat.Coprime (p ^ i) (p ^ e / p ^ i) := by
      rw [Nat.pow_div hie hp.pos]
      rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega)]
      rw [Nat.coprime_self]
      exact hp.one_lt.ne'
    simp [hnc]
  · intro h; simp at h
  · intro h; simp at h

/-- The Euler-type product formula `σ*_t(n) = ∏_{p^k ∥ n} (1 + p^{k t})`. -/
theorem unitarySigma_eq_prod (t : ℝ) {n : ℕ} (hn : 0 < n) :
    unitarySigma t n = ∏ p ∈ n.primeFactors, (1 + ((p : ℝ) ^ n.factorization p) ^ t) := by
  rw [isMul_eq_prod (unitarySigma_isMul t) hn]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact unitarySigma_prime_pow t hpp
    (hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp))

/-! ### Local factors of `σ*_{-r}` -/

theorem ucast_pow_rpow (r : ℝ) (p e : ℕ) :
    (((p ^ e : ℕ) : ℝ)) ^ (-r) = ((p : ℝ) ^ (-r)) ^ e := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg p), mul_comm]

/-- The local factor at `p^e`, `e ≥ 1`, as a power of `p^(-r)`. -/
theorem usig_prime_pow (r : ℝ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    unitarySigma (-r) (p ^ e) = 1 + ((p : ℝ) ^ (-r)) ^ e := by
  rw [unitarySigma_prime_pow _ hp he, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg p), mul_comm]

theorem usig_prime (r : ℝ) {p : ℕ} (hp : p.Prime) :
    unitarySigma (-r) p = 1 + (p : ℝ) ^ (-r) := by
  have := usig_prime_pow r hp (e := 1) one_pos
  simpa using this

theorem usig_pow_zero (r : ℝ) (p : ℕ) : unitarySigma (-r) (p ^ 0) = 1 := by
  simpa using (unitarySigma_isMul (-r)).map_one

theorem uc_pos (r : ℝ) {p : ℕ} (hp : p.Prime) : 0 < (p : ℝ) ^ (-r) :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _

theorem uc_lt_one {r : ℝ} (hr : 0 < r) {p : ℕ} (hp : p.Prime) : (p : ℝ) ^ (-r) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- All local factors at `q` are at most `1 + q^(-r)`. -/
theorem usig_prime_pow_le {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : q.Prime) (e : ℕ) :
    unitarySigma (-r) (q ^ e) ≤ 1 + (q : ℝ) ^ (-r) := by
  have hc0 := uc_pos r hq
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; rw [usig_pow_zero]; linarith
  · rw [usig_prime_pow r hq he]
    have := pow_le_of_le_one hc0.le (uc_lt_one hr hq).le he.ne'
    linarith

theorem usig_localBound4 {r : ℝ} (hr : 4 ≤ r) : LocalBound4 (unitarySigma (-r)) := by
  intro q hq e
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq4 : (16 : ℝ) ≤ (q : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hq2 4
  have hc0 := uc_pos r hq
  have hc4 : (q : ℝ) ^ (-r) ≤ ((q : ℝ) ^ 4)⁻¹ := by
    calc (q : ℝ) ^ (-r) ≤ (q : ℝ) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = ((q : ℝ) ^ 4)⁻¹ := by
          rw [Real.rpow_neg (by positivity)]
          norm_cast
  have h1 := usig_prime_pow_le (by linarith : (0 : ℝ) < r) hq e
  rw [le_div_iff₀ (by linarith)]
  have hxQ : (q : ℝ) ^ (-r) * (q : ℝ) ^ 4 ≤ 1 := by
    calc (q : ℝ) ^ (-r) * (q : ℝ) ^ 4 ≤ ((q : ℝ) ^ 4)⁻¹ * (q : ℝ) ^ 4 := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  nlinarith

theorem unitary_one_add_sum_le_prod {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : 1 + ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 + g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h0 := hg a (Finset.mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, g i :=
      Finset.sum_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg h0 hs]

/-- `σ*_{-r}` of a product of distinct primes. -/
theorem usig_prod_primes (r : ℝ) (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime) :
    unitarySigma (-r) (∏ q ∈ F, q) = ∏ q ∈ F, (1 + (q : ℝ) ^ (-r)) := by
  rw [isMul_prod_coprime (unitarySigma_isMul (-r)) F (fun i => i) ?_]
  · exact Finset.prod_congr rfl fun q hq => usig_prime r (hF q hq)
  · intro i hi j hj hij
    exact (Nat.coprime_primes (hF i hi) (hF j hj)).2 hij

theorem unitary_rough_prod_primes {k : ℕ} (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime ∧ k < q) :
    Rough k (∏ q ∈ F, q) := by
  refine ⟨Finset.prod_pos fun q hq => (hF q hq).1.pos, fun p hp hdvd => ?_⟩
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
  have : p = q := (Nat.prime_dvd_prime_iff_eq hp (hF q hq).1).1 hpq
  rw [this]; exact (hF q hq).2

theorem usig_largeOK {r : ℝ} (hr4 : 4 ≤ r) (hr : r ≤ 108 / 25) {q : ℕ} (hq : q.Prime)
    (h19 : 19 < q) : LargeOK (unitarySigma (-r)) q := by
  have hf := unitarySigma_isMul (-r)
  have h4 := usig_localBound4 hr4
  have hb := bdd_of_localBound4 hf h4
  have hr0 : (0 : ℝ) < r := by linarith
  have h23 : 23 ≤ q := by
    by_contra hlt
    have : q = 20 ∨ q = 21 ∨ q = 22 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at hq
  obtain ⟨F, hF, hsum⟩ := density hr0 hr hq h23
  have hc0 := uc_pos r hq
  have htail : 1 + (q : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) q := by
    calc 1 + (q : ℝ) ^ (-r) ≤ 1 + ∑ q' ∈ F, (q' : ℝ) ^ (-r) := by linarith
      _ ≤ ∏ q' ∈ F, (1 + (q' : ℝ) ^ (-r)) :=
          unitary_one_add_sum_le_prod F _ (fun i hi => (uc_pos r (hF i hi).1).le)
      _ = unitarySigma (-r) (∏ q' ∈ F, q') :=
          (usig_prod_primes r F fun q' hq' => (hF q' hq').1).symm
      _ ≤ tail (unitarySigma (-r)) q := le_tail hb (unitary_rough_prod_primes F hF)
  have hpred : tail (unitarySigma (-r)) (q - 1) ≤
      (1 + (q : ℝ) ^ (-r)) * tail (unitarySigma (-r)) q :=
    tail_pred_le hf hb hq (usig_prime_pow_le hr0 hq)
  have hT1 : 1 ≤ tail (unitarySigma (-r)) q := one_le_tail hf hb q
  intro v hv1 hv ρ hρ
  by_cases hvt : v ≤ tail (unitarySigma (-r)) q
  · refine ⟨0, ?_, ?_⟩
    · rw [usig_pow_zero]; exact hv1
    · rw [usig_pow_zero, one_mul]
      nlinarith
  · have hvt' := not_le.1 hvt
    refine ⟨1, ?_, ?_⟩
    · rw [pow_one, usig_prime r hq]; linarith
    · rw [pow_one, usig_prime r hq]
      have h0 : 0 ≤ (1 + (q : ℝ) ^ (-r)) * tail (unitarySigma (-r)) q := by positivity
      nlinarith


/-! ### The tail bounds -/

theorem utail_bounds {r : ℝ} (hr4 : 4 ≤ r) {S X : ℕ} (hS : 0 < S) (hX : 19 ≤ X)
    {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    (hmem : ∀ q : ℕ, q ∈ tbl.map Prod.fst ↔ (q.Prime ∧ 19 < q ∧ q ≤ X))
    (hL : ∀ qL ∈ tbl, (qL.2 : ℝ) ≤ S * (qL.1 : ℝ) ^ (-r) ∧
      (S : ℝ) * (qL.1 : ℝ) ^ (-r) ≤ qL.2 + 1)
    {tLo tHi : ℕ} (h : uTailOK S X tbl tLo tHi = true) :
    (tLo : ℝ) ≤ S * tail (unitarySigma (-r)) 19 ∧
      (S : ℝ) * tail (unitarySigma (-r)) 19 ≤ tHi := by
  have hf := unitarySigma_isMul (-r)
  have h4 := usig_localBound4 hr4
  have hb := bdd_of_localBound4 hf h4
  have hr0 : (0 : ℝ) < r := by linarith
  simp only [uTailOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hprod := prod_primes_eq_tbl hnd hmem (fun q => 1 + (q : ℝ) ^ (-r))
  obtain ⟨hlo, hhi⟩ := list_prod_bounds hSR tbl (fun q => 1 + (q : ℝ) ^ (-r))
    (fun qL => S + qL.2) (fun qL => S + qL.2 + 1) (by
      intro qL hqL
      obtain ⟨hl, hu⟩ := hL qL hqL
      push_cast
      constructor <;> nlinarith)
  have hFprime : ∀ q ∈ (Finset.Ioc 19 X).filter Nat.Prime, q.Prime ∧ 19 < q := fun q hq =>
    ⟨(Finset.mem_filter.1 hq).2, (Finset.mem_Ioc.1 (Finset.mem_filter.1 hq).1).1⟩
  have hG0 : 0 ≤ (tbl.map fun qL => (fun q : ℕ => 1 + (q : ℝ) ^ (-r)) qL.1).prod := by
    rw [← hprod]
    exact Finset.prod_nonneg fun q hq => by
      have := uc_pos r (hFprime q hq).1
      linarith
  have hGT : (tbl.map fun qL => (fun q : ℕ => 1 + (q : ℝ) ^ (-r)) qL.1).prod ≤
      tail (unitarySigma (-r)) 19 := by
    rw [← hprod, ← usig_prod_primes r _ fun q hq => (hFprime q hq).1]
    exact le_tail hb (unitary_rough_prod_primes _ hFprime)
  have hTG : tail (unitarySigma (-r)) 19 ≤
      (tbl.map fun qL => (fun q : ℕ => 1 + (q : ℝ) ^ (-r)) qL.1).prod *
        (1 + 1 / (X : ℝ) ^ 3) := by
    have hle := tail_le_prod hf hb (fun q => 1 + (q : ℝ) ^ (-r))
      (fun q hq e => usig_prime_pow_le hr0 hq e) hX
    rw [hprod] at hle
    have hX1 := tail_le_of_localBound4 hf h4 (X := X) (by omega)
    exact hle.trans (mul_le_mul_of_nonneg_left hX1 hG0)
  set G := (tbl.map fun qL => (fun q : ℕ => 1 + (q : ℝ) ^ (-r)) qL.1).prod with hG
  set T := tail (unitarySigma (-r)) 19 with hT
  have hSn : (0 : ℝ) < (S : ℝ) ^ tbl.length := pow_pos hSR _
  constructor
  · have h1' : ((tLo * S ^ tbl.length : ℕ) : ℝ) ≤
        ((S * (tbl.map fun qL => S + qL.2).prod : ℕ) : ℝ) := Nat.cast_le.2 h1
    simp only [Nat.cast_mul, Nat.cast_pow] at h1'
    have h3 : (tLo : ℝ) * (S : ℝ) ^ tbl.length ≤ (S * T) * (S : ℝ) ^ tbl.length := by
      calc (tLo : ℝ) * (S : ℝ) ^ tbl.length
          ≤ S * (((tbl.map fun qL => S + qL.2).prod : ℕ) : ℝ) := h1'
        _ ≤ S * ((S : ℝ) ^ tbl.length * G) := mul_le_mul_of_nonneg_left hlo hSR.le
        _ ≤ S * ((S : ℝ) ^ tbl.length * T) := by gcongr
        _ = (S * T) * (S : ℝ) ^ tbl.length := by ring
    exact le_of_mul_le_mul_right h3 hSn
  · have h2' : ((S * (tbl.map fun qL => S + qL.2 + 1).prod * (X ^ 3 + 1) : ℕ) : ℝ) ≤
        ((tHi * S ^ tbl.length * X ^ 3 : ℕ) : ℝ) := Nat.cast_le.2 h2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h2'
    have hXR : (0 : ℝ) < (X : ℝ) ^ 3 := by
      have : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      positivity
    have h3 : (S * T) * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3) ≤
        (tHi : ℝ) * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3) := by
      calc (S * T) * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3)
          ≤ (S * (G * (1 + 1 / (X : ℝ) ^ 3))) * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3) := by
            gcongr
        _ = S * ((S : ℝ) ^ tbl.length * G) * ((X : ℝ) ^ 3 + 1) := by
            field_simp
        _ ≤ S * (((tbl.map fun qL => S + qL.2 + 1).prod : ℕ) : ℝ) * ((X : ℝ) ^ 3 + 1) := by
            gcongr
        _ ≤ (tHi : ℝ) * (S : ℝ) ^ tbl.length * (X : ℝ) ^ 3 := h2'
        _ = (tHi : ℝ) * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3) := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)


/-! ### The options of a small prime -/

/-- The real options of a small prime in the unitary case, in terms of `c = p^(-r)`: the block
`{0} ∪ {e ≥ A}`, giving the interval `[1, 1 + c^A]`, and the singletons `e = 1, …, A - 1`. -/
noncomputable def uOptsR (c : ℝ) (A : ℕ) : List (ℝ × ℝ) :=
  (1, 1 + c ^ A) :: (List.range (A - 1)).map fun i => (1 + c ^ (i + 1), 1 + c ^ (i + 1))

theorem uPrimeOK_sound {a b S tLo p : ℕ} {Ls : List ℕ} (hb : 0 < b) (hp : p.Prime)
    (h : uPrimeOK a b S tLo p Ls = true) :
    2 ≤ Ls.length ∧
    (∀ j < Ls.length, (Ls.getD j 0 : ℝ) ≤ S * ((p : ℝ) ^ (-((a : ℝ) / b))) ^ (j + 1) ∧
      (S : ℝ) * ((p : ℝ) ^ (-((a : ℝ) / b))) ^ (j + 1) ≤ Ls.getD j 0 + 1) ∧
    (S + Ls.getD (Ls.length - 2) 0 + 1) * S ≤ (S + Ls.getD (Ls.length - 1) 0) * tLo := by
  simp only [uPrimeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hlen, hall⟩, hchk⟩ := h
  refine ⟨hlen, fun j hj => ?_, hchk⟩
  have := lOK_sound hb (pow_pos hp.pos (j + 1)) (hall j hj)
  rwa [ucast_pow_rpow] at this

theorem uOpts_isBnd {c : ℝ} {S : ℕ} {Ls : List ℕ} (hS : 0 < S) (hc0 : 0 < c)
    (hlen : 2 ≤ Ls.length)
    (hL : ∀ j < Ls.length, (Ls.getD j 0 : ℝ) ≤ S * c ^ (j + 1) ∧
      (S : ℝ) * c ^ (j + 1) ≤ Ls.getD j 0 + 1) :
    List.Forall₂ (IsBnd (S : ℝ)) (uOptsR c (Ls.length - 1)) (uOptsB S Ls) := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  unfold uOptsR uOptsB
  refine List.Forall₂.cons ?_ ?_
  · obtain ⟨h1, h2⟩ := hL (Ls.length - 2) (by omega)
    have e : Ls.length - 2 + 1 = Ls.length - 1 := by omega
    rw [e] at h1 h2
    have hpw : 0 < c ^ (Ls.length - 1) := pow_pos hc0 _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (1 : ℝ) ≤ 1 + c ^ (Ls.length - 1)
      linarith
    · change ((S : ℕ) : ℝ) ≤ S * 1
      simp
    · change (S : ℝ) * 1 ≤ S
      simp
    · change ((S + Ls.getD (Ls.length - 2) 0 : ℕ) : ℝ) ≤ S * (1 + c ^ (Ls.length - 1))
      push_cast
      nlinarith
    · change (S : ℝ) * (1 + c ^ (Ls.length - 1)) ≤ ((S + Ls.getD (Ls.length - 2) 0 + 1 : ℕ) : ℝ)
      push_cast
      nlinarith
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
    refine ⟨by rw [List.length_range, List.length_take]; omega, fun i h₁ h₂ => ?_⟩
    simp only [List.length_range] at h₁
    obtain ⟨h1, h2⟩ := hL i (by omega)
    have hi : i < Ls.length := by omega
    have hget : (Ls.take (Ls.length - 2)).get ⟨i, h₂⟩ = Ls.getD i 0 := by
      rw [List.getD_eq_getElem _ _ hi]
      simp
    have hget' : (List.range (Ls.length - 1 - 1)).get ⟨i, by simpa using h₁⟩ = i := by
      simp
    rw [hget, hget']
    have hpw : 0 < c ^ (i + 1) := pow_pos hc0 _
    refine ⟨le_refl _, ?_, ?_, ?_, ?_⟩
    · change ((S + Ls.getD i 0 : ℕ) : ℝ) ≤ S * (1 + c ^ (i + 1))
      push_cast
      nlinarith
    · change (S : ℝ) * (1 + c ^ (i + 1)) ≤ ((S + Ls.getD i 0 + 1 : ℕ) : ℝ)
      push_cast
      nlinarith
    · change ((S + Ls.getD i 0 : ℕ) : ℝ) ≤ S * (1 + c ^ (i + 1))
      push_cast
      nlinarith
    · change (S : ℝ) * (1 + c ^ (i + 1)) ≤ ((S + Ls.getD i 0 + 1 : ℕ) : ℝ)
      push_cast
      nlinarith

/-- The merge inequality at `e = A` from the integer check. -/
theorem umerge_of_check {c T : ℝ} {S tLo LA LA1 A : ℕ} (hS : 0 < S) (hT : 1 ≤ T)
    (htl : (tLo : ℝ) ≤ S * T)
    (h1 : (S : ℝ) * c ^ A ≤ LA + 1) (h2 : (LA1 : ℝ) ≤ S * c ^ (A + 1))
    (hchk : (S + LA + 1) * S ≤ (S + LA1) * tLo) :
    1 + c ^ A ≤ (1 + c ^ (A + 1)) * T := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hchk' : ((S : ℝ) + LA + 1) * S ≤ ((S : ℝ) + LA1) * tLo := by exact_mod_cast hchk
  have hLA1 : (0 : ℝ) ≤ LA1 := Nat.cast_nonneg _
  have hST : 0 ≤ (S : ℝ) * T := by positivity
  have h3 : (1 + c ^ A) * ((S : ℝ) * S) ≤ ((1 + c ^ (A + 1)) * T) * ((S : ℝ) * S) := by
    calc (1 + c ^ A) * ((S : ℝ) * S) = (S + S * c ^ A) * S := by ring
      _ ≤ ((S : ℝ) + LA + 1) * S := mul_le_mul_of_nonneg_right (by linarith) hSR.le
      _ ≤ ((S : ℝ) + LA1) * tLo := hchk'
      _ ≤ ((S : ℝ) + LA1) * (S * T) := by gcongr
      _ ≤ ((S : ℝ) + S * c ^ (A + 1)) * (S * T) := by gcongr
      _ = ((1 + c ^ (A + 1)) * T) * ((S : ℝ) * S) := by ring
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- The merge inequality propagates from `A` to all `e ≥ A`. -/
theorem umerge_mono {c T : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {A : ℕ}
    (hmerge : 1 + c ^ A ≤ (1 + c ^ (A + 1)) * T) {e : ℕ} (he : A ≤ e) :
    1 + c ^ e ≤ (1 + c ^ (e + 1)) * T := by
  have hx0 : 0 < c ^ e := pow_pos hc0 e
  have hx : c ^ e ≤ c ^ A := pow_le_pow_of_le_one hc0.le hc1.le he
  have hA0 : 0 < c ^ A := pow_pos hc0 A
  rw [pow_succ] at hmerge ⊢
  have key : (1 + c ^ e) * (1 + c ^ A * c) ≤ (1 + c ^ A) * (1 + c ^ e * c) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hc1.le)]
  have h3 : (1 + c ^ e) * (1 + c ^ A * c) ≤ ((1 + c ^ e * c) * T) * (1 + c ^ A * c) := by
    calc (1 + c ^ e) * (1 + c ^ A * c) ≤ (1 + c ^ A) * (1 + c ^ e * c) := key
      _ ≤ ((1 + c ^ A * c) * T) * (1 + c ^ e * c) := by gcongr
      _ = ((1 + c ^ e * c) * T) * (1 + c ^ A * c) := by ring
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- Filling the block `[1, (1 + c^A) * Y]` above `Y`. -/
theorem ublock_fill {c T : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {A : ℕ}
    (hmerge : 1 + c ^ A ≤ (1 + c ^ (A + 1)) * T) (hT : 1 ≤ T) {Y : ℝ} (hY : T ≤ Y)
    {v : ℝ} (hYv : Y < v) (hv : v ≤ (1 + c ^ A) * Y) :
    ∃ e : ℕ, A ≤ e ∧ 1 + c ^ e ≤ v ∧ v ≤ (1 + c ^ e) * Y := by
  have hY0 : 0 < Y := by linarith
  have hex : ∃ e : ℕ, A ≤ e ∧ (1 + c ^ (e + 1)) * Y < v := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < (v - Y) / Y from div_pos (by linarith) hY0) hc1
    refine ⟨max n A, le_max_right _ _, ?_⟩
    have h1 : c ^ (max n A + 1) ≤ c ^ n :=
      pow_le_pow_of_le_one hc0.le hc1.le (by have := le_max_left n A; omega)
    have h2 : c ^ (max n A + 1) * Y < v - Y := by
      calc c ^ (max n A + 1) * Y ≤ c ^ n * Y := by gcongr
        _ < (v - Y) / Y * Y := by gcongr
        _ = v - Y := div_mul_cancel₀ _ hY0.ne'
    nlinarith
  classical
  obtain ⟨heA, hev⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, heA, ?_, ?_⟩
  · have h1 := umerge_mono hc0 hc1 hmerge heA
    have h2 : (1 + c ^ (Nat.find hex + 1)) * T ≤ (1 + c ^ (Nat.find hex + 1)) * Y := by
      have : 0 < c ^ (Nat.find hex + 1) := pow_pos hc0 _
      gcongr
    linarith
  · rcases Nat.eq_or_lt_of_le heA with h | h
    · rw [← h]; exact hv
    · have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      have hnot : ¬ ((1 + c ^ (Nat.find hex - 1 + 1)) * Y < v) :=
        fun hlt => hmin ⟨by omega, hlt⟩
      have e1 : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e1] at hnot
      exact not_lt.1 hnot

/-- Validity of the options of a small prime. -/
theorem uOpts_valid {f : ℕ → ℝ} {P p : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hf0 : f (p ^ 0) = 1) (hfe : ∀ e : ℕ, 0 < e → f (p ^ e) = 1 + c ^ e)
    (hT1 : 1 ≤ tail f P) {A : ℕ} (hA : 1 ≤ A)
    (hmerge : 1 + c ^ A ≤ (1 + c ^ (A + 1)) * tail f P) :
    OptsValid f P p (uOptsR c A) := by
  have hmem : ∀ o ∈ uOptsR c A, o = (1, 1 + c ^ A) ∨
      ∃ i, i + 1 < A ∧ o = (1 + c ^ (i + 1), 1 + c ^ (i + 1)) := by
    intro o ho
    simp only [uOptsR, List.mem_cons, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨i, hi, rfl⟩
    · left; rfl
    · right; exact ⟨i, by omega, rfl⟩
  have hhead : (1, 1 + c ^ A) ∈ uOptsR c A := by simp [uOptsR]
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    rcases hmem o ho with rfl | ⟨i, hi, rfl⟩
    · have := pow_pos hc0 A
      exact ⟨one_pos, by change (1 : ℝ) ≤ 1 + c ^ A; linarith⟩
    · have := pow_pos hc0 (i + 1)
      exact ⟨by change (0 : ℝ) < 1 + c ^ (i + 1); linarith, le_refl _⟩
  · intro e
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      have := pow_pos hc0 A
      refine ⟨(1, 1 + c ^ A), hhead, ?_, ?_⟩
      · rw [hf0]
      · rw [hf0]; change (1 : ℝ) ≤ 1 + c ^ A; linarith
    · rw [hfe e he]
      by_cases heA : e < A
      · refine ⟨(1 + c ^ e, 1 + c ^ e), ?_, le_refl _, le_refl _⟩
        simp only [uOptsR, List.mem_cons, List.mem_map, List.mem_range]
        right
        refine ⟨e - 1, by omega, ?_⟩
        have : e - 1 + 1 = e := by omega
        rw [this]
      · refine ⟨(1, 1 + c ^ A), hhead, ?_, ?_⟩
        · have := pow_pos hc0 e
          change (1 : ℝ) ≤ 1 + c ^ e
          linarith
        · change 1 + c ^ e ≤ 1 + c ^ A
          have := pow_le_pow_of_le_one hc0.le hc1.le (not_lt.1 heA)
          linarith
  · intro o ho Y hY v hv1 hv2 ρ hρ
    have hY1 : 1 ≤ Y := hT1.trans hY
    rcases hmem o ho with rfl | ⟨i, hi, rfl⟩
    · by_cases hvY : v ≤ Y
      · refine ⟨0, ?_, ?_⟩
        · rw [hf0]; exact hv1
        · rw [hf0, one_mul]; nlinarith
      · obtain ⟨e, heA, he1, he2⟩ := ublock_fill hc0 hc1 hmerge hT1 hY (not_le.1 hvY) hv2
        have hpw := pow_pos hc0 e
        refine ⟨e, ?_, ?_⟩
        · rw [hfe e (by omega)]; exact he1
        · rw [hfe e (by omega)]
          have : 0 ≤ (1 + c ^ e) * Y := by positivity
          nlinarith
    · have hpw := pow_pos hc0 (i + 1)
      refine ⟨i + 1, ?_, ?_⟩
      · rw [hfe (i + 1) (by omega)]; exact hv1
      · rw [hfe (i + 1) (by omega)]
        have : 0 ≤ (1 + c ^ (i + 1)) * Y := by positivity
        have hv2' : v ≤ (1 + c ^ (i + 1)) * Y := hv2
        nlinarith


/-! ### Assembling the options of all small primes -/

theorem unitary_forall₂_zipWith_right {α β γ : Type*} {R : α → γ → Prop} {F : α → β → γ} :
    ∀ {ps : List α} {Ls : List β}, ps.length = Ls.length →
      (∀ pl ∈ List.zip ps Ls, R pl.1 (F pl.1 pl.2)) → List.Forall₂ R ps (List.zipWith F ps Ls)
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | p :: ps, L :: Ls, hlen, h => by
      rw [List.zipWith_cons_cons]
      exact List.Forall₂.cons (h (p, L) (by simp))
        (unitary_forall₂_zipWith_right (by simpa using hlen) fun pl hpl => h pl (by simp [hpl]))

theorem unitary_forall₂_zipWith_map {α β γ δ : Type*} {R : γ → δ → Prop} {F : α → β → γ}
    {G : β → δ} :
    ∀ {ps : List α} {Ls : List β}, ps.length = Ls.length →
      (∀ pl ∈ List.zip ps Ls, R (F pl.1 pl.2) (G pl.2)) →
      List.Forall₂ R (List.zipWith F ps Ls) (Ls.map G)
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | p :: ps, L :: Ls, hlen, h => by
      rw [List.zipWith_cons_cons, List.map_cons]
      exact List.Forall₂.cons (h (p, L) (by simp))
        (unitary_forall₂_zipWith_map (by simpa using hlen) fun pl hpl => h pl (by simp [hpl]))

/-- The real options of all the small primes. -/
noncomputable def uOptsAll (r : ℝ) (small : List (List ℕ)) : List (List (ℝ × ℝ)) :=
  List.zipWith (fun (p : ℕ) (Ls : List ℕ) => uOptsR ((p : ℝ) ^ (-r)) (Ls.length - 1))
    smallPrimes small

theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime ∧ p ≤ 19 := by
  intro p hp
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem smallPrimes_all : ∀ p : ℕ, p.Prime → p ≤ 19 → p ∈ smallPrimes := by
  intro p hp hle
  interval_cases p <;> first | (simp [smallPrimes]; done) | (exfalso; revert hp; norm_num)

/-! ### Soundness of the certificate -/

/-- **Soundness.** If the certificate check succeeds for `r = a/b ∈ [4, 108/25]`, then the closure
of the range of `σ*_{-r}` has exactly `c.N` connected components. -/
theorem UCert.sound (a b : ℕ) (c : UCert) (hb : 0 < b) (h4 : 4 * b ≤ a) (hr : 25 * a ≤ 108 * b)
    (h : c.check a b = true) :
    numComponents (closure (posRange (unitarySigma (-((a : ℝ) / b))))) = c.N := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hr4 : (4 : ℝ) ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ hbR]
    exact_mod_cast h4
  have hr108 : (a : ℝ) / b ≤ 108 / 25 := by
    rw [div_le_div_iff₀ hbR (by norm_num)]
    exact_mod_cast (by omega : a * 25 ≤ 108 * b)
  have hr0 : (0 : ℝ) < (a : ℝ) / b := by linarith
  have hf := unitarySigma_isMul (-((a : ℝ) / b))
  have hlb := usig_localBound4 hr4
  have hbd := bdd_of_localBound4 hf hlb
  have hsmall := hsmall_of_localBound4 hf hlb
  have hT1 : 1 ≤ tail (unitarySigma (-((a : ℝ) / b))) 19 := one_le_tail hf hbd 19
  simp only [UCert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hS, hX⟩, hlen⟩, hsmallOK⟩, htbl⟩, htail⟩, hcount⟩ := h
  obtain ⟨hnd, hmem, hL⟩ := tblOK_sound hb htbl
  obtain ⟨htl, hth⟩ := utail_bounds hr4 hS hX hnd hmem hL htail
  have hnodup : smallPrimes.Nodup := by decide
  have hlen' : smallPrimes.length = c.small.length := by rw [hlen]; rfl
  have hopts : List.Forall₂ (OptsValid (unitarySigma (-((a : ℝ) / b))) 19) smallPrimes
      (uOptsAll ((a : ℝ) / b) c.small) := by
    refine unitary_forall₂_zipWith_right hlen' fun pl hpl => ?_
    obtain ⟨p, Ls⟩ := pl
    have hp : p.Prime := (smallPrimes_prime p (List.of_mem_zip hpl).1).1
    have hOK : uPrimeOK a b c.S c.tLo p Ls = true := hsmallOK (p, Ls) hpl
    obtain ⟨hlen2, hLs, hchk⟩ := uPrimeOK_sound hb hp hOK
    have hc0 := uc_pos ((a : ℝ) / b) hp
    have hc1 := uc_lt_one hr0 hp
    change OptsValid (unitarySigma (-((a : ℝ) / b))) 19 p
      (uOptsR ((p : ℝ) ^ (-((a : ℝ) / b))) (Ls.length - 1))
    refine uOpts_valid hc0 hc1 (usig_pow_zero _ p) (fun e he => usig_prime_pow _ hp he) hT1
      (by omega) ?_
    obtain ⟨-, hA2⟩ := hLs (Ls.length - 2) (by omega)
    obtain ⟨hA1, -⟩ := hLs (Ls.length - 1) (by omega)
    have e1 : Ls.length - 2 + 1 = Ls.length - 1 := by omega
    rw [e1] at hA2
    exact umerge_of_check hS hT1 htl hA2 hA1 hchk
  have hbnd : List.Forall₂ (List.Forall₂ (IsBnd (c.S : ℝ))) (uOptsAll ((a : ℝ) / b) c.small)
      (c.small.map (uOptsB c.S)) := by
    refine unitary_forall₂_zipWith_map hlen' fun pl hpl => ?_
    obtain ⟨p, Ls⟩ := pl
    have hp : p.Prime := (smallPrimes_prime p (List.of_mem_zip hpl).1).1
    have hOK : uPrimeOK a b c.S c.tLo p Ls = true := hsmallOK (p, Ls) hpl
    obtain ⟨hlen2, hLs, -⟩ := uPrimeOK_sound hb hp hOK
    change List.Forall₂ (IsBnd (c.S : ℝ)) (uOptsR ((p : ℝ) ^ (-((a : ℝ) / b))) (Ls.length - 1))
      (uOptsB c.S Ls)
    exact uOpts_isBnd hS (uc_pos _ hp) hlen2 hLs
  have hlarge : ∀ q : ℕ, q.Prime → 19 < q → LargeOK (unitarySigma (-((a : ℝ) / b))) q :=
    fun q hq h19 => usig_largeOK hr4 hr108 hq h19
  rw [closure_posRange_eq hf hbd hnodup smallPrimes_prime smallPrimes_all hopts hlarge hsmall]
  exact count_sound hS hbnd hT1 htl hth hcount

end DivRanges
