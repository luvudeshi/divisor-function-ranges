/-
Squarefree arguments.

For a squarefree integer `n` every divisor of `n` is a unitary divisor, so that
`σ_{-r}(n) = σ*_{-r}(n) = ∏_{p ∣ n} (1 + p^(-r))`.  Let `Nsqf t` be the number of connected
components of the closure of `σ*_t({n : n squarefree})`.

* `Nsqf_eq_two_pow_mul`: for an integer `Q` and `r ≥ Q + 1`,
  `Nsqf (-r) = 2^π(Q) * NsqfCore Q (-r)`, where `NsqfCore Q` is the same number for the squarefree
  integers all of whose prime factors exceed `Q`.  (The squarefree integers split into `2^π(Q)`
  classes according to the set of the primes `≤ Q` dividing them; the classes are separated, and
  each class is a homothetic copy of the core.)
* `Nsqf_le_two_pow`: `Nsqf (-r) ≤ 2^π(P)` for `P ≥ 3042` and `4^r ≤ 2P`.
* `Nsqf_eq_one`, `Nsqf_eq_top`: `Nsqf t = 1` for `-1 ≤ t < 0` and `Nsqf t = ⊤` for `t ≥ 0`.
* `Nsqf_value_le_of_not_dvd`: a natural number of the form `Nsqf t` that is not divisible by
  `2^π(Q)` is at most `2^π(max 3042 (4^(Q+1)))`.
* `finite_Nsqf_values_not_dvd`, `exists_odd_not_Nsqf_value`, `Nsqf_values_density_zero`: for every
  `k`, only finitely many natural numbers that are not divisible by `2^k` are values of `Nsqf`;
  there are arbitrarily large odd numbers that are not values; and the set of values has natural
  density zero.
-/
import UnitaryRanges.LargeJumps

namespace DivRanges

open Set

/-! ### Divisors of squarefree numbers -/

/-- A product of distinct primes is squarefree. -/
theorem squarefree_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) :=
  squarefree_prod_of_coprime T (fun p => p)
    (fun i hi j hj hij => (Nat.coprime_primes (hT i hi) (hT j hj)).2 hij)
    fun i hi => (hT i hi).prime.squarefree

/-- Every divisor of a squarefree number is a unitary divisor. -/
theorem udiv_eq_divisors_of_squarefree {n : ℕ} (hn : Squarefree n) : udiv n = n.divisors := by
  ext d
  rw [udiv, Finset.mem_filter]
  refine ⟨fun h => h.1, fun hd => ⟨hd, ?_⟩⟩
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have h : Squarefree (d * (n / d)) := by rwa [Nat.mul_div_cancel' hdvd]
  exact (Nat.squarefree_mul_iff.mp h).1

/-- The divisors `≤ Q` of the product of the elements of `T`. -/
def sqfLe (Q : ℕ) (T : Finset ℕ) : Finset ℕ := (∏ p ∈ T, p).divisors.filter (fun d => d ≤ Q)

/-- The set of the primes `≤ Q` that divide `n`. -/
def primesDvdLe (Q n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => p ≤ Q)

theorem mem_primesDvdLe {Q n p : ℕ} : p ∈ primesDvdLe Q n ↔ p ∈ n.primeFactors ∧ p ≤ Q :=
  Finset.mem_filter

theorem primesDvdLe_mem_powerset (Q n : ℕ) : primesDvdLe Q n ∈ (Nat.primesLE Q).powerset := by
  rw [Finset.mem_powerset]
  intro p hp
  obtain ⟨h1, h2⟩ := mem_primesDvdLe.mp hp
  exact Nat.mem_primesLE.mpr ⟨h2, Nat.prime_of_mem_primeFactors h1⟩

theorem primes_of_mem_powerset {Q : ℕ} {T : Finset ℕ} (hT : T ∈ (Nat.primesLE Q).powerset) :
    ∀ p ∈ T, p ≤ Q ∧ p.Prime :=
  fun _ hp => Nat.mem_primesLE.mp (Finset.mem_powerset.mp hT hp)

/-- For a squarefree `n`, the unitary divisors `≤ Q` of `n` are determined by the set of the
primes `≤ Q` dividing `n`. -/
theorem udivLe_eq_sqfLe {Q n : ℕ} (hn : Squarefree n) :
    udivLe Q n = sqfLe Q (primesDvdLe Q n) := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hprod0 : ∏ p ∈ primesDvdLe Q n, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_primesDvdLe.mp hp).1).ne_zero
  have hprodn : ∏ p ∈ primesDvdLe Q n, p ∣ n := by
    have h := Finset.prod_dvd_prod_of_subset (primesDvdLe Q n) n.primeFactors (fun p => p)
      (Finset.filter_subset _ _)
    rwa [Nat.prod_primeFactors_of_squarefree hn] at h
  ext d
  rw [udivLe, udiv_eq_divisors_of_squarefree hn, sqfLe, Finset.mem_filter, Finset.mem_filter,
    Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdn, -⟩, hdQ⟩
    refine ⟨⟨?_, hprod0⟩, hdQ⟩
    have hd : Squarefree d := Squarefree.squarefree_of_dvd hdn hn
    have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => hn0 (by
      rw [h] at hdn
      exact Nat.eq_zero_of_zero_dvd hdn)
    have h1 : ∏ p ∈ d.primeFactors, p ∣ ∏ p ∈ primesDvdLe Q n, p := by
      refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
      refine mem_primesDvdLe.mpr ⟨Nat.primeFactors_mono hdn hn0 hp, ?_⟩
      exact (Nat.le_of_dvd hdpos (Nat.dvd_of_mem_primeFactors hp)).trans hdQ
    rwa [Nat.prod_primeFactors_of_squarefree hd] at h1
  · rintro ⟨⟨hd, -⟩, hdQ⟩
    exact ⟨⟨hd.trans hprodn, hn0⟩, hdQ⟩

/-- A set `T` of primes `≤ Q` is recovered from `sqfLe Q T`. -/
theorem filter_prime_sqfLe {Q : ℕ} {T : Finset ℕ} (hT : T ∈ (Nat.primesLE Q).powerset) :
    (sqfLe Q T).filter Nat.Prime = T := by
  have hT' := primes_of_mem_powerset hT
  have hprod0 : ∏ p ∈ T, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT' p hp).2.ne_zero
  ext p
  rw [Finset.mem_filter, sqfLe, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨hdvd, -⟩, -⟩, hp⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    rw [(Nat.prime_dvd_prime_iff_eq hp (hT' q hq).2).1 hpq]
    exact hq
  · intro hp
    exact ⟨⟨⟨Finset.dvd_prod_of_mem _ hp, hprod0⟩, (hT' p hp).1⟩, (hT' p hp).2⟩

theorem sqfLe_injOn (Q : ℕ) {T T' : Finset ℕ} (hT : T ∈ (Nat.primesLE Q).powerset)
    (hT' : T' ∈ (Nat.primesLE Q).powerset) (h : sqfLe Q T = sqfLe Q T') : T = T' := by
  rw [← filter_prime_sqfLe hT, ← filter_prime_sqfLe hT', h]

/-- For a squarefree `n`, the primes among the unitary divisors `≤ Q` of `n` are the primes `≤ Q`
that divide `n`. -/
theorem filter_prime_udivLe {Q n : ℕ} (hn : Squarefree n) :
    (udivLe Q n).filter Nat.Prime = primesDvdLe Q n := by
  rw [udivLe_eq_sqfLe hn]
  exact filter_prime_sqfLe (primesDvdLe_mem_powerset Q n)

/-- For squarefree `n` and `n'`, the sets of the unitary divisors `≤ Q` agree if and only if the
sets of the prime divisors `≤ Q` agree. -/
theorem udivLe_eq_iff_of_squarefree {Q n n' : ℕ} (hn : Squarefree n) (hn' : Squarefree n') :
    udivLe Q n = udivLe Q n' ↔ primesDvdLe Q n = primesDvdLe Q n' := by
  rw [udivLe_eq_sqfLe hn, udivLe_eq_sqfLe hn']
  constructor
  · exact sqfLe_injOn Q (primesDvdLe_mem_powerset Q n) (primesDvdLe_mem_powerset Q n')
  · intro h
    rw [h]

/-! ### The classes -/

/-- The squarefree integers all of whose prime factors are greater than `Q`. -/
def sqfCore (Q : ℕ) : Set ℕ := {m | Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → Q < p}

theorem one_mem_sqfCore (Q : ℕ) : 1 ∈ sqfCore Q :=
  ⟨squarefree_one, fun _ hp h => absurd (Nat.le_of_dvd one_pos h) (not_le.mpr hp.one_lt)⟩

/-- The squarefree integers `n` such that the primes `≤ Q` dividing `n` are exactly the elements
of `T` are the numbers `(∏_{p ∈ T} p) * m` with `m` in the core. -/
theorem sqf_class_eq {Q : ℕ} {T : Finset ℕ} (hT : T ∈ (Nat.primesLE Q).powerset) :
    {n : ℕ | n ∈ {n : ℕ | Squarefree n} ∧ primesDvdLe Q n = T} =
      (fun m => (∏ p ∈ T, p) * m) '' sqfCore Q := by
  have hT' := primes_of_mem_powerset hT
  ext n
  constructor
  · rintro ⟨hn, hTn⟩
    have hn' : Squarefree n := hn
    have hsplit : (∏ p ∈ primesDvdLe Q n, p) *
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ Q), p = n := by
      rw [primesDvdLe, Finset.prod_filter_mul_prod_filter_not,
        Nat.prod_primeFactors_of_squarefree hn']
    refine ⟨∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ Q), p, ⟨?_, ?_⟩, ?_⟩
    · exact Squarefree.squarefree_of_dvd (Dvd.intro_left _ hsplit) hn'
    · intro p hp hdvd
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      rw [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq1)).1 hpq]
      exact not_le.mp hq2
    · change (∏ p ∈ T, p) * _ = n
      rw [← hTn]
      exact hsplit
  · rintro ⟨m, ⟨hm, hrough⟩, rfl⟩
    have hm0 : m ≠ 0 := hm.ne_zero
    have hprod0 : ∏ p ∈ T, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT' p hp).2.ne_zero
    have hcop : Nat.Coprime (∏ p ∈ T, p) m := Nat.Coprime.prod_left fun p hp =>
      (Nat.Prime.coprime_iff_not_dvd (hT' p hp).2).mpr fun hdvd =>
        absurd (hrough p (hT' p hp).2 hdvd) (not_lt.mpr (hT' p hp).1)
    refine ⟨?_, ?_⟩
    · exact Nat.squarefree_mul_iff.mpr
        ⟨hcop, squarefree_prod_primes T fun p hp => (hT' p hp).2, hm⟩
    · ext p
      rw [mem_primesDvdLe, Nat.primeFactors_mul hprod0 hm0, Finset.mem_union,
        Nat.primeFactors_prod fun p hp => (hT' p hp).2]
      constructor
      · rintro ⟨h | h, hpQ⟩
        · exact h
        · exact absurd (hrough p (Nat.prime_of_mem_primeFactors h)
            (Nat.dvd_of_mem_primeFactors h)) (not_lt.mpr hpQ)
      · intro hp
        exact ⟨Or.inl hp, (hT' p hp).1⟩

/-- The number of connected components of the closure of the set of the values of `σ*_t` (which
are also the values of `σ_t`) at the squarefree integers. -/
noncomputable def Nsqf (t : ℝ) : ℕ∞ :=
  numComponents (closure (unitarySigma t '' {n : ℕ | Squarefree n}))

/-- The same number for the squarefree integers all of whose prime factors exceed `Q`. -/
noncomputable def NsqfCore (Q : ℕ) (t : ℝ) : ℕ∞ :=
  numComponents (closure (unitarySigma t '' sqfCore Q))

/-- Every class is a homothetic copy of the core. -/
theorem numComponents_sqf_class {Q : ℕ} {T : Finset ℕ} (hT : T ∈ (Nat.primesLE Q).powerset)
    (t : ℝ) :
    numComponents (closure (unitarySigma t ''
      {n : ℕ | n ∈ {n : ℕ | Squarefree n} ∧ primesDvdLe Q n = T})) = NsqfCore Q t := by
  have hT' := primes_of_mem_powerset hT
  have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hT' p hp).2.pos
  have hc : 0 < unitarySigma t (∏ p ∈ T, p) := by
    have := (unitarySigma_isMul t).one_le _ hpos
    linarith
  have himg : unitarySigma t '' ((fun m => (∏ p ∈ T, p) * m) '' sqfCore Q) =
      (fun x => unitarySigma t (∏ p ∈ T, p) * x) '' (unitarySigma t '' sqfCore Q) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun m hm => ?_
    refine (unitarySigma_isMul t).map_mul _ _ (Nat.Coprime.prod_left fun p hp => ?_)
    exact (Nat.Prime.coprime_iff_not_dvd (hT' p hp).2).mpr fun hdvd =>
      absurd (hm.2 p (hT' p hp).2 hdvd) (not_lt.mpr (hT' p hp).1)
  unfold NsqfCore
  rw [sqf_class_eq hT, himg, closure_image_mul _ hc.ne', numComponents_image_mul _ hc]

/-- **Squarefree arguments: the doubling theorem.**  Let `Q` be an integer and `r ≥ Q + 1`.  Then
the number of connected components of the closure of `σ*_{-r}({n squarefree})` is `2^π(Q)` times
the corresponding number for the squarefree integers all of whose prime factors exceed `Q`. -/
theorem Nsqf_eq_two_pow_mul {Q : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) :
    Nsqf (-r) = 2 ^ Nat.primeCounting Q * NsqfCore Q (-r) := by
  obtain ⟨δ, hδ, h⟩ := exists_sep_const Q hQr
  have key : Nsqf (-r) = ∑ T ∈ (Nat.primesLE Q).powerset,
      numComponents (closure (unitarySigma (-r) ''
        {n : ℕ | n ∈ {n : ℕ | Squarefree n} ∧ primesDvdLe Q n = T})) := by
    refine numComponents_closure_image_eq_sum _ (primesDvdLe Q) _ _
      (fun n _ => primesDvdLe_mem_powerset Q n) hδ ?_
    intro T hT T' hT' hne
    have hab : sqfLe Q T ≠ sqfLe Q T' := fun heq => hne (sqfLe_injOn Q hT hT' heq)
    rcases usig_class_sep hr h hab with h1 | h1
    · left
      intro n hn n' hn' hκ hκ'
      exact h1 n n' (by rw [udivLe_eq_sqfLe hn, hκ]) (by rw [udivLe_eq_sqfLe hn', hκ'])
    · right
      intro n hn n' hn' hκ hκ'
      exact h1 n n' (by rw [udivLe_eq_sqfLe hn, hκ]) (by rw [udivLe_eq_sqfLe hn', hκ'])
  rw [key]
  calc ∑ T ∈ (Nat.primesLE Q).powerset,
        numComponents (closure (unitarySigma (-r) ''
          {n : ℕ | n ∈ {n : ℕ | Squarefree n} ∧ primesDvdLe Q n = T}))
      = ∑ _T ∈ (Nat.primesLE Q).powerset, NsqfCore Q (-r) :=
        Finset.sum_congr rfl fun T hT => numComponents_sqf_class hT (-r)
    _ = 2 ^ Nat.primeCounting Q * NsqfCore Q (-r) := by
        rw [Finset.sum_const, Finset.card_powerset, Nat.primesLE_card_eq_primeCounting,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem one_le_NsqfCore (Q : ℕ) (t : ℝ) : 1 ≤ NsqfCore Q t :=
  one_le_numComponents_of_mem (subset_closure ⟨1, one_mem_sqfCore Q, rfl⟩)

/-- A lower bound: `Nsqf (-r) ≥ 2^π(Q)` for `r ≥ Q + 1`. -/
theorem two_pow_primeCounting_le_Nsqf {Q : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) :
    2 ^ Nat.primeCounting Q ≤ Nsqf (-r) := by
  rw [Nsqf_eq_two_pow_mul hr hQr]
  calc (2 : ℕ∞) ^ Nat.primeCounting Q = 2 ^ Nat.primeCounting Q * 1 := (mul_one _).symm
    _ ≤ 2 ^ Nat.primeCounting Q * NsqfCore Q (-r) :=
        mul_le_mul_of_nonneg_left (one_le_NsqfCore Q (-r)) zero_le

/-- If `Nsqf (-r)` is the natural number `m` and `r ≥ Q + 1`, then `2^π(Q)` divides `m`. -/
theorem two_pow_primeCounting_dvd {Q m : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r)
    (hm : Nsqf (-r) = m) : 2 ^ Nat.primeCounting Q ∣ m := by
  rw [Nsqf_eq_two_pow_mul hr hQr] at hm
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℕ∞) = NsqfCore Q (-r) := by
    refine ENat.ne_top_iff_exists.mp fun htop => ?_
    rw [htop, ENat.mul_top (pow_ne_zero _ two_ne_zero)] at hm
    exact ENat.top_ne_natCast m hm
  rw [← hj] at hm
  refine ⟨j, ?_⟩
  exact_mod_cast hm.symm

/-! ### The upper bound -/

/-- The multiplicative function `n ↦ ∏_{p ∣ n} (1 + p^t)`; its values are the values of `σ*_t` at
the squarefree integers. -/
noncomputable def sqfSigma (t : ℝ) (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ t)

theorem usig_prod_primes' (t : ℝ) (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime) :
    unitarySigma t (∏ q ∈ F, q) = ∏ q ∈ F, (1 + (q : ℝ) ^ t) := by
  have h := usig_prod_primes (-t) F hF
  rwa [neg_neg] at h

theorem sqfSigma_eq_usig_rad (t : ℝ) (n : ℕ) :
    sqfSigma t n = unitarySigma t (∏ p ∈ n.primeFactors, p) :=
  (usig_prod_primes' t _ fun _ hq => Nat.prime_of_mem_primeFactors hq).symm

theorem sqfSigma_of_squarefree (t : ℝ) {n : ℕ} (hn : Squarefree n) :
    sqfSigma t n = unitarySigma t n := by
  rw [sqfSigma_eq_usig_rad, Nat.prod_primeFactors_of_squarefree hn]

/-- The range of `sqfSigma t` is the set of the values of `σ*_t` at the squarefree integers. -/
theorem posRange_sqfSigma (t : ℝ) :
    posRange (sqfSigma t) = unitarySigma t '' {n : ℕ | Squarefree n} := by
  ext x
  constructor
  · rintro ⟨n, -, rfl⟩
    exact ⟨∏ p ∈ n.primeFactors, p,
      squarefree_prod_primes _ fun _ hq => Nat.prime_of_mem_primeFactors hq,
      (sqfSigma_eq_usig_rad t n).symm⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, Nat.pos_of_ne_zero (Squarefree.ne_zero hn), sqfSigma_of_squarefree t hn⟩

theorem sqfSigma_isMul (t : ℝ) : IsMul (sqfSigma t) where
  map_one := by simp [sqfSigma]
  map_mul := fun a b hab => by
    unfold sqfSigma
    rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]
  one_le := fun n _ => by
    unfold sqfSigma
    have h : ∀ p ∈ n.primeFactors, (1 : ℝ) ≤ 1 + (p : ℝ) ^ t := fun p _ => by
      have := Real.rpow_nonneg (Nat.cast_nonneg p) t
      linarith
    calc (1 : ℝ) = ∏ _p ∈ n.primeFactors, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ t) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h

theorem sqfSigma_bdd {r : ℝ} (hr : 1 < r) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n → sqfSigma (-r) n ≤ B := by
  obtain ⟨B, hB⟩ := usig_bdd hr
  refine ⟨B, fun n _ => ?_⟩
  rw [sqfSigma_eq_usig_rad]
  exact hB _ (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem sqfSigma_tail_le {r : ℝ} (hr : 1 < r) (k : ℕ) :
    tail (sqfSigma (-r)) k ≤ tail (unitarySigma (-r)) k := by
  refine tail_le_of_forall fun n hn => ?_
  rw [sqfSigma_eq_usig_rad]
  refine le_tail (usig_bdd hr) (unitary_rough_prod_primes _ fun q hq => ?_)
  exact ⟨Nat.prime_of_mem_primeFactors hq,
    hn.2 q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)⟩

theorem sqfSigma_tail_small {r : ℝ} (hr : 1 < r) :
    ∀ ρ : ℝ, 1 < ρ → ∃ M : ℕ, tail (sqfSigma (-r)) M ≤ ρ := by
  intro ρ hρ
  obtain ⟨M, hM⟩ := usig_tail_small hr ρ hρ
  exact ⟨M, (sqfSigma_tail_le hr M).trans hM⟩

theorem sqfSigma_one_add_sum_le_tail {r : ℝ} (hr : 1 < r) {k : ℕ} (F : Finset ℕ)
    (hF : ∀ q ∈ F, q.Prime ∧ k < q) :
    1 + ∑ q ∈ F, (q : ℝ) ^ (-r) ≤ tail (sqfSigma (-r)) k := by
  calc 1 + ∑ q ∈ F, (q : ℝ) ^ (-r) ≤ ∏ q ∈ F, (1 + (q : ℝ) ^ (-r)) :=
        unitary_one_add_sum_le_prod F _ (fun i hi => (uc_pos r (hF i hi).1).le)
    _ = sqfSigma (-r) (∏ q ∈ F, q) := by
        unfold sqfSigma
        rw [Nat.primeFactors_prod fun q hq => (hF q hq).1]
    _ ≤ tail (sqfSigma (-r)) k := le_tail (sqfSigma_bdd hr) (unitary_rough_prod_primes F hF)

theorem sqfSigma_pow_zero (t : ℝ) (p : ℕ) : sqfSigma t (p ^ 0) = 1 := by simp [sqfSigma]

theorem sqfSigma_prime_pow (t : ℝ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    sqfSigma t (p ^ e) = 1 + (p : ℝ) ^ t := by
  unfold sqfSigma
  rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton]

theorem sqfSigma_prime_pow_le (r : ℝ) {q : ℕ} (hq : q.Prime) (e : ℕ) :
    sqfSigma (-r) (q ^ e) ≤ 1 + (q : ℝ) ^ (-r) := by
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    rw [sqfSigma_pow_zero]
    linarith [uc_pos r hq]
  · rw [sqfSigma_prime_pow _ hq he]

/-- The hypothesis of the structure theorem on large primes, for `sqfSigma`: if `q ≥ 3042` is a
prime with `4^r ≤ 2q`, then `1 + q^(-r)` is at most the tail at `q`. -/
theorem sqfSigma_largeOK {r : ℝ} (hr : 1 < r) {q : ℕ} (hq : q.Prime) (hq1 : 3042 ≤ q)
    (hq2 : (4 : ℝ) ^ r ≤ 2 * q) : LargeOK (sqfSigma (-r)) q := by
  have hf := sqfSigma_isMul (-r)
  have hb := sqfSigma_bdd hr
  have hc0 := uc_pos r hq
  have hpred : tail (sqfSigma (-r)) (q - 1) ≤ (1 + (q : ℝ) ^ (-r)) * tail (sqfSigma (-r)) q :=
    tail_pred_le hf hb hq (sqfSigma_prime_pow_le r hq)
  have hT1 : 1 ≤ tail (sqfSigma (-r)) q := one_le_tail hf hb q
  have hT : 1 + (q : ℝ) ^ (-r) ≤ tail (sqfSigma (-r)) q := by
    have h1 := sqfSigma_one_add_sum_le_tail hr (k := q)
      ((Finset.Ioc q (2 * q)).filter Nat.Prime) (fun q' hq' => by
        rw [Finset.mem_filter, Finset.mem_Ioc] at hq'
        exact ⟨hq'.2, hq'.1.1⟩)
    have h2 := rpow_le_sum_primes_Ioc hr hq1 hq2
    linarith
  intro v hv1 hv ρ hρ
  by_cases hvt : v ≤ tail (sqfSigma (-r)) q
  · refine ⟨0, ?_, ?_⟩
    · rw [sqfSigma_pow_zero]
      exact hv1
    · rw [sqfSigma_pow_zero, one_mul]
      have h0 : tail (sqfSigma (-r)) q * 1 ≤ tail (sqfSigma (-r)) q * ρ :=
        mul_le_mul_of_nonneg_left hρ.le (by linarith)
      linarith
  · have hvt' := not_le.1 hvt
    refine ⟨1, ?_, ?_⟩
    · rw [sqfSigma_prime_pow _ hq one_pos]
      linarith
    · rw [sqfSigma_prime_pow _ hq one_pos]
      have h0 : 0 ≤ (1 + (q : ℝ) ^ (-r)) * tail (sqfSigma (-r)) q :=
        mul_nonneg (by linarith) (by linarith)
      have h1 : (1 + (q : ℝ) ^ (-r)) * tail (sqfSigma (-r)) q * 1 ≤
          (1 + (q : ℝ) ^ (-r)) * tail (sqfSigma (-r)) q * ρ :=
        mul_le_mul_of_nonneg_left hρ.le h0
      linarith

/-- The two local factors at a prime, as degenerate intervals. -/
noncomputable def sqfOpts (c : ℝ) : List (ℝ × ℝ) := [(1, 1), (1 + c, 1 + c)]

theorem sqfOpts_valid {r : ℝ} (hr : 1 < r) (P : ℕ) {p : ℕ} (hp : p.Prime) :
    OptsValid (sqfSigma (-r)) P p (sqfOpts ((p : ℝ) ^ (-r))) := by
  have hc0 := uc_pos r hp
  have hT1 : 1 ≤ tail (sqfSigma (-r)) P :=
    one_le_tail (sqfSigma_isMul (-r)) (sqfSigma_bdd hr) P
  have hmem : ∀ o ∈ sqfOpts ((p : ℝ) ^ (-r)), o = (1, 1) ∨
      o = (1 + (p : ℝ) ^ (-r), 1 + (p : ℝ) ^ (-r)) := by
    intro o ho
    simpa [sqfOpts] using ho
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    rcases hmem o ho with rfl | rfl
    · exact ⟨one_pos, le_rfl⟩
    · exact ⟨by linarith, le_rfl⟩
  · intro e
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      refine ⟨(1, 1), by simp [sqfOpts], ?_, ?_⟩ <;> rw [sqfSigma_pow_zero]
    · refine ⟨(1 + (p : ℝ) ^ (-r), 1 + (p : ℝ) ^ (-r)), by simp [sqfOpts], ?_, ?_⟩ <;>
        rw [sqfSigma_prime_pow _ hp he]
  · intro o ho Y hY v hv1 hv2 ρ hρ
    have hY0 : 0 < Y := by linarith
    rcases hmem o ho with rfl | rfl
    · refine ⟨0, ?_, ?_⟩
      · rw [sqfSigma_pow_zero]
        exact hv1
      · rw [sqfSigma_pow_zero]
        have h0 : 1 * Y * 1 ≤ 1 * Y * ρ := mul_le_mul_of_nonneg_left hρ.le (by linarith)
        linarith
    · refine ⟨1, ?_, ?_⟩
      · rw [sqfSigma_prime_pow _ hp one_pos]
        exact hv1
      · rw [sqfSigma_prime_pow _ hp one_pos]
        have h0 : (1 + (p : ℝ) ^ (-r)) * Y * 1 ≤ (1 + (p : ℝ) ^ (-r)) * Y * ρ :=
          mul_le_mul_of_nonneg_left hρ.le (mul_nonneg (by linarith) hY0.le)
        have h1 : v ≤ (1 + (p : ℝ) ^ (-r)) * Y := hv2
        linarith

/-- **Squarefree arguments: the upper bound.**  Let `r > 1` and let `P ≥ 3042` be an integer with
`4^r ≤ 2P`.  Then `Nsqf (-r) ≤ 2^π(P)`. -/
theorem Nsqf_le_two_pow {r : ℝ} (hr : 1 < r) {P : ℕ} (hP : 3042 ≤ P)
    (hPr : (4 : ℝ) ^ r ≤ 2 * P) : Nsqf (-r) ≤ 2 ^ Nat.primeCounting P := by
  have hf := sqfSigma_isMul (-r)
  have hbd := sqfSigma_bdd hr
  have hmem : ∀ p, p ∈ (Nat.primesLE P).toList ↔ p ≤ P ∧ p.Prime := fun p => by
    rw [Finset.mem_toList, Nat.mem_primesLE]
  have hopts : List.Forall₂ (OptsValid (sqfSigma (-r)) P) (Nat.primesLE P).toList
      ((Nat.primesLE P).toList.map fun p : ℕ => sqfOpts ((p : ℝ) ^ (-r))) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun p hp => sqfOpts_valid hr P ((hmem p).mp hp).2
  have hnd : (Nat.primesLE P).toList.Nodup := Finset.nodup_toList _
  have hps : ∀ p ∈ (Nat.primesLE P).toList, p.Prime ∧ p ≤ P :=
    fun p hp => ⟨((hmem p).mp hp).2, ((hmem p).mp hp).1⟩
  have hall : ∀ p : ℕ, p.Prime → p ≤ P → p ∈ (Nat.primesLE P).toList :=
    fun p hp hle => (hmem p).mpr ⟨hle, hp⟩
  have hlarge : ∀ q : ℕ, q.Prime → P < q → LargeOK (sqfSigma (-r)) q := by
    intro q hq hPq
    refine sqfSigma_largeOK hr hq (by omega) ?_
    have : (P : ℝ) ≤ q := by exact_mod_cast hPq.le
    linarith
  have hcl := closure_posRange_eq hf hbd hnd hps hall hopts hlarge (sqfSigma_tail_small hr)
  have hlen : ((Nat.primesLE P).toList.map
      (List.length ∘ fun p : ℕ => sqfOpts ((p : ℝ) ^ (-r)))) =
      (Nat.primesLE P).toList.map (fun _ => 2) :=
    List.map_congr_left fun p _ => rfl
  unfold Nsqf
  rw [← posRange_sqfSigma, hcl]
  refine (numComponents_biUnion_Icc_le _ _).trans ?_
  rw [flatR_length, List.map_map, hlen, Finset.prod_map_toList, Finset.prod_const,
    Nat.primesLE_card_eq_primeCounting, Nat.cast_pow, Nat.cast_ofNat]

/-- **Finiteness.**  `Nsqf (-r)` is finite for every `r > 1`. -/
theorem Nsqf_lt_top {r : ℝ} (hr : 1 < r) : Nsqf (-r) < ⊤ := by
  have h1 : (4 : ℝ) ^ r ≤ ((max 3042 ⌈(4 : ℝ) ^ r⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3042 ⌈(4 : ℝ) ^ r⌉₊)
  have h2 : (0 : ℝ) ≤ ((max 3042 ⌈(4 : ℝ) ^ r⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  refine lt_of_le_of_lt
    (Nsqf_le_two_pow hr (P := max 3042 ⌈(4 : ℝ) ^ r⌉₊) (le_max_left _ _) (by linarith)) ?_
  rw [← Nat.cast_ofNat, ← Nat.cast_pow]
  exact ENat.natCast_lt_top _

/-- `Nsqf (-r)` is a natural number for every `r > 1`. -/
theorem exists_Nsqf_eq {r : ℝ} (hr : 1 < r) : ∃ m : ℕ, Nsqf (-r) = m := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Nsqf_lt_top hr).ne
  exact ⟨m, hm.symm⟩

/-! ### Values that are not divisible by a given power of two -/

/-- A value `Nsqf (-r)` that is not divisible by `2^π(Q)` is at most `2^π(max 3042 (4^(Q+1)))`:
it can only occur for `r < Q + 1`. -/
theorem Nsqf_le_of_not_dvd {Q m : ℕ} {r : ℝ} (hr : 1 < r) (hm : Nsqf (-r) = m)
    (hnd : ¬ 2 ^ Nat.primeCounting Q ∣ m) :
    m ≤ 2 ^ Nat.primeCounting (max 3042 (4 ^ (Q + 1))) := by
  have hlt : r < (Q : ℝ) + 1 := by
    by_contra h
    exact hnd (two_pow_primeCounting_dvd hr (not_lt.mp h) hm)
  have h4 : (4 : ℝ) ^ r ≤ ((4 ^ (Q + 1) : ℕ) : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hlt.le
    have e : (4 : ℝ) ^ ((Q : ℝ) + 1) = ((4 ^ (Q + 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_add_one, Real.rpow_natCast]
      push_cast
      rfl
    rwa [e] at h
  have h5 : ((4 ^ (Q + 1) : ℕ) : ℝ) ≤ ((max 3042 (4 ^ (Q + 1)) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 3042 (4 ^ (Q + 1))
  have h6 : (0 : ℝ) ≤ ((max 3042 (4 ^ (Q + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := Nsqf_le_two_pow hr (P := max 3042 (4 ^ (Q + 1))) (le_max_left _ _) (by linarith)
  rw [hm] at h
  exact_mod_cast h

/-! ### Exponents `t ≥ -1` -/

/-- For `-1 ≤ t < 0` the closure of `σ*_t({n squarefree})` is `[1, ∞)`. -/
theorem Nsqf_eq_one {t : ℝ} (ht1 : -1 ≤ t) (ht0 : t < 0) : Nsqf t = 1 := by
  have hcl : closure (unitarySigma t '' {n : ℕ | Squarefree n}) = Set.Ici 1 := by
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ isClosed_Ici
      rintro x ⟨n, hn, rfl⟩
      exact (unitarySigma_isMul t).one_le n (Nat.pos_of_ne_zero (Squarefree.ne_zero hn))
    · intro v hv
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn, h1, h2⟩ := zubSmall_dense_squarefree ht1 ht0 hv hε
      refine ⟨unitarySigma t n, ⟨n, hn, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  unfold Nsqf
  rw [hcl]
  have h := (SweepComps.single (isClosed_Ici (a := (1 : ℝ))) isPreconnected_Ici
    nonempty_Ici).numComponents_eq
  simpa using h

/-- If a set of real numbers is infinite and has only finitely many elements below every bound,
then its closure has infinitely many connected components. -/
theorem numComponents_closure_eq_top {S : Set ℝ} (hfin : ∀ B : ℝ, (S ∩ Set.Iic B).Finite)
    (hinf : S.Infinite) : numComponents (closure S) = ⊤ := by
  -- the closure, too, has only finitely many elements below every bound
  have hfin' : ∀ B : ℝ, (closure S ∩ Set.Iic B).Finite := by
    intro B
    refine (hfin (B + 1)).subset ?_
    rintro x ⟨hx, hxB⟩
    have hxB' : x ≤ B := hxB
    have hmem : x ∈ Set.Iio (B + 1) ∩ closure S := ⟨show x < B + 1 by linarith, hx⟩
    have h1 : x ∈ closure (Set.Iio (B + 1) ∩ S) := isOpen_Iio.inter_closure hmem
    have h2 : (Set.Iio (B + 1) ∩ S).Finite :=
      (hfin (B + 1)).subset fun y hy => ⟨hy.2, Set.mem_Iic.mpr (le_of_lt hy.1)⟩
    rw [h2.isClosed.closure_eq] at h1
    exact ⟨h1.2, Set.mem_Iic.mpr (le_of_lt h1.1)⟩
  refine top_le_iff.mp (ENat.forall_natCast_le_iff_le.mp fun n _ => ?_)
  obtain ⟨s, hsS, hcard⟩ := hinf.exists_subset_card_eq n
  have hsep : SepIn (closure S) s := by
    refine ⟨fun x hx => subset_closure (hsS hx), fun x _ y _ hxy => ?_⟩
    obtain ⟨g, hg, hgn⟩ := (Set.Ioo_infinite hxy).exists_notMem_finite (hfin' y)
    exact ⟨g, fun hgc => hgn ⟨hgc, Set.mem_Iic.mpr (le_of_lt hg.2)⟩, hg.1, hg.2⟩
  have h := hsep.card_le
  rwa [hcard] at h

/-- For `t ≥ 0` the set `σ*_t({n squarefree})` is closed, discrete and infinite, so that its
closure has infinitely many connected components. -/
theorem Nsqf_eq_top {t : ℝ} (ht : 0 ≤ t) : Nsqf t = ⊤ := by
  refine numComponents_closure_eq_top (fun B => ?_) ?_
  · rcases ht.eq_or_lt with h0 | hpos
    · -- `t = 0`: the values are powers of two
      subst h0
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (one_lt_two (α := ℝ))
      refine ((Set.finite_le_nat N).image fun j : ℕ => (2 : ℝ) ^ j).subset ?_
      rintro x ⟨⟨n, hn, rfl⟩, hxB⟩
      have hxB' : unitarySigma 0 n ≤ B := hxB
      rw [zubSmall_usig_zero_eq (Nat.pos_of_ne_zero (Squarefree.ne_zero hn))] at hxB' ⊢
      refine ⟨n.primeFactors.card, ?_, rfl⟩
      by_contra hlt
      have h1 : (2 : ℝ) ^ N ≤ 2 ^ n.primeFactors.card :=
        pow_le_pow_right₀ one_le_two (le_of_lt (not_le.mp hlt))
      linarith
    · -- `t > 0`: `σ*_t(n) ≥ 1 + n^t` tends to infinity
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (((tendsto_rpow_atTop hpos).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop B)
      refine ((Set.finite_le_nat (max N 2)).image (unitarySigma t)).subset ?_
      rintro x ⟨⟨n, -, rfl⟩, hxB⟩
      have hxB' : unitarySigma t n ≤ B := hxB
      refine ⟨n, ?_, rfl⟩
      change n ≤ max N 2
      by_contra hlt
      have hn : max N 2 < n := not_le.mp hlt
      have h2 : 2 ≤ n := (le_max_right N 2).trans hn.le
      have h3 := zubSmall_one_add_rpow_le t h2
      have h4 : B < (n : ℝ) ^ t := hN n ((le_max_left N 2).trans hn.le)
      linarith
  · -- the set is not bounded above
    intro hfinite
    obtain ⟨B, hB⟩ := hfinite.bddAbove
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B (one_lt_two (α := ℝ))
    obtain ⟨F, hF, hcard⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq j
    have hFp : ∀ q ∈ F, q.Prime := fun q hq => hF hq
    have hval : (2 : ℝ) ^ j ≤ unitarySigma t (∏ q ∈ F, q) := by
      rw [usig_prod_primes' t F hFp, ← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le_two) fun q hq => ?_
      have h1 : (1 : ℝ) ≤ (q : ℝ) ^ t :=
        Real.one_le_rpow (by exact_mod_cast (hFp q hq).one_lt.le) ht
      linarith
    have hle : unitarySigma t (∏ q ∈ F, q) ≤ B :=
      hB ⟨∏ q ∈ F, q, squarefree_prod_primes F hFp, rfl⟩
    linarith

/-! ### The set of values -/

/-- **Squarefree arguments: values that are not divisible by a given power of two.**  A natural
number of the form `Nsqf t`, with `t` real, that is not divisible by `2^π(Q)` is at most
`2^π(max 3042 (4^(Q+1)))`. -/
theorem Nsqf_value_le_of_not_dvd {Q m : ℕ} {t : ℝ} (hm : Nsqf t = m)
    (hnd : ¬ 2 ^ Nat.primeCounting Q ∣ m) :
    m ≤ 2 ^ Nat.primeCounting (max 3042 (4 ^ (Q + 1))) := by
  rcases lt_or_ge t (-1) with h1 | h1
  · have hr : 1 < -t := by linarith
    have hm' : Nsqf (-(-t)) = m := by rwa [neg_neg]
    exact Nsqf_le_of_not_dvd hr hm' hnd
  · rcases lt_or_ge t 0 with h0 | h0
    · rw [Nsqf_eq_one h1 h0] at hm
      have hm1 : m = 1 := by exact_mod_cast hm.symm
      rw [hm1]
      exact Nat.one_le_two_pow
    · rw [Nsqf_eq_top h0] at hm
      exact absurd hm (ENat.top_ne_natCast m)

/-- For every `k`, only finitely many natural numbers that are not divisible by `2^k` are of the
form `Nsqf t` with `t` real. -/
theorem finite_Nsqf_values_not_dvd (k : ℕ) :
    {m : ℕ | ¬ 2 ^ k ∣ m ∧ ∃ t : ℝ, Nsqf t = m}.Finite := by
  obtain ⟨Q, hQ⟩ := (Filter.tendsto_atTop.mp Nat.tendsto_primeCounting k).exists
  refine (Set.finite_le_nat (2 ^ Nat.primeCounting (max 3042 (4 ^ (Q + 1))))).subset ?_
  rintro m ⟨hnd, t, hm⟩
  exact Nsqf_value_le_of_not_dvd hm fun h => hnd ((pow_dvd_pow 2 hQ).trans h)

/-- **Squarefree arguments: infinitely many integers are not values.**  For every `M` there is an
odd integer `m ≥ M` such that `Nsqf t ≠ m` for all real `t`. -/
theorem exists_odd_not_Nsqf_value (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ Odd m ∧ ∀ t : ℝ, Nsqf t ≠ m := by
  obtain ⟨B, hB⟩ := (finite_Nsqf_values_not_dvd 1).bddAbove
  refine ⟨2 * (M + B) + 1, by omega, ⟨M + B, rfl⟩, fun t ht => ?_⟩
  have h : 2 * (M + B) + 1 ≤ B := hB ⟨by rw [pow_one]; omega, t, ht⟩
  omega

open Classical in
/-- A set `V` of natural numbers such that, for every `k`, only finitely many elements of `V` are
not divisible by `2^k`, has natural density zero: the proportion of the natural numbers `m < x`
that belong to `V` tends to `0` as `x → ∞`. -/
theorem density_zero_of_finite_not_dvd (V : Set ℕ)
    (hV : ∀ k : ℕ, {m : ℕ | ¬ 2 ^ k ∣ m ∧ m ∈ V}.Finite) :
    Filter.Tendsto (fun x : ℕ => (((Finset.range x).filter (fun m : ℕ => m ∈ V)).card : ℝ) / x)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  set E := (hV k).toFinset with hE
  obtain ⟨N, hN⟩ := exists_nat_gt (((E.card : ℝ) + 1) / (ε / 2))
  refine ⟨N + 1, fun x hx => ?_⟩
  have hxpos : (0 : ℝ) < x := by
    have : 0 < x := by omega
    exact_mod_cast this
  -- a value is in the exceptional set or is a multiple of `2^k`
  have hsub : (Finset.range x).filter (fun m : ℕ => m ∈ V) ⊆
      E ∪ insert 0 ((Finset.range x.succ).filter (fun j => j ≠ 0 ∧ 2 ^ k ∣ j)) := by
    intro m hm
    obtain ⟨hmx, hV⟩ := Finset.mem_filter.mp hm
    by_cases hd : 2 ^ k ∣ m
    · refine Finset.mem_union_right _ ?_
      by_cases h0 : m = 0
      · rw [h0]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h0, hd⟩)
        have := Finset.mem_range.mp hmx
        omega
    · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨hd, hV⟩)
  have hcardN : ((Finset.range x).filter (fun m : ℕ => m ∈ V)).card ≤
      E.card + (x / 2 ^ k + 1) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left ((Finset.card_insert_le _ _).trans ?_) _
    rw [Nat.card_multiples']
  have hcard : (((Finset.range x).filter
      (fun m : ℕ => m ∈ V)).card : ℝ) ≤
      (E.card : ℝ) + 1 + (x : ℝ) / 2 ^ k := by
    have h1 : (((Finset.range x).filter
        (fun m : ℕ => m ∈ V)).card : ℝ) ≤
        ((E.card + (x / 2 ^ k + 1) : ℕ) : ℝ) := by exact_mod_cast hcardN
    have h2 : ((x / 2 ^ k : ℕ) : ℝ) ≤ (x : ℝ) / 2 ^ k := by
      have := Nat.cast_div_le (α := ℝ) (m := x) (n := 2 ^ k)
      simpa using this
    push_cast at h1
    linarith
  have h1 : (E.card : ℝ) + 1 < ε / 2 * x := by
    have hNx : (N : ℝ) ≤ x := by exact_mod_cast (by omega : N ≤ x)
    have h := lt_of_lt_of_le hN hNx
    rw [div_lt_iff₀ (half_pos hε)] at h
    linarith
  have h2 : (x : ℝ) / 2 ^ k < ε / 2 * x := by
    have e : (x : ℝ) / 2 ^ k = (1 / 2) ^ k * x := by
      rw [one_div, inv_pow]
      field_simp
    rw [e]
    exact mul_lt_mul_of_pos_right hk hxpos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hxpos.le),
    div_lt_iff₀ hxpos]
  linarith

open Classical in
/-- **Squarefree arguments: the set of values has natural density zero.**  The proportion of the
natural numbers `m < x` that are of the form `Nsqf t` with `t` real tends to `0` as `x → ∞`. -/
theorem Nsqf_values_density_zero :
    Filter.Tendsto (fun x : ℕ => (((Finset.range x).filter
      (fun m : ℕ => ∃ t : ℝ, Nsqf t = (m : ℕ∞))).card : ℝ) / x) Filter.atTop (nhds 0) :=
  density_zero_of_finite_not_dvd {m : ℕ | ∃ t : ℝ, Nsqf t = (m : ℕ∞)} finite_Nsqf_values_not_dvd

/-! ### Small cases -/

/-- For `r ≥ 3`, every natural number of the form `Nsqf (-r)` is even. -/
theorem two_dvd_Nsqf {r : ℝ} (hr : 3 ≤ r) {m : ℕ} (hm : Nsqf (-r) = m) : 2 ∣ m := by
  have h := two_pow_primeCounting_dvd (Q := 2) (by linarith) (by push_cast; linarith) hm
  rwa [show Nat.primeCounting 2 = 1 by decide, pow_one] at h

/-- For `r ≥ 4`, every natural number of the form `Nsqf (-r)` is divisible by `4`. -/
theorem four_dvd_Nsqf {r : ℝ} (hr : 4 ≤ r) {m : ℕ} (hm : Nsqf (-r) = m) : 4 ∣ m := by
  have h := two_pow_primeCounting_dvd (Q := 3) (by linarith) (by push_cast; linarith) hm
  rwa [show Nat.primeCounting 3 = 2 by decide, show (2 : ℕ) ^ 2 = 4 by norm_num] at h

end DivRanges
