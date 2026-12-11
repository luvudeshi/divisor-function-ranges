/-
Large exponents: jumps of arbitrary size.

Let `J ≥ 1` and `Q = 2^J`.  For `1 ≤ j ≤ J` the positive integers whose unitary divisors `≤ Q`
are exactly `1` and `2^j` are the numbers `2^j * m` with `m` in the "odd core"
`{m odd : 1 is the only unitary divisor of m that is ≤ Q}`, and `σ*_{-r}(2^j m) =
σ*_{-r}(2^j) σ*_{-r}(m)`.  Hence these `J` classes all have the same number of components as the
odd core (`numComponents_class_two_pow`), and for `r ≥ Q + 1`
`N*(-r) = J * coreCount J r + (the contribution of the other classes)` (`Nstar_eq_mul_add`).
The core count is finite, unbounded and lower semicontinuous, and the other contributions are
lower semicontinuous.  Therefore there is `r₀ ≥ 2^J + 1` such that every right neighbourhood of
`r₀` contains an `r` with `N*(-r) ≥ N*(-r₀) + J` (`Nstar_jump`).

As a consequence, either there are infinitely many unitary Zubrilina numbers, or the function
`r ↦ N*(-r)` has decreases of arbitrary size (`infinite_zubrilina_or_unbounded_decrease`).
-/
import UnitaryRanges.LargeSemicont
import UnitaryRanges.LargeUpper
import UnitaryRanges.ZubSixMain

namespace DivRanges

open Set

/-! ### Unitary divisors of a product of coprime numbers and of a prime power -/

theorem mem_udiv_mul {a b : ℕ} (hab : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) {d : ℕ} :
    d ∈ udiv (a * b) ↔ ∃ d₁ ∈ udiv a, ∃ d₂ ∈ udiv b, d = d₁ * d₂ := by
  constructor
  · intro h
    obtain ⟨⟨hdvd, -⟩, hcop⟩ := mem_udiv.mp h
    have hd : d = Nat.gcd d a * Nat.gcd d b := by
      rw [← Nat.Coprime.gcd_mul d hab, Nat.gcd_eq_left hdvd]
    have h1a : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have h1b : Nat.gcd d b ∣ b := Nat.gcd_dvd_right d b
    have hquot : a * b / d = a / Nat.gcd d a * (b / Nat.gcd d b) := by
      have := Nat.mul_div_mul_comm h1a h1b
      rwa [← hd] at this
    refine ⟨Nat.gcd d a, ?_, Nat.gcd d b, ?_, hd⟩
    · rw [mem_udiv]
      refine ⟨⟨h1a, ha⟩, ?_⟩
      refine Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d a)
        (Nat.Coprime.coprime_dvd_right ?_ hcop)
      rw [hquot]
      exact dvd_mul_right _ _
    · rw [mem_udiv]
      refine ⟨⟨h1b, hb⟩, ?_⟩
      refine Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d b)
        (Nat.Coprime.coprime_dvd_right ?_ hcop)
      rw [hquot]
      exact dvd_mul_left _ _
  · rintro ⟨d₁, h1, d₂, h2, rfl⟩
    obtain ⟨⟨h1a, -⟩, hc1⟩ := mem_udiv.mp h1
    obtain ⟨⟨h2b, -⟩, hc2⟩ := mem_udiv.mp h2
    rw [mem_udiv]
    refine ⟨⟨Nat.mul_dvd_mul h1a h2b, Nat.mul_ne_zero ha hb⟩, ?_⟩
    rw [Nat.mul_div_mul_comm h1a h2b]
    have h12 : Nat.Coprime d₁ (b / d₂) :=
      Nat.Coprime.coprime_dvd_left h1a
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2b) hab)
    have h21 : Nat.Coprime d₂ (a / d₁) :=
      Nat.Coprime.coprime_dvd_left h2b
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h1a) hab.symm)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hc1 h12) (Nat.Coprime.mul_right h21 hc2)

/-- The unitary divisors of a prime power `p^e` are `1` and `p^e`. -/
theorem mem_udiv_prime_pow {p e d : ℕ} (hp : p.Prime) :
    d ∈ udiv (p ^ e) ↔ d = 1 ∨ d = p ^ e := by
  constructor
  · intro h
    obtain ⟨⟨hdvd, -⟩, -⟩ := mem_udiv.mp h
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · left
      simp
    · right
      have h3 := factorization_eq_of_pow_mem_udiv hp hkpos h
      rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at h3
      rw [h3]
  · rintro (rfl | rfl)
    · exact one_mem_udiv (pow_pos hp.pos e)
    · rw [mem_udiv]
      refine ⟨⟨dvd_refl _, (pow_pos hp.pos e).ne'⟩, ?_⟩
      rw [Nat.div_self (pow_pos hp.pos e)]
      exact Nat.coprime_one_right _

/-! ### The odd core and the classes `{1, 2^j}` -/

/-- The odd integers `m` such that `1` is the only unitary divisor of `m` that is at most `Q`. -/
def oddCore (Q : ℕ) : Set ℕ := {m | udivLe Q m = {1} ∧ ¬ 2 ∣ m}

theorem mem_oddCore {Q m : ℕ} : m ∈ oddCore Q ↔ udivLe Q m = {1} ∧ ¬ 2 ∣ m := Iff.rfl

theorem ne_zero_of_udivLe_eq {Q m : ℕ} (h : udivLe Q m = {1}) : m ≠ 0 := by
  have h1 : 1 ∈ udivLe Q m := by
    rw [h]
    exact Finset.mem_singleton_self 1
  exact (mem_udiv.mp (mem_udivLe.mp h1).1).1.2

/-- For `1 ≤ j ≤ J`, the positive integers whose unitary divisors `≤ 2^J` are exactly `1` and
`2^j` are the numbers `2^j * m` with `m` in the odd core. -/
theorem class_two_pow_eq {J j : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ J) :
    {n : ℕ | n ∈ {n : ℕ | 0 < n} ∧ udivLe (2 ^ J) n = {1, 2 ^ j}} =
      (fun m => 2 ^ j * m) '' oddCore (2 ^ J) := by
  have hpowpos : 0 < 2 ^ j := pow_pos two_pos j
  have hjle : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right two_pos hjJ
  have h2j_udiv : ∀ d, d ∈ udiv (2 ^ j) ↔ d = 1 ∨ d = 2 ^ j :=
    fun d => mem_udiv_prime_pow Nat.prime_two
  ext n
  constructor
  · rintro ⟨-, hn⟩
    -- `2^j` is a unitary divisor of `n`
    have h2j : 2 ^ j ∈ udivLe (2 ^ J) n := by
      rw [hn]
      simp
    obtain ⟨⟨⟨m, rfl⟩, hn0⟩, hcop⟩ := mem_udiv.mp (mem_udivLe.mp h2j).1
    rw [Nat.mul_div_cancel_left m hpowpos] at hcop
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hn0 (Nat.mul_zero _)
    have hodd : ¬ 2 ∣ m := by
      intro h2m
      have h3 : 2 ∣ Nat.gcd (2 ^ j) m := Nat.dvd_gcd (dvd_pow_self 2 (by omega)) h2m
      rw [Nat.Coprime.gcd_eq_one hcop] at h3
      exact absurd (Nat.le_of_dvd one_pos h3) (by norm_num)
    refine ⟨m, mem_oddCore.mpr ⟨?_, hodd⟩, rfl⟩
    -- the unitary divisors `≤ 2^J` of `m`
    ext e
    rw [Finset.mem_singleton, mem_udivLe]
    constructor
    · rintro ⟨he, heQ⟩
      have h4 : e ∈ udivLe (2 ^ J) (2 ^ j * m) := by
        rw [mem_udivLe, mem_udiv_mul hcop hpowpos.ne' hm0]
        exact ⟨⟨1, (h2j_udiv 1).mpr (Or.inl rfl), e, he, (one_mul e).symm⟩, heQ⟩
      rw [hn] at h4
      rcases Finset.mem_insert.mp h4 with h5 | h5
      · exact h5
      · exfalso
        rw [Finset.mem_singleton] at h5
        have h6 : e ∣ m := (mem_udiv.mp he).1.1
        rw [h5] at h6
        exact hodd ((dvd_pow_self 2 (by omega)).trans h6)
    · rintro rfl
      exact ⟨one_mem_udiv (Nat.pos_of_ne_zero hm0), Nat.one_le_two_pow⟩
  · rintro ⟨m, hmR, rfl⟩
    obtain ⟨hm, hodd⟩ := mem_oddCore.mp hmR
    have hm0 : m ≠ 0 := ne_zero_of_udivLe_eq hm
    have hcop : Nat.Coprime (2 ^ j) m :=
      Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd)
    refine ⟨Nat.mul_pos hpowpos (Nat.pos_of_ne_zero hm0), ?_⟩
    ext d
    rw [mem_udivLe, mem_udiv_mul hcop hpowpos.ne' hm0, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨d₁, hd₁, d₂, hd₂, rfl⟩, hle⟩
      have hd₁' := (h2j_udiv d₁).mp hd₁
      have hd₁pos : 0 < d₁ := pos_of_mem_udiv hd₁
      have hd₂le : d₂ ≤ 2 ^ J := (Nat.le_mul_of_pos_left d₂ hd₁pos).trans hle
      have hd₂one : d₂ = 1 := by
        have h7 : d₂ ∈ udivLe (2 ^ J) m := mem_udivLe.mpr ⟨hd₂, hd₂le⟩
        rw [hm] at h7
        exact Finset.mem_singleton.mp h7
      rw [hd₂one, mul_one]
      exact hd₁'
    · rintro (rfl | rfl)
      · exact ⟨⟨1, (h2j_udiv 1).mpr (Or.inl rfl), 1, one_mem_udiv (Nat.pos_of_ne_zero hm0),
          rfl⟩, Nat.one_le_two_pow⟩
      · exact ⟨⟨2 ^ j, (h2j_udiv _).mpr (Or.inr rfl), 1, one_mem_udiv (Nat.pos_of_ne_zero hm0),
          (mul_one _).symm⟩, hjle⟩

theorem closure_image_mul (S : Set ℝ) {c : ℝ} (hc : c ≠ 0) :
    closure ((fun x => c * x) '' S) = (fun x => c * x) '' closure S :=
  ((Homeomorph.mulLeft₀ c hc).image_closure S).symm

/-- The number of connected components for the odd core. -/
noncomputable def coreCount (J : ℕ) (r : ℝ) : ℕ∞ :=
  numComponents (closure (unitarySigma (-r) '' oddCore (2 ^ J)))

/-- The number of connected components for the class of the positive integers whose set of
unitary divisors `≤ Q` is `a`. -/
noncomputable def classCount (Q : ℕ) (a : Finset ℕ) (r : ℝ) : ℕ∞ :=
  numComponents (closure (unitarySigma (-r) ''
    {n : ℕ | n ∈ {n : ℕ | 0 < n} ∧ udivLe Q n = a}))

/-- The classes `{1, 2^j}`, `1 ≤ j ≤ J`, are homothetic copies of the odd core. -/
theorem numComponents_class_two_pow {J j : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ J) (r : ℝ) :
    classCount (2 ^ J) {1, 2 ^ j} r = coreCount J r := by
  have hc : 0 < unitarySigma (-r) (2 ^ j) := by
    have := (unitarySigma_isMul (-r)).one_le (2 ^ j) (pow_pos two_pos j)
    linarith
  have himg : unitarySigma (-r) '' ((fun m => 2 ^ j * m) '' oddCore (2 ^ J)) =
      (fun x => unitarySigma (-r) (2 ^ j) * x) '' (unitarySigma (-r) '' oddCore (2 ^ J)) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun m hm => ?_
    have hodd : ¬ 2 ∣ m := (mem_oddCore.mp hm).2
    exact (unitarySigma_isMul (-r)).map_mul _ _
      (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd))
  unfold classCount coreCount
  rw [class_two_pow_eq hj hjJ, himg, closure_image_mul _ hc.ne', numComponents_image_mul _ hc]

/-- The classes that are not of the form `{1, 2^j}` with `1 ≤ j ≤ J`. -/
def otherClasses (J : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (2 ^ J + 1)).powerset \
    (Finset.Icc 1 J).image (fun j => ({1, 2 ^ j} : Finset ℕ))

/-- For `r ≥ 2^J + 1`: `N*(-r) = J * (core count) + (contribution of the other classes)`. -/
theorem Nstar_eq_mul_add {J : ℕ} {r : ℝ} (hr : 1 < r) (hQr : ((2 ^ J : ℕ) : ℝ) + 1 ≤ r) :
    Nstar (-r) = (J : ℕ∞) * coreCount J r + ∑ a ∈ otherClasses J, classCount (2 ^ J) a r := by
  classical
  have h : Nstar (-r) = ∑ a ∈ (Finset.range (2 ^ J + 1)).powerset, classCount (2 ^ J) a r :=
    usig_numComponents_eq_sum hr hQr {n : ℕ | 0 < n}
  have hsub : (Finset.Icc 1 J).image (fun j => ({1, 2 ^ j} : Finset ℕ)) ⊆
      (Finset.range (2 ^ J + 1)).powerset := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_powerset]
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le Nat.one_le_two_pow)
    · rw [Finset.mem_singleton.mp hd]
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.pow_le_pow_right two_pos (Finset.mem_Icc.mp hj).2))
  have hinj : ∀ j ∈ Finset.Icc 1 J, ∀ k ∈ Finset.Icc 1 J,
      ({1, 2 ^ j} : Finset ℕ) = {1, 2 ^ k} → j = k := by
    intro j hj k _ hjk
    have h1 : 2 ^ j ∈ ({1, 2 ^ k} : Finset ℕ) := by
      rw [← hjk]
      simp
    rcases Finset.mem_insert.mp h1 with h2 | h2
    · exfalso
      have h3 : 1 < 2 ^ j := Nat.one_lt_two_pow (by have := (Finset.mem_Icc.mp hj).1; omega)
      omega
    · exact Nat.pow_right_injective (le_refl 2) (Finset.mem_singleton.mp h2)
  have hsum : ∑ a ∈ (Finset.Icc 1 J).image (fun j => ({1, 2 ^ j} : Finset ℕ)),
      classCount (2 ^ J) a r = (J : ℕ∞) * coreCount J r := by
    rw [Finset.sum_image hinj,
      Finset.sum_congr rfl (fun j hj => numComponents_class_two_pow (Finset.mem_Icc.mp hj).1
        (Finset.mem_Icc.mp hj).2 r),
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  rw [h, ← Finset.sum_sdiff hsub, hsum, add_comm]
  rfl

theorem coreCount_le_Nstar {J : ℕ} (hJ : 1 ≤ J) {r : ℝ} (hr : 1 < r)
    (hQr : ((2 ^ J : ℕ) : ℝ) + 1 ≤ r) : coreCount J r ≤ Nstar (-r) := by
  rw [Nstar_eq_mul_add hr hQr]
  have h1 : (1 : ℕ∞) ≤ (J : ℕ∞) := by exact_mod_cast hJ
  calc coreCount J r = 1 * coreCount J r := (one_mul _).symm
    _ ≤ (J : ℕ∞) * coreCount J r := mul_le_mul_of_nonneg_right h1 zero_le
    _ ≤ _ := le_self_add

theorem coreCount_lsc {J : ℕ} {r₀ : ℝ} (hr₀ : 1 < r₀) {n : ℕ} (h : (n : ℕ∞) ≤ coreCount J r₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r - r₀| < ε → (n : ℕ∞) ≤ coreCount J r :=
  usig_numComponents_lsc (oddCore (2 ^ J)) hr₀ h

theorem classCount_lsc {Q : ℕ} {a : Finset ℕ} {r₀ : ℝ} (hr₀ : 1 < r₀) {n : ℕ}
    (h : (n : ℕ∞) ≤ classCount Q a r₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r - r₀| < ε → (n : ℕ∞) ≤ classCount Q a r :=
  usig_numComponents_lsc _ hr₀ h

/-- The core count is unbounded: for every `n` there is `r₂ > 2^J + 1` with core count `≥ n`. -/
theorem le_coreCount (J n : ℕ) :
    ∃ r₂ : ℝ, (2 : ℝ) ^ J + 1 < r₂ ∧ (n : ℕ∞) ≤ coreCount J r₂ := by
  classical
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (2 ^ J + 2)
  have h2J : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have h2Jr : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have hpn : (0 : ℝ) ≤ ((p ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨((p ^ n : ℕ) : ℝ) + 1 + (2 : ℝ) ^ J + 1, by linarith, ?_⟩
  -- the powers `p^0, …, p^(n-1)` lie in the odd core and in different classes
  have hD : ∀ d ∈ (Finset.range n).image (fun i => p ^ i), d ∈ oddCore (2 ^ J) := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
    refine mem_oddCore.mpr ⟨?_, ?_⟩
    · ext e
      rw [mem_udivLe, mem_udiv_prime_pow hp, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, hle⟩
        · exact h
        · rcases Nat.eq_zero_or_pos i with rfl | hi
          · simpa using h
          · exfalso
            have h1 : p ≤ p ^ i := Nat.le_self_pow hi.ne' p
            omega
      · rintro rfl
        exact ⟨Or.inl rfl, h2J⟩
    · intro h
      have h1 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h
      have h2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h1
      omega
  have hinj : Set.InjOn (udivLe (p ^ n))
      (((Finset.range n).image (fun i => p ^ i) : Finset ℕ) : Set ℕ) := by
    intro d hd d' hd' h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd'
    have h1 : p ^ i ∈ udivLe (p ^ n) (p ^ i) :=
      mem_udivLe.mpr ⟨(mem_udiv_prime_pow hp).mpr (Or.inr rfl),
        Nat.pow_le_pow_right hp.pos (Finset.mem_range.mp hi).le⟩
    have h2 : p ^ k ∈ udivLe (p ^ n) (p ^ k) :=
      mem_udivLe.mpr ⟨(mem_udiv_prime_pow hp).mpr (Or.inr rfl),
        Nat.pow_le_pow_right hp.pos (Finset.mem_range.mp hk).le⟩
    rw [h] at h1
    rw [← h] at h2
    have h1' := (mem_udiv_prime_pow hp).mp (mem_udivLe.mp h1).1
    have h2' := (mem_udiv_prime_pow hp).mp (mem_udivLe.mp h2).1
    rcases h1' with h3 | h3
    · rcases h2' with h4 | h4
      · rw [h3, h4]
      · exact h4.symm
    · exact h3
  have hcard : ((Finset.range n).image (fun i => p ^ i)).card = n := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective hp.two_le), Finset.card_range]
  have hmain := card_le_numComponents_of_injOn
    (Q := p ^ n) (r := ((p ^ n : ℕ) : ℝ) + 1 + (2 : ℝ) ^ J + 1) (by linarith) (by linarith)
    (oddCore (2 ^ J)) _ hD hinj
  rw [hcard] at hmain
  exact hmain

/-! ### Lower semicontinuity of `r ↦ N*(-r)` -/

/-- The function `r ↦ N*(-r)` is lower semicontinuous on `(1, ∞)`: near every `r₀ > 1` its values
are at least `N*(-r₀)`. -/
theorem Nstar_lowerSemicontinuous {r₀ : ℝ} (hr₀ : 1 < r₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r - r₀| < ε → Nstar (-r₀) ≤ Nstar (-r) := by
  obtain ⟨k, hk⟩ := exists_Nstar_eq hr₀
  obtain ⟨ε, hε, h⟩ := Nstar_lsc hr₀ (n := k) (by rw [hk])
  exact ⟨ε, hε, fun r hr => by rw [hk]; exact h r hr⟩

/-! ### Jumps of arbitrary size -/

/-- **Jumps of arbitrary size.**  For every `J ≥ 1` there is `r₀ ≥ 2^J + 1` such that every
right neighbourhood of `r₀` contains an exponent `r` with `N*(-r) ≥ N*(-r₀) + J`. -/
theorem Nstar_jump {J : ℕ} (hJ : 1 ≤ J) :
    ∃ r₀ : ℝ, (2 : ℝ) ^ J + 1 ≤ r₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, r₀ < r ∧ r < r₀ + ε ∧ Nstar (-r₀) + (J : ℕ∞) ≤ Nstar (-r) := by
  classical
  have hcast : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by push_cast; rfl
  have h2J : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  have hfin : ∀ r : ℝ, (2 : ℝ) ^ J + 1 ≤ r → coreCount J r < ⊤ := fun r hr =>
    lt_of_le_of_lt (coreCount_le_Nstar hJ (by linarith) (by rw [hcast]; exact hr))
      (Nstar_lt_top (by linarith))
  -- the core count `v` at the left end point, and a point `r₂` where it exceeds `v`
  obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp (hfin _ le_rfl).ne
  obtain ⟨r₂, hr₂, hr₂v⟩ := le_coreCount J (v + 1)
  -- the set of exponents in `[2^J + 1, r₂]` at which the core count exceeds `v`
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S =
      {s | (2 : ℝ) ^ J + 1 ≤ s ∧ s ≤ r₂ ∧ ((v + 1 : ℕ) : ℕ∞) ≤ coreCount J s} := ⟨_, rfl⟩
  have hmemS : ∀ s, s ∈ S ↔
      (2 : ℝ) ^ J + 1 ≤ s ∧ s ≤ r₂ ∧ ((v + 1 : ℕ) : ℕ∞) ≤ coreCount J s := fun s => by
    rw [hSdef]
    rfl
  have hS2 : r₂ ∈ S := (hmemS r₂).mpr ⟨hr₂.le, le_rfl, hr₂v⟩
  have hSne : S.Nonempty := ⟨r₂, hS2⟩
  have hSbdd : BddBelow S := ⟨(2 : ℝ) ^ J + 1, fun s hs => ((hmemS s).mp hs).1⟩
  have hr₀lo : (2 : ℝ) ^ J + 1 ≤ sInf S := le_csInf hSne fun s hs => ((hmemS s).mp hs).1
  have hr₀hi : sInf S ≤ r₂ := csInf_le hSbdd hS2
  have hr₀1 : 1 < sInf S := by linarith
  -- the core count at `inf S` is at most `v`
  have hnot : ¬ (((v + 1 : ℕ) : ℕ∞) ≤ coreCount J (sInf S)) := by
    intro hle
    have hne : sInf S ≠ (2 : ℝ) ^ J + 1 := by
      intro heq
      rw [heq, ← hv] at hle
      have : v + 1 ≤ v := by exact_mod_cast hle
      omega
    have hlt : (2 : ℝ) ^ J + 1 < sInf S := lt_of_le_of_ne hr₀lo (Ne.symm hne)
    obtain ⟨ε, hε, hlsc⟩ := coreCount_lsc hr₀1 hle
    have h2 : max ((2 : ℝ) ^ J + 1) (sInf S - ε / 2) < sInf S := max_lt hlt (by linarith)
    have hs : max ((2 : ℝ) ^ J + 1) (sInf S - ε / 2) ∈ S := by
      refine (hmemS _).mpr ⟨le_max_left _ _, by linarith, hlsc _ ?_⟩
      rw [abs_lt]
      constructor
      · have := le_max_right ((2 : ℝ) ^ J + 1) (sInf S - ε / 2)
        linarith
      · linarith
    have h1 := csInf_le hSbdd hs
    linarith
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hfin _ hr₀lo).ne
  have hkv : k ≤ v := by
    by_contra hlt
    apply hnot
    rw [← hk]
    exact_mod_cast (by omega : v + 1 ≤ k)
  -- the decomposition at `inf S`, and lower semicontinuity of the other classes
  have hQr₀ : ((2 ^ J : ℕ) : ℝ) + 1 ≤ sInf S := by rw [hcast]; exact hr₀lo
  have hdec₀ := Nstar_eq_mul_add (J := J) hr₀1 hQr₀
  have htop₀ : Nstar (-(sInf S)) < ⊤ := Nstar_lt_top hr₀1
  have hother : ∀ a ∈ otherClasses J, ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r - sInf S| < ε →
      classCount (2 ^ J) a (sInf S) ≤ classCount (2 ^ J) a r := by
    intro a ha
    have hle : classCount (2 ^ J) a (sInf S) ≤ Nstar (-(sInf S)) := by
      rw [hdec₀]
      exact (Finset.single_le_sum (f := fun a => classCount (2 ^ J) a (sInf S))
        (fun _ _ => zero_le) ha).trans le_add_self
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle htop₀).ne
    obtain ⟨ε, hε, h⟩ := classCount_lsc (Q := 2 ^ J) (a := a) hr₀1 (n := n) (by rw [hn])
    exact ⟨ε, hε, fun r hr => by rw [← hn]; exact h r hr⟩
  choose! ε' hε'pos hε' using hother
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le (otherClasses J) ε' hε'pos
  -- the jump
  refine ⟨sInf S, hr₀lo, fun ε hε => ?_⟩
  have hmin : 0 < min ε η := lt_min hε hη
  obtain ⟨s, hsS, hslt⟩ := exists_lt_of_csInf_lt hSne
    (show sInf S < sInf S + min ε η by linarith)
  have hs' := (hmemS s).mp hsS
  have hsge : sInf S ≤ s := csInf_le hSbdd hsS
  have hsne : s ≠ sInf S := by
    intro heq
    rw [heq] at hs'
    exact hnot hs'.2.2
  have hsgt : sInf S < s := lt_of_le_of_ne hsge (Ne.symm hsne)
  have hεle := min_le_left ε η
  refine ⟨s, hsgt, by linarith, ?_⟩
  have hs1 : 1 < s := by linarith
  have hQs : ((2 ^ J : ℕ) : ℝ) + 1 ≤ s := by rw [hcast]; exact hs'.1
  rw [hdec₀, Nstar_eq_mul_add (J := J) hs1 hQs]
  have hcore : coreCount J (sInf S) + 1 ≤ coreCount J s := by
    rw [← hk]
    refine le_trans ?_ hs'.2.2
    exact_mod_cast (by omega : k + 1 ≤ v + 1)
  have hrest : ∑ a ∈ otherClasses J, classCount (2 ^ J) a (sInf S) ≤
      ∑ a ∈ otherClasses J, classCount (2 ^ J) a s := by
    refine Finset.sum_le_sum fun a ha => hε' a ha s ?_
    have h1 : |s - sInf S| < min ε η := by
      rw [abs_lt]
      constructor <;> linarith
    exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (hηle a ha))
  calc (J : ℕ∞) * coreCount J (sInf S) + ∑ a ∈ otherClasses J, classCount (2 ^ J) a (sInf S) +
        (J : ℕ∞)
      = (J : ℕ∞) * (coreCount J (sInf S) + 1) +
          ∑ a ∈ otherClasses J, classCount (2 ^ J) a (sInf S) := by ring
    _ ≤ (J : ℕ∞) * coreCount J s + ∑ a ∈ otherClasses J, classCount (2 ^ J) a s :=
        add_le_add (mul_le_mul_of_nonneg_left hcore zero_le) hrest

/-! ### The relation with Defant's conjecture on unitary Zubrilina numbers -/

/-- If the decreases of `r ↦ N*(-r)` are bounded by a constant `C`, then there are infinitely many
unitary Zubrilina numbers: for every `M` there is `m ≥ M` with `N*(t) ≠ m` for all real `t`. -/
theorem infinite_zubrilina_of_bounded_decrease (C : ℕ)
    (hC : ∀ r s : ℝ, 1 < r → r < s → Nstar (-r) ≤ Nstar (-s) + (C : ℕ∞)) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ ∀ t : ℝ, Nstar t ≠ (m : ℕ∞) := by
  obtain ⟨r₀, hr₀, hjump⟩ := Nstar_jump (J := 2 * C + 2 + M) (by omega)
  have h2J : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * C + 2 + M) := one_le_pow₀ (by norm_num)
  have hr₀1 : 1 < r₀ := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_Nstar_eq hr₀1
  have hN₀ge : 2 * C + 2 + M ≤ N₀ := by
    have h := le_Nstar_of_two_pow (Q := 2 * C + 2 + M) (r := r₀) hr₀
    rw [hN₀] at h
    exact_mod_cast h
  refine ⟨N₀ + C + 1, by omega, fun t ht => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · -- `t ≥ 0`: infinitely many components
    rw [Nstar_eq_top_of_nonneg h0] at ht
    exact ENat.top_ne_natCast _ ht
  rcases le_or_gt (-1) t with h1 | h1
  · -- `-1 ≤ t < 0`: one component
    rw [Nstar_eq_one h1 h0] at ht
    have h2 : (1 : ℕ) = N₀ + C + 1 := by exact_mod_cast ht
    omega
  -- `t = -r` with `r > 1`
  have hr : 1 < -t := by linarith
  have ht' : Nstar (-(-t)) = ((N₀ + C + 1 : ℕ) : ℕ∞) := by rw [neg_neg]; exact ht
  rcases lt_trichotomy (-t) r₀ with hlt | heq | hgt
  · have h3 := hC (-t) r₀ hr hlt
    rw [ht', hN₀] at h3
    have h4 : N₀ + C + 1 ≤ N₀ + C := by exact_mod_cast h3
    omega
  · rw [heq, hN₀] at ht'
    have h4 : N₀ = N₀ + C + 1 := by exact_mod_cast ht'
    omega
  · obtain ⟨s, hs1, hs2, hs3⟩ := hjump (-t - r₀) (by linarith)
    have h4 := hC s (-t) (by linarith) (by linarith)
    have h5 := hs3.trans h4
    rw [hN₀, ht'] at h5
    have h6 : N₀ + (2 * C + 2 + M) ≤ N₀ + C + 1 + C := by exact_mod_cast h5
    omega

/-- **Dichotomy.**  Either there are infinitely many unitary Zubrilina numbers, or the function
`r ↦ N*(-r)` has decreases of arbitrary size. -/
theorem infinite_zubrilina_or_unbounded_decrease :
    (∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ ∀ t : ℝ, Nstar t ≠ (m : ℕ∞)) ∨
    (∀ C : ℕ, ∃ r s : ℝ, 1 < r ∧ r < s ∧ Nstar (-s) + (C : ℕ∞) < Nstar (-r)) := by
  by_cases h : ∀ C : ℕ, ∃ r s : ℝ, 1 < r ∧ r < s ∧ Nstar (-s) + (C : ℕ∞) < Nstar (-r)
  · exact Or.inr h
  · left
    obtain ⟨C, hC⟩ := not_forall.mp h
    refine infinite_zubrilina_of_bounded_decrease C (fun r s hr hrs => ?_)
    by_contra hlt
    exact hC ⟨r, s, hr, hrs, not_le.mp hlt⟩

end DivRanges
