/-
The infinitary divisor function.

A divisor `d` of `n` is an infinitary divisor of `n` if, for every prime `p`, every binary digit
`1` of the exponent of `p` in `d` is a binary digit `1` of the exponent of `p` in `n`
(`IsInfDivisor`; for the equivalence with the original recursive definition see G. L. Cohen, On an
integer's infinitary divisors, Math. Comp. 54 (1990)).  Let `infSigma t n` be the sum of `d^t`
over the infinitary divisors `d` of `n`, and let `Ninf t` be the number of connected components of
the closure of the range of `infSigma t`.

Every positive integer `n` is, in a unique way, the product of distinct integers of the form
`p^(2^j)` with `p` prime (`prod_infFactors`, `prodInj_infPrimes`); the infinitary divisors of `n`
are the products of some of these factors (`infDivisors_eq_subProds`), and
`infSigma t n = ∏ (1 + q^t)` over these factors `q` of `n` (`infSigma_eq_prod`).  Hence the range
of `infSigma t` is `binRange infPrimes t` (`posRange_infSigma`), and the results of
`LargeBinary.lean` apply.

* `Ninf_eq_two_pow_mul`: for an integer `Q` and `r ≥ Q + 1`,
  `Ninf (-r) = 2^(infCount Q) * NinfCore Q (-r)`, where `infCount Q` is the number of the integers
  `p^(2^j) ≤ Q` and `NinfCore Q` is the number of components for the integers all of whose factors
  `p^(2^j)` exceed `Q`.
* `Ninf_le_two_pow`: `Ninf (-r) ≤ 2^(infCount P)` for `P ≥ 3042` and `4^r ≤ 2P`.
* `Ninf_eq_one`, `Ninf_eq_top`: `Ninf t = 1` for `-1 ≤ t < 0` and `Ninf t = ⊤` for `t ≥ 0`.
* `Ninf_value_le_of_not_dvd`, `finite_Ninf_values_not_dvd`, `exists_odd_not_Ninf_value`,
  `Ninf_values_density_zero`: a natural number of the form `Ninf t` that is not divisible by
  `2^(infCount Q)` is at most `2^(infCount (max 3042 (4^(Q+1))))`; for every `k`, only finitely
  many natural numbers that are not divisible by `2^k` are values of `Ninf`; there are arbitrarily
  large odd numbers that are not values; and the set of values has natural density zero.
-/
import UnitaryRanges.LargeBinary

namespace DivRanges

open Set

/-! ### The integers `p^(2^j)` -/

/-- The integers of the form `p^(2^j)` with `p` prime and `j ≥ 0`. -/
def infPrimes : Set ℕ := {q | ∃ p j : ℕ, p.Prime ∧ q = p ^ 2 ^ j}

theorem prime_mem_infPrimes {p : ℕ} (hp : p.Prime) : p ∈ infPrimes :=
  ⟨p, 0, hp, by rw [pow_zero, pow_one]⟩

theorem infPrimes_pos {q : ℕ} (hq : q ∈ infPrimes) : 0 < q := by
  obtain ⟨p, j, hp, rfl⟩ := hq
  exact pow_pos hp.pos _

theorem infPrimes_pow_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (fun i : ℕ => p ^ 2 ^ i) := by
  intro a b h
  exact Nat.pow_right_injective le_rfl (Nat.pow_right_injective hp.two_le h)

theorem infPrimes_pow_eq {p p' i j : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (h : p ^ 2 ^ i = p' ^ 2 ^ j) : p = p' ∧ i = j := by
  have h1 : p ∣ p' ^ 2 ^ j := by
    rw [← h]
    exact dvd_pow_self p (pow_ne_zero _ two_ne_zero)
  have h2 : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow h1)
  subst h2
  exact ⟨rfl, infPrimes_pow_injective hp h⟩

/-- The exponent of `p` in the product of a finite set `F` of integers of the form `p'^(2^j)` is
the sum of the numbers `2^i` such that `p^(2^i) ∈ F`. -/
theorem factorization_prod_infPrimes {F : Finset ℕ} (hF : ∀ q ∈ F, q ∈ infPrimes) {p : ℕ}
    (hp : p.Prime) :
    (∏ q ∈ F, q).factorization p =
      ∑ i ∈ F.preimage (fun i : ℕ => p ^ 2 ^ i) (infPrimes_pow_injective hp).injOn, 2 ^ i := by
  rw [Nat.factorization_prod fun q hq => (infPrimes_pos (hF q hq)).ne', Finsupp.finsetSum_apply,
    ← Finset.sum_preimage (fun i : ℕ => p ^ 2 ^ i) F (infPrimes_pow_injective hp).injOn
      (fun q => q.factorization p)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  · intro q hq hnot
    obtain ⟨p', j, hp', rfl⟩ := hF q hq
    have hne : p' ≠ p := by
      rintro rfl
      exact hnot ⟨j, rfl⟩
    rw [hp'.factorization_pow, Finsupp.single_apply, ite_eq_right hne]

/-- A finite set `F` of integers of the form `p^(2^j)` can be read off from its product:
`p^(2^j) ∈ F` if and only if the digit of `2^j` in the binary expansion of the exponent of `p` in
the product is `1`. -/
theorem mem_iff_testBit_factorization_prod {F : Finset ℕ} (hF : ∀ q ∈ F, q ∈ infPrimes) {p : ℕ}
    (hp : p.Prime) (j : ℕ) :
    p ^ 2 ^ j ∈ F ↔ ((∏ q ∈ F, q).factorization p).testBit j = true := by
  rw [factorization_prod_infPrimes hF hp, ← Nat.mem_bitIndices, ← List.mem_toFinset,
    Finset.toFinset_bitIndices_sum_two_pow, Finset.mem_preimage]

/-- **Uniqueness.**  Finite sets of integers of the form `p^(2^j)` with the same product are
equal. -/
theorem prodInj_infPrimes : ProdInj infPrimes := by
  intro F G hF hG h
  ext q
  constructor
  · intro hq
    obtain ⟨p, j, hp, rfl⟩ := hF q hq
    rw [mem_iff_testBit_factorization_prod hG hp, ← h,
      ← mem_iff_testBit_factorization_prod hF hp]
    exact hq
  · intro hq
    obtain ⟨p, j, hp, rfl⟩ := hG q hq
    rw [mem_iff_testBit_factorization_prod hF hp, h,
      ← mem_iff_testBit_factorization_prod hG hp]
    exact hq

/-- The finite sets of primes have pairwise different products. -/
theorem prodInj_primes : ProdInj {p : ℕ | p.Prime} :=
  prodInj_infPrimes.mono fun _ hp => prime_mem_infPrimes hp

/-! ### The factors `p^(2^j)` of an integer -/

/-- The integers `p^(2^j)` such that `p` is a prime factor of `n` and the digit of `2^j` in the
binary expansion of the exponent of `p` in `n` is `1`. -/
def infFactors (n : ℕ) : Finset ℕ :=
  n.primeFactors.biUnion fun p =>
    (n.factorization p).bitIndices.toFinset.image fun j => p ^ 2 ^ j

theorem mem_infFactors {n q : ℕ} :
    q ∈ infFactors n ↔
      ∃ p ∈ n.primeFactors, ∃ j : ℕ, (n.factorization p).testBit j = true ∧ p ^ 2 ^ j = q := by
  unfold infFactors
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨p, hp, j, Nat.mem_bitIndices.mp (List.mem_toFinset.mp hj), rfl⟩
  · rintro ⟨p, hp, j, hj, rfl⟩
    exact ⟨p, hp, Finset.mem_image.mpr
      ⟨j, List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr hj), rfl⟩⟩

theorem infFactors_subset (n : ℕ) : ∀ q ∈ infFactors n, q ∈ infPrimes := by
  intro q hq
  obtain ⟨p, hp, j, -, rfl⟩ := mem_infFactors.mp hq
  exact ⟨p, j, Nat.prime_of_mem_primeFactors hp, rfl⟩

/-- **Existence.**  Every positive integer is the product of its factors `p^(2^j)`. -/
theorem prod_infFactors {n : ℕ} (hn : n ≠ 0) : ∏ q ∈ infFactors n, q = n := by
  unfold infFactors
  rw [Finset.prod_biUnion]
  · calc ∏ p ∈ n.primeFactors,
          ∏ q ∈ (n.factorization p).bitIndices.toFinset.image (fun j => p ^ 2 ^ j), q
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [Finset.prod_image
              (infPrimes_pow_injective (Nat.prime_of_mem_primeFactors hp)).injOn,
            Finset.prod_pow_eq_pow_sum, Finset.sum_toFinset_bitIndices_two_pow]
      _ = n := (Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k)).symm.trans
          (Nat.prod_factorization_pow_eq_self hn)
  · intro p hp p' hp' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨j', -, h⟩ := Finset.mem_image.mp hq'
    exact hne (infPrimes_pow_eq (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp'))
      (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp)) h).1.symm

/-- The factors `p^(2^j)` of the product of a finite set `F` of integers of this form are the
elements of `F`. -/
theorem infFactors_prod {F : Finset ℕ} (hF : ∀ q ∈ F, q ∈ infPrimes) :
    infFactors (∏ q ∈ F, q) = F := by
  have hne : ∏ q ∈ F, q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (infPrimes_pos (hF q hq)).ne'
  exact prodInj_infPrimes _ _ (infFactors_subset _) hF (prod_infFactors hne)

/-! ### Infinitary divisors -/

/-- `d` is an infinitary divisor of `n`: it divides `n` and, for every prime `p`, every binary
digit `1` of the exponent of `p` in `d` is a binary digit `1` of the exponent of `p` in `n`. -/
def IsInfDivisor (d n : ℕ) : Prop :=
  d ∣ n ∧ ∀ p j : ℕ, (d.factorization p).testBit j = true → (n.factorization p).testBit j = true

open Classical in
/-- The infinitary divisors of `n`. -/
noncomputable def infDivisors (n : ℕ) : Finset ℕ := n.divisors.filter fun d => IsInfDivisor d n

/-- The infinitary divisor function: the sum of `d^t` over the infinitary divisors `d` of `n`. -/
noncomputable def infSigma (t : ℝ) (n : ℕ) : ℝ := ∑ d ∈ infDivisors n, (d : ℝ) ^ t

open Classical in
theorem mem_infDivisors {n d : ℕ} : d ∈ infDivisors n ↔ n ≠ 0 ∧ IsInfDivisor d n := by
  unfold infDivisors
  rw [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨-, hn⟩, h⟩
    exact ⟨hn, h⟩
  · rintro ⟨hn, h⟩
    exact ⟨⟨h.1, hn⟩, h⟩

/-- The infinitary divisors of `n` are the products of the subsets of the set of the factors
`p^(2^j)` of `n`. -/
theorem infDivisors_eq_subProds {n : ℕ} (hn : n ≠ 0) :
    infDivisors n = subProds (infFactors n) := by
  ext d
  rw [mem_infDivisors, mem_subProds]
  constructor
  · rintro ⟨-, hdn, hbits⟩
    have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn
    refine ⟨infFactors d, fun q hq => ?_, prod_infFactors hd⟩
    obtain ⟨p, j, hp, rfl⟩ := infFactors_subset d q hq
    have h1 := (mem_iff_testBit_factorization_prod (infFactors_subset d) hp j).mp hq
    rw [prod_infFactors hd] at h1
    have h2 := hbits p j h1
    refine (mem_iff_testBit_factorization_prod (infFactors_subset n) hp j).mpr ?_
    rw [prod_infFactors hn]
    exact h2
  · rintro ⟨B, hB, rfl⟩
    have hBinf : ∀ q ∈ B, q ∈ infPrimes := fun q hq => infFactors_subset n q (hB hq)
    refine ⟨hn, ?_, fun p j hbit => ?_⟩
    · have h := Finset.prod_dvd_prod_of_subset B (infFactors n) (fun q => q) hB
      rwa [prod_infFactors hn] at h
    · by_cases hp : p.Prime
      · have h1 : p ^ 2 ^ j ∈ B := (mem_iff_testBit_factorization_prod hBinf hp j).mpr hbit
        have h2 := (mem_iff_testBit_factorization_prod (infFactors_subset n) hp j).mp (hB h1)
        rwa [prod_infFactors hn] at h2
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.zero_testBit] at hbit
        exact absurd hbit (by decide)

/-- For `n ≠ 0`, the integer `d` is an infinitary divisor of `n` if and only if it divides `n`
and every factor `p^(2^j)` of `d` is a factor of `n`. -/
theorem isInfDivisor_iff_infFactors_subset {d n : ℕ} (hn : n ≠ 0) :
    IsInfDivisor d n ↔ d ∣ n ∧ infFactors d ⊆ infFactors n := by
  constructor
  · rintro ⟨hdn, hbits⟩
    have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn
    refine ⟨hdn, fun q hq => ?_⟩
    obtain ⟨p, j, hp, rfl⟩ := infFactors_subset d q hq
    have h1 := (mem_iff_testBit_factorization_prod (infFactors_subset d) hp j).mp hq
    rw [prod_infFactors hd] at h1
    refine (mem_iff_testBit_factorization_prod (infFactors_subset n) hp j).mpr ?_
    rw [prod_infFactors hn]
    exact hbits p j h1
  · rintro ⟨hdn, hsub⟩
    have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn
    refine ⟨hdn, fun p j hbit => ?_⟩
    by_cases hp : p.Prime
    · have h1 : p ^ 2 ^ j ∈ infFactors d := by
        refine (mem_iff_testBit_factorization_prod (infFactors_subset d) hp j).mpr ?_
        rw [prod_infFactors hd]
        exact hbit
      have h2 := (mem_iff_testBit_factorization_prod (infFactors_subset n) hp j).mp (hsub h1)
      rwa [prod_infFactors hn] at h2
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.zero_testBit] at hbit
      exact absurd hbit (by decide)

/-- **The product formula.**  For a positive integer `n`, the sum of `d^t` over the infinitary
divisors `d` of `n` is the product of the numbers `1 + q^t` over the factors `q = p^(2^j)` of
`n`. -/
theorem infSigma_eq_prod (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    infSigma t n = ∏ q ∈ infFactors n, (1 + (q : ℝ) ^ t) := by
  unfold infSigma
  rw [infDivisors_eq_subProds hn, sum_subProds prodInj_infPrimes (infFactors_subset n)]
  rfl

theorem infSigma_eq_binVal (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    infSigma t n = binVal t (infFactors n) :=
  infSigma_eq_prod t hn

/-- The infinitary divisors of a prime power `p^a` are the powers `p^c` such that every binary
digit `1` of `c` is a binary digit `1` of `a`. -/
theorem isInfDivisor_prime_pow_iff {p a c : ℕ} (hp : p.Prime) :
    IsInfDivisor (p ^ c) (p ^ a) ↔ ∀ j : ℕ, c.testBit j = true → a.testBit j = true := by
  constructor
  · rintro ⟨-, h⟩ j hj
    have h1 := h p j
    rw [hp.factorization_pow, hp.factorization_pow, Finsupp.single_eq_same,
      Finsupp.single_eq_same] at h1
    exact h1 hj
  · intro h
    have hsub : c.bitIndices.toFinset ⊆ a.bitIndices.toFinset := by
      intro j hj
      rw [List.mem_toFinset, Nat.mem_bitIndices] at hj ⊢
      exact h j hj
    have hle : c ≤ a := by
      calc c = ∑ i ∈ c.bitIndices.toFinset, 2 ^ i :=
            (Finset.sum_toFinset_bitIndices_two_pow c).symm
        _ ≤ ∑ i ∈ a.bitIndices.toFinset, 2 ^ i :=
            Finset.sum_le_sum_of_subset hsub
        _ = a := Finset.sum_toFinset_bitIndices_two_pow a
    refine ⟨pow_dvd_pow p hle, fun p' j hj => ?_⟩
    rw [hp.factorization_pow, Finsupp.single_apply] at hj ⊢
    by_cases hpp : p = p'
    · rw [ite_eq_left hpp] at hj ⊢
      exact h j hj
    · rw [ite_eq_right hpp, Nat.zero_testBit] at hj
      exact absurd hj (by decide)

/-! ### The range of the infinitary divisor function -/

/-- The range of `infSigma t` is the set of the products `∏_{q ∈ F} (1 + q^t)` over the finite
sets `F` of integers of the form `p^(2^j)`. -/
theorem posRange_infSigma (t : ℝ) : posRange (infSigma t) = binRange infPrimes t := by
  ext x
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    exact ⟨infFactors n, infFactors_subset n, (infSigma_eq_binVal t hn0).symm⟩
  · rintro ⟨F, hF, rfl⟩
    have hne : ∏ q ∈ F, q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (infPrimes_pos (hF q hq)).ne'
    refine ⟨∏ q ∈ F, q, Nat.pos_of_ne_zero hne, ?_⟩
    rw [infSigma_eq_binVal t hne, infFactors_prod hF]

/-- The number of connected components of the closure of the range of the infinitary divisor
function `infSigma t`. -/
noncomputable def Ninf (t : ℝ) : ℕ∞ := numComponents (closure (posRange (infSigma t)))

/-- The number of the integers of the form `p^(2^j)`, with `p` prime and `j ≥ 0`, that are at
most `Q`. -/
noncomputable def infCount (Q : ℕ) : ℕ := binCount infPrimes Q

/-- The positive integers all of whose factors `p^(2^j)` are larger than `Q`. -/
def infCore (Q : ℕ) : Set ℕ := {n | 0 < n ∧ ∀ q ∈ infFactors n, Q < q}

/-- The number of connected components of the closure of the set of the values of `infSigma t` at
the positive integers all of whose factors `p^(2^j)` are larger than `Q`. -/
noncomputable def NinfCore (Q : ℕ) (t : ℝ) : ℕ∞ :=
  numComponents (closure (infSigma t '' infCore Q))

theorem image_infCore (Q : ℕ) (t : ℝ) :
    infSigma t '' infCore Q = binRange (binAbove infPrimes Q) t := by
  ext x
  constructor
  · rintro ⟨n, ⟨hn, hQ⟩, rfl⟩
    exact ⟨infFactors n, fun q hq => ⟨infFactors_subset n q hq, hQ q hq⟩,
      (infSigma_eq_binVal t hn.ne').symm⟩
  · rintro ⟨F, hF, rfl⟩
    have hFinf : ∀ q ∈ F, q ∈ infPrimes := fun q hq => (hF q hq).1
    have hne : ∏ q ∈ F, q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (infPrimes_pos (hFinf q hq)).ne'
    refine ⟨∏ q ∈ F, q, ⟨Nat.pos_of_ne_zero hne, ?_⟩, ?_⟩
    · rw [infFactors_prod hFinf]
      exact fun q hq => (hF q hq).2
    · rw [infSigma_eq_binVal t hne, infFactors_prod hFinf]

theorem Ninf_eq_Nbin (t : ℝ) : Ninf t = Nbin infPrimes t := by
  unfold Ninf Nbin
  rw [posRange_infSigma]

theorem NinfCore_eq_Nbin (Q : ℕ) (t : ℝ) : NinfCore Q t = Nbin (binAbove infPrimes Q) t := by
  unfold NinfCore Nbin
  rw [image_infCore]

/-- `infCount Q` is the number of the integers of the form `p^(2^j)` that are at most `Q`. -/
theorem infCount_eq_ncard (Q : ℕ) : infCount Q = {q : ℕ | q ∈ infPrimes ∧ q ≤ Q}.ncard :=
  binCount_eq_ncard infPrimes Q

theorem primeCounting_le_infCount (Q : ℕ) : Nat.primeCounting Q ≤ infCount Q :=
  primeCounting_le_binCount (fun _ hp => prime_mem_infPrimes hp) Q

/-! ### The main results for the infinitary divisor function -/

/-- For `-1 ≤ t < 0` the closure of the range of `infSigma t` is `[1, ∞)`. -/
theorem Ninf_eq_one {t : ℝ} (ht1 : -1 ≤ t) (ht0 : t < 0) : Ninf t = 1 := by
  rw [Ninf_eq_Nbin]
  exact Nbin_eq_one (fun _ hp => prime_mem_infPrimes hp) ht1 ht0

/-- For `t ≥ 0` the closure of the range of `infSigma t` has infinitely many connected
components. -/
theorem Ninf_eq_top {t : ℝ} (ht : 0 ≤ t) : Ninf t = ⊤ := by
  rw [Ninf_eq_Nbin]
  exact Nbin_eq_top (fun _ hp => prime_mem_infPrimes hp) ht

/-- **The infinitary divisor function: the doubling theorem.**  Let `Q` be an integer and
`r ≥ Q + 1`.  Then the number of connected components of the closure of the range of
`infSigma (-r)` is `2^(infCount Q)` times the corresponding number for the integers all of whose
factors `p^(2^j)` exceed `Q`. -/
theorem Ninf_eq_two_pow_mul {Q : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) :
    Ninf (-r) = 2 ^ infCount Q * NinfCore Q (-r) := by
  rw [Ninf_eq_Nbin, NinfCore_eq_Nbin]
  exact Nbin_eq_two_pow_mul prodInj_infPrimes (fun _ hq => infPrimes_pos hq) hr hQr

/-- A lower bound: `Ninf (-r) ≥ 2^(infCount Q)` for `r ≥ Q + 1`. -/
theorem two_pow_infCount_le_Ninf {Q : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) :
    2 ^ infCount Q ≤ Ninf (-r) := by
  rw [Ninf_eq_Nbin]
  exact two_pow_binCount_le_Nbin prodInj_infPrimes (fun _ hq => infPrimes_pos hq) hr hQr

/-- If `Ninf (-r)` is the natural number `m` and `r ≥ Q + 1`, then `2^(infCount Q)` divides
`m`. -/
theorem two_pow_infCount_dvd {Q m : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r)
    (hm : Ninf (-r) = m) : 2 ^ infCount Q ∣ m := by
  rw [Ninf_eq_Nbin] at hm
  exact two_pow_binCount_dvd prodInj_infPrimes (fun _ hq => infPrimes_pos hq) hr hQr hm

/-- **The infinitary divisor function: the upper bound.**  Let `r > 1` and let `P ≥ 3042` be an
integer with `4^r ≤ 2P`.  Then `Ninf (-r) ≤ 2^(infCount P)`. -/
theorem Ninf_le_two_pow {r : ℝ} (hr : 1 < r) {P : ℕ} (hP : 3042 ≤ P)
    (hPr : (4 : ℝ) ^ r ≤ 2 * P) : Ninf (-r) ≤ 2 ^ infCount P := by
  rw [Ninf_eq_Nbin]
  exact Nbin_le_two_pow (fun _ hp => prime_mem_infPrimes hp) hr hP hPr

/-- **Finiteness.**  `Ninf (-r)` is finite for every `r > 1`. -/
theorem Ninf_lt_top {r : ℝ} (hr : 1 < r) : Ninf (-r) < ⊤ := by
  rw [Ninf_eq_Nbin]
  exact Nbin_lt_top (fun _ hp => prime_mem_infPrimes hp) hr

/-- `Ninf (-r)` is a natural number for every `r > 1`. -/
theorem exists_Ninf_eq {r : ℝ} (hr : 1 < r) : ∃ m : ℕ, Ninf (-r) = m := by
  obtain ⟨m, hm⟩ := exists_Nbin_eq (fun _ hp => prime_mem_infPrimes hp) hr
  exact ⟨m, by rw [Ninf_eq_Nbin, hm]⟩

/-- **The infinitary divisor function: values that are not divisible by a given power of two.**
A natural number of the form `Ninf t`, with `t` real, that is not divisible by `2^(infCount Q)` is
at most `2^(infCount (max 3042 (4^(Q+1))))`. -/
theorem Ninf_value_le_of_not_dvd {Q m : ℕ} {t : ℝ} (hm : Ninf t = m)
    (hnd : ¬ 2 ^ infCount Q ∣ m) : m ≤ 2 ^ infCount (max 3042 (4 ^ (Q + 1))) := by
  rw [Ninf_eq_Nbin] at hm
  exact Nbin_value_le_of_not_dvd prodInj_infPrimes (fun _ hq => infPrimes_pos hq)
    (fun _ hp => prime_mem_infPrimes hp) hm hnd

/-- For every `k`, only finitely many natural numbers that are not divisible by `2^k` are of the
form `Ninf t` with `t` real. -/
theorem finite_Ninf_values_not_dvd (k : ℕ) :
    {m : ℕ | ¬ 2 ^ k ∣ m ∧ ∃ t : ℝ, Ninf t = m}.Finite := by
  simp only [Ninf_eq_Nbin]
  exact finite_Nbin_values_not_dvd prodInj_infPrimes (fun _ hq => infPrimes_pos hq)
    (fun _ hp => prime_mem_infPrimes hp) k

/-- **The infinitary divisor function: infinitely many integers are not values.**  For every `M`
there is an odd integer `m ≥ M` such that `Ninf t ≠ m` for all real `t`. -/
theorem exists_odd_not_Ninf_value (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ Odd m ∧ ∀ t : ℝ, Ninf t ≠ m := by
  simp only [Ninf_eq_Nbin]
  exact exists_odd_not_Nbin_value prodInj_infPrimes (fun _ hq => infPrimes_pos hq)
    (fun _ hp => prime_mem_infPrimes hp) M

open Classical in
/-- **The infinitary divisor function: the set of values has natural density zero.**  The
proportion of the natural numbers `m < x` that are of the form `Ninf t` with `t` real tends to `0`
as `x → ∞`. -/
theorem Ninf_values_density_zero :
    Filter.Tendsto (fun x : ℕ => (((Finset.range x).filter
      (fun m : ℕ => ∃ t : ℝ, Ninf t = (m : ℕ∞))).card : ℝ) / x) Filter.atTop (nhds 0) := by
  simp only [Ninf_eq_Nbin]
  exact Nbin_values_density_zero prodInj_infPrimes (fun _ hq => infPrimes_pos hq)
    (fun _ hp => prime_mem_infPrimes hp)

/-! ### Small cases -/

theorem zero_notMem_infPrimes : (0 : ℕ) ∉ infPrimes := fun h => (infPrimes_pos h).ne' rfl

theorem one_notMem_infPrimes : (1 : ℕ) ∉ infPrimes := by
  rintro ⟨p, j, hp, h⟩
  exact (Nat.one_lt_pow (pow_ne_zero j two_ne_zero) hp.one_lt).ne h

/-- The integers of the form `p^(2^j)` that are at most `4` are `2`, `3` and `4`. -/
theorem mem_infPrimes_of_le_four {q : ℕ} (hq : q ≤ 4) : q ∈ infPrimes ↔ 2 ≤ q := by
  interval_cases q
  · simp [zero_notMem_infPrimes]
  · simp [one_notMem_infPrimes]
  · simp [prime_mem_infPrimes Nat.prime_two]
  · simp [prime_mem_infPrimes Nat.prime_three]
  · exact ⟨fun _ => by norm_num, fun _ => ⟨2, 1, Nat.prime_two, by norm_num⟩⟩

/-- `infCount 2 = 1`, `infCount 3 = 2` and `infCount 4 = 3`. -/
theorem infCount_of_le_four {Q : ℕ} (hQ : Q ≤ 4) : infCount Q = Q - 1 := by
  have h : binLe infPrimes Q = Finset.Icc 2 Q := by
    ext q
    rw [mem_binLe, Finset.mem_Icc]
    constructor
    · rintro ⟨hq, hqQ⟩
      exact ⟨(mem_infPrimes_of_le_four (hqQ.trans hQ)).1 hq, hqQ⟩
    · rintro ⟨h2, hqQ⟩
      exact ⟨(mem_infPrimes_of_le_four (hqQ.trans hQ)).2 h2, hqQ⟩
  unfold infCount binCount
  rw [h, Nat.card_Icc]
  omega

/-- For `r ≥ 3`, every natural number of the form `Ninf (-r)` is even. -/
theorem two_dvd_Ninf {r : ℝ} (hr : 3 ≤ r) {m : ℕ} (hm : Ninf (-r) = m) : 2 ∣ m := by
  have h := two_pow_infCount_dvd (Q := 2) (by linarith) (by push_cast; linarith) hm
  rwa [infCount_of_le_four (by norm_num), show (2 : ℕ) ^ (2 - 1) = 2 by norm_num] at h

/-- For `r ≥ 4`, every natural number of the form `Ninf (-r)` is divisible by `4`. -/
theorem four_dvd_Ninf {r : ℝ} (hr : 4 ≤ r) {m : ℕ} (hm : Ninf (-r) = m) : 4 ∣ m := by
  have h := two_pow_infCount_dvd (Q := 3) (by linarith) (by push_cast; linarith) hm
  rwa [infCount_of_le_four (by norm_num), show (2 : ℕ) ^ (3 - 1) = 4 by norm_num] at h

/-- For `r ≥ 5`, every natural number of the form `Ninf (-r)` is divisible by `8`. -/
theorem eight_dvd_Ninf {r : ℝ} (hr : 5 ≤ r) {m : ℕ} (hm : Ninf (-r) = m) : 8 ∣ m := by
  have h := two_pow_infCount_dvd (Q := 4) (by linarith) (by push_cast; linarith) hm
  rwa [infCount_of_le_four (by norm_num), show (2 : ℕ) ^ (4 - 1) = 8 by norm_num] at h

end DivRanges
