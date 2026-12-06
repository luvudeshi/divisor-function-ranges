/-
The ordinary divisor function `σ_{-r}`: multiplicativity, local factors, and the soundness of the
certificate checker.
-/
import UnitaryRanges.Count
import UnitaryRanges.Structure
import UnitaryRanges.Numeric
import UnitaryRanges.Density

namespace DivRanges

open Set

/-! ### Certificate checker (definitions only; evaluated by the kernel) -/

/-- The small primes (the same list as in the unitary case). -/
def smallPrimesO : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

/-- Lower bound for `S * σ_{-r}(p^e) = S * (1 + p^(-r) + ⋯ + p^(-e r))`. -/
def oLo (S : ℕ) (Ls : List ℕ) (e : ℕ) : ℕ := S + (Ls.take e).sum

/-- Upper bound for `S * σ_{-r}(p^e)`. -/
def oHi (S : ℕ) (Ls : List ℕ) (e : ℕ) : ℕ := S + (Ls.take e).sum + e

/-- Integer bounds for the options of a small prime `p` in the ordinary case, computed from
`Ls = [L(p), L(p^2), …, L(p^(A+1))]`.  The options are the block `{e ≥ A}`, giving the interval
`[σ_{-r}(p^A), 1/(1 - p^(-r))]`, and the singletons `e = 0, …, A-1`. -/
def oOptsB (S : ℕ) (Ls : List ℕ) : List Bnd :=
  ⟨oLo S Ls (Ls.length - 1), oHi S Ls (Ls.length - 1),
      S * S / (S - Ls.getD 0 0), S * S / (S - Ls.getD 0 0 - 1) + 1⟩ ::
    (List.range (Ls.length - 1)).map fun e => ⟨oLo S Ls e, oHi S Ls e, oLo S Ls e, oHi S Ls e⟩

/-- Checks for one small prime: the `L`-values are certified floors, and the merge condition
`σ_{-r}(p^(A+1)) ≤ σ_{-r}(p^A) * Tail` holds. -/
def oPrimeOK (a b S tLo p : ℕ) (Ls : List ℕ) : Bool :=
  decide (1 ≤ Ls.length) && decide (Ls.getD 0 0 + 1 < S) &&
  ((List.range Ls.length).all fun j => lOK a b S (p ^ (j + 1)) (Ls.getD j 0)) &&
  decide (oHi S Ls Ls.length * S ≤ oLo S Ls (Ls.length - 1) * tLo)

/-- Check of the bounds `tLo ≤ S * Tail ≤ tHi` against the table of primes in `(19, X]`. -/
def oTailOK (S X : ℕ) (tbl : List (ℕ × ℕ)) (tLo tHi : ℕ) : Bool :=
  (tbl.all fun qL => decide (qL.2 + 1 < S)) &&
  decide (tLo * S ^ tbl.length ≤ S * (tbl.map fun qL => S + qL.2 + qL.2 * qL.2 / S).prod) &&
  decide (S * (tbl.map fun qL => S * S / (S - qL.2 - 1) + 1).prod * (X ^ 3 + 1)
    ≤ tHi * S ^ tbl.length * X ^ 3)

/-- A certificate for the number of components of the closure of the range of `σ_{-a/b}`. -/
structure OCert where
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
def OCert.check (a b : ℕ) (c : OCert) : Bool :=
  decide (0 < c.S) && decide (19 ≤ c.X) && decide (c.small.length = 8) &&
  ((List.zip smallPrimesO c.small).all fun pl => oPrimeOK a b c.S c.tLo pl.1 pl.2) &&
  tblOK a b c.S 19 c.X c.bd c.tbl &&
  oTailOK c.S c.X c.tbl c.tLo c.tHi &&
  decide (countB c.S c.tLo c.tHi (c.small.map (oOptsB c.S)) = some c.N)

/-! ### Properties of the divisor function -/

theorem sigmaR_isMul (t : ℝ) : IsMul (sigmaR t) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sigmaR]
  · intro a b hab
    unfold sigmaR
    rw [hab.divisors_mul, Finset.sum_map]
    have h := Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => ((p.1 * p.2 : ℕ) : ℝ) ^ t)
    rw [Finset.sum_product] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  · intro n hn
    unfold sigmaR
    have h1 : (1 : ℕ) ∈ n.divisors := by simp [hn.ne']
    calc (1 : ℝ) = ((1 : ℕ) : ℝ) ^ t := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun d : ℕ => (d : ℝ) ^ t)
          (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) t) h1

theorem sigmaR_prime_pow (t : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaR t (p ^ e) = ∑ i ∈ Finset.range (e + 1), ((p : ℝ) ^ i) ^ t := by
  unfold sigmaR
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

/-! ### Partial geometric sums -/

/-- The partial geometric sum `1 + x + ⋯ + x^e`. -/
noncomputable def oG (x : ℝ) (e : ℕ) : ℝ := ∑ i ∈ Finset.range (e + 1), x ^ i

theorem oG_zero (x : ℝ) : oG x 0 = 1 := by simp [oG]

theorem oG_succ (x : ℝ) (e : ℕ) : oG x (e + 1) = oG x e + x ^ (e + 1) := by
  unfold oG
  rw [Finset.sum_range_succ]

theorem oG_mul (x : ℝ) (e : ℕ) : oG x e * (1 - x) = 1 - x ^ (e + 1) :=
  geom_sum_mul_neg x (e + 1)

theorem oG_one_le {x : ℝ} (hx : 0 ≤ x) (e : ℕ) : 1 ≤ oG x e := by
  induction e with
  | zero => simp [oG_zero]
  | succ e ih =>
    rw [oG_succ]
    have := pow_nonneg hx (e + 1)
    linarith

theorem oG_pos {x : ℝ} (hx : 0 ≤ x) (e : ℕ) : 0 < oG x e :=
  lt_of_lt_of_le one_pos (oG_one_le hx e)

theorem oG_mono {x : ℝ} (hx : 0 ≤ x) : Monotone (oG x) :=
  monotone_nat_of_le_succ fun e => by
    rw [oG_succ]
    have := pow_nonneg hx (e + 1)
    linarith

theorem oG_eq {x : ℝ} (hx1 : x < 1) (e : ℕ) : oG x e = (1 - x ^ (e + 1)) / (1 - x) := by
  rw [eq_div_iff (by linarith), oG_mul]

theorem oG_le_omega {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (e : ℕ) : oG x e ≤ 1 / (1 - x) := by
  rw [oG_eq hx1]
  have h1 : 0 < 1 - x := by linarith
  have h2 := pow_nonneg hx (e + 1)
  exact div_le_div_of_nonneg_right (by linarith) h1.le

theorem oG_pow_le {x : ℝ} (hx : 0 ≤ x) (e : ℕ) : x ^ e ≤ oG x e :=
  Finset.single_le_sum (f := fun i => x ^ i) (fun i _ => pow_nonneg hx i)
    (Finset.mem_range.2 (Nat.lt_succ_self e))

theorem oG_succ_le {x : ℝ} (hx : 0 ≤ x) (e : ℕ) : oG x (e + 1) ≤ oG x e * (1 + x) := by
  rw [oG_succ, pow_succ]
  have := mul_le_mul_of_nonneg_right (oG_pow_le hx e) hx
  linarith

/-- The chaining lemma: if consecutive partial sums (from index `A` on) differ by a factor at most
`Y`, then every `v ∈ [g A, ω Y]` lies in some `[g e, g e * Y * ρ]`. -/
theorem oG_chain {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {A : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hstep : ∀ e : ℕ, A ≤ e → oG x (e + 1) ≤ oG x e * Y) {v : ℝ} (hv1 : oG x A ≤ v)
    (hv2 : v ≤ 1 / (1 - x) * Y) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ e : ℕ, oG x e ≤ v ∧ v ≤ oG x e * Y * ρ := by
  have h1x : 0 < 1 - x := by linarith
  have hω : 0 < 1 / (1 - x) := by positivity
  have key : ∀ c : ℝ, c < 1 / (1 - x) → ∃ n : ℕ, c < oG x n := by
    intro c hc
    have hc' : 0 < 1 - c * (1 - x) := by
      rw [lt_div_iff₀ h1x] at hc
      linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc' hx1
    refine ⟨n, ?_⟩
    rw [oG_eq hx1, lt_div_iff₀ h1x]
    have : x ^ (n + 1) ≤ x ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hx0 n) hx1.le
    linarith
  by_cases hvω : 1 / (1 - x) ≤ v
  · obtain ⟨n, hn⟩ := key (1 / (1 - x) / ρ) (div_lt_self hω hρ)
    refine ⟨n, (oG_le_omega hx0 hx1 n).trans hvω, hv2.trans ?_⟩
    have h2 : 1 / (1 - x) ≤ oG x n * ρ := by
      rw [div_lt_iff₀ (by linarith)] at hn
      exact hn.le
    calc 1 / (1 - x) * Y ≤ oG x n * ρ * Y := mul_le_mul_of_nonneg_right h2 hY
      _ = oG x n * Y * ρ := by ring
  · rw [not_le] at hvω
    obtain ⟨n, hn⟩ := key v hvω
    have hex : ∃ k : ℕ, v < oG x (A + k + 1) :=
      ⟨n, hn.trans_le (oG_mono hx0 (by omega))⟩
    classical
    obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, v < oG x (A + k + 1) ∧ ∀ m < k, ¬ v < oG x (A + m + 1) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    have hle : oG x (A + k) ≤ v := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0]
        simpa using hv1
      · have h := hmin (k - 1) (by omega)
        rw [not_lt] at h
        have e : A + (k - 1) + 1 = A + k := by omega
        rwa [e] at h
    refine ⟨A + k, hle, ?_⟩
    have h3 : v ≤ oG x (A + k) * Y := hk.le.trans (hstep (A + k) (by omega))
    have h4 : 0 ≤ oG x (A + k) * Y := mul_nonneg (oG_pos hx0 _).le hY
    nlinarith

/-! ### Local factors of `σ_{-r}` -/

theorem oX_pos {p : ℕ} (hp : p.Prime) (r : ℝ) : 0 < (p : ℝ) ^ (-r) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.2 hp.pos) _

theorem oX_lt_one {p : ℕ} (hp : p.Prime) {r : ℝ} (hr : 0 < r) : (p : ℝ) ^ (-r) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem sigmaR_prime_pow_eq_oG {p : ℕ} (hp : p.Prime) (r : ℝ) (e : ℕ) :
    sigmaR (-r) (p ^ e) = oG ((p : ℝ) ^ (-r)) e := by
  rw [sigmaR_prime_pow _ hp, oG]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_pow_comm (Nat.cast_nonneg p)]

theorem sigmaR_localBound4 {r : ℝ} (hr : 4 ≤ r) : LocalBound4 (sigmaR (-r)) := by
  intro q hq e
  rw [sigmaR_prime_pow_eq_oG hq]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hx0 := oX_pos hq r
  have hx1 := oX_lt_one hq (r := r) (by linarith)
  have hx4 : (q : ℝ) ^ (-r) ≤ ((q : ℝ) ^ 4)⁻¹ := by
    calc (q : ℝ) ^ (-r) ≤ (q : ℝ) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
      _ = ((q : ℝ) ^ 4)⁻¹ := by
          rw [Real.rpow_neg (by positivity)]
          norm_cast
  have hq4 : (1 : ℝ) < (q : ℝ) ^ 4 := one_lt_pow₀ hq1 (by norm_num)
  have hinv : ((q : ℝ) ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq4
  calc oG ((q : ℝ) ^ (-r)) e ≤ 1 / (1 - (q : ℝ) ^ (-r)) := oG_le_omega hx0.le hx1 e
    _ ≤ 1 / (1 - ((q : ℝ) ^ 4)⁻¹) := by
        apply one_div_le_one_div_of_le
        · linarith
        · linarith
    _ = (q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1) := by
        have h0 : (q : ℝ) ^ 4 ≠ 0 := by positivity
        have h1 : (q : ℝ) ^ 4 - 1 ≠ 0 := by linarith
        field_simp

theorem ordinary_one_add_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his]
    have h1 := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have h2 := ha i (Finset.mem_insert_self i s)
    have h3 : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj => ha j (Finset.mem_insert_of_mem hj)
    nlinarith

theorem sigmaR_largeOK {r : ℝ} (hr4 : 4 ≤ r) (hr : r ≤ 108 / 25) {q : ℕ} (hq : q.Prime)
    (h19 : 19 < q) : LargeOK (sigmaR (-r)) q := by
  have hf : IsMul (sigmaR (-r)) := sigmaR_isMul _
  have h4 : LocalBound4 (sigmaR (-r)) := sigmaR_localBound4 hr4
  have hb := bdd_of_localBound4 hf h4
  have h23 : 23 ≤ q := by
    by_contra hlt
    rw [not_le] at hlt
    interval_cases q <;> norm_num at hq
  obtain ⟨F, hF, hsum⟩ := density (r := r) (by linarith) hr hq h23
  have hx0 : 0 < (q : ℝ) ^ (-r) := oX_pos hq r
  have hx1 : (q : ℝ) ^ (-r) < 1 := oX_lt_one hq (by linarith)
  have htail : 1 + (q : ℝ) ^ (-r) ≤ tail (sigmaR (-r)) q := by
    have hrough : Rough q (∏ q' ∈ F, q') := by
      refine ⟨Finset.prod_pos fun q' hq' => (hF q' hq').1.pos, fun p hp hdvd => ?_⟩
      obtain ⟨q', hq', hpq'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
      have := (Nat.prime_dvd_prime_iff_eq hp (hF q' hq').1).1 hpq'
      rw [this]
      exact (hF q' hq').2
    have hval : sigmaR (-r) (∏ q' ∈ F, q') = ∏ q' ∈ F, (1 + (q' : ℝ) ^ (-r)) := by
      rw [isMul_prod_coprime hf F (fun q' => q')
        (fun i hi j hj hij => (Nat.coprime_primes (hF i hi).1 (hF j hj).1).2 hij)]
      refine Finset.prod_congr rfl fun q' hq' => ?_
      have := sigmaR_prime_pow_eq_oG (hF q' hq').1 r 1
      rw [pow_one] at this
      rw [this, oG_succ, oG_zero, zero_add, pow_one]
    calc 1 + (q : ℝ) ^ (-r) ≤ 1 + ∑ q' ∈ F, (q' : ℝ) ^ (-r) := by linarith
      _ ≤ ∏ q' ∈ F, (1 + (q' : ℝ) ^ (-r)) :=
          ordinary_one_add_sum_le_prod F (fun q' => (q' : ℝ) ^ (-r))
            (fun q' _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = sigmaR (-r) (∏ q' ∈ F, q') := hval.symm
      _ ≤ tail (sigmaR (-r)) q := le_tail hb hrough
  intro v hv1 hv2 ρ hρ
  have hfe : ∀ e, sigmaR (-r) (q ^ e) = oG ((q : ℝ) ^ (-r)) e :=
    fun e => sigmaR_prime_pow_eq_oG hq r e
  have hpred : tail (sigmaR (-r)) (q - 1) ≤ 1 / (1 - (q : ℝ) ^ (-r)) * tail (sigmaR (-r)) q :=
    tail_pred_le hf hb hq (fun e => by rw [hfe]; exact oG_le_omega hx0.le hx1 e)
  have hT1 : 1 ≤ tail (sigmaR (-r)) q := one_le_tail hf hb q
  obtain ⟨e, he1, he2⟩ := oG_chain hx0.le hx1 (A := 0) (Y := tail (sigmaR (-r)) q) (by linarith)
    (fun e _ => (oG_succ_le hx0.le e).trans
      (mul_le_mul_of_nonneg_left htail (oG_pos hx0.le e).le))
    (by rw [oG_zero]; exact hv1) (hv2.trans hpred) hρ
  exact ⟨e, by rw [hfe]; exact he1, by rw [hfe]; exact he2⟩

/-! ### Integer bounds for `S * ω` -/

/-- `S * ω ≤ ⌊S² / (S - L - 1)⌋ + 1` when `S x ≤ L + 1 < S`. -/
theorem oOmega_upper {S L : ℕ} {x : ℝ} (hLS : L + 1 < S) (hx : (S : ℝ) * x ≤ L + 1) :
    (S : ℝ) * (1 / (1 - x)) ≤ ((S * S / (S - L - 1) + 1 : ℕ) : ℝ) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hd : 0 < S - L - 1 := by omega
  have hdr : ((S - L - 1 : ℕ) : ℝ) = (S : ℝ) - L - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hLSr : (L : ℝ) + 1 < S := by exact_mod_cast hLS
  have h1x : 0 < 1 - x := by
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  have hlt := Nat.lt_mul_div_succ (S * S) hd
  have hlt' : (S : ℝ) * S < ((S : ℝ) - L - 1) * ((S * S / (S - L - 1) + 1 : ℕ) : ℝ) := by
    rw [← hdr]
    exact_mod_cast hlt
  have hN : (0 : ℝ) ≤ ((S * S / (S - L - 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [mul_one_div, div_le_iff₀ h1x]
  have h5 : (S : ℝ) * S < (S : ℝ) * (((S * S / (S - L - 1) + 1 : ℕ) : ℝ) * (1 - x)) := by
    nlinarith
  exact le_of_lt (lt_of_mul_lt_mul_left h5 hSr.le)

/-- `⌊S² / (S - L)⌋ ≤ S * ω` when `L ≤ S x` and `L < S`. -/
theorem oOmega_lower {S L : ℕ} {x : ℝ} (hLS : L < S) (hx1 : x < 1) (hx : (L : ℝ) ≤ S * x) :
    ((S * S / (S - L) : ℕ) : ℝ) ≤ (S : ℝ) * (1 / (1 - x)) := by
  have h1x : 0 < 1 - x := by linarith
  have hSr : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hdr : ((S - L : ℕ) : ℝ) = (S : ℝ) - L := Nat.cast_sub hLS.le
  have hle := Nat.div_mul_le_self (S * S) (S - L)
  have hle' : ((S * S / (S - L) : ℕ) : ℝ) * ((S : ℝ) - L) ≤ (S : ℝ) * S := by
    rw [← hdr]
    exact_mod_cast hle
  have hM : (0 : ℝ) ≤ ((S * S / (S - L) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [mul_one_div, le_div_iff₀ h1x]
  have h5 : (S : ℝ) * (((S * S / (S - L) : ℕ) : ℝ) * (1 - x)) ≤ (S : ℝ) * S := by
    nlinarith
  exact le_of_mul_le_mul_left h5 hSr

/-! ### Bounds for the tail -/

theorem oTail_lower {r : ℝ} (hr4 : 4 ≤ r) {S X : ℕ} (hS : 0 < S) {tbl : List (ℕ × ℕ)}
    (hnd : (tbl.map Prod.fst).Nodup)
    (hmem : ∀ q : ℕ, q ∈ tbl.map Prod.fst ↔ (q.Prime ∧ 19 < q ∧ q ≤ X))
    (hL : ∀ qL ∈ tbl, (qL.2 : ℝ) ≤ S * (qL.1 : ℝ) ^ (-r) ∧
      (S : ℝ) * (qL.1 : ℝ) ^ (-r) ≤ qL.2 + 1)
    {tLo : ℕ}
    (hlo : tLo * S ^ tbl.length ≤ S * (tbl.map fun qL => S + qL.2 + qL.2 * qL.2 / S).prod) :
    (tLo : ℝ) ≤ S * tail (sigmaR (-r)) 19 := by
  have hf : IsMul (sigmaR (-r)) := sigmaR_isMul _
  have h4 : LocalBound4 (sigmaR (-r)) := sigmaR_localBound4 hr4
  have hb := bdd_of_localBound4 hf h4
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hrough : Rough 19 (∏ q ∈ (Finset.Ioc 19 X).filter Nat.Prime, q ^ 2) := by
    refine ⟨Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.1 hq).2.pos 2,
      fun p hp hdvd => ?_⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hq' := Finset.mem_filter.1 hq
    have := (Nat.prime_dvd_prime_iff_eq hp hq'.2).1 (hp.dvd_of_dvd_pow hpq)
    rw [this]
    exact (Finset.mem_Ioc.1 hq'.1).1
  have hval : sigmaR (-r) (∏ q ∈ (Finset.Ioc 19 X).filter Nat.Prime, q ^ 2) =
      ∏ q ∈ (Finset.Ioc 19 X).filter Nat.Prime, sigmaR (-r) (q ^ 2) :=
    isMul_prod_coprime hf _ (fun q => q ^ 2) (fun i hi j hj hij =>
      Nat.Coprime.pow 2 2
        ((Nat.coprime_primes (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2).2 hij))
  have h1 : ∏ q ∈ (Finset.Ioc 19 X).filter Nat.Prime, sigmaR (-r) (q ^ 2) ≤
      tail (sigmaR (-r)) 19 := hval ▸ le_tail hb hrough
  rw [prod_primes_eq_tbl hnd hmem (fun q => sigmaR (-r) (q ^ 2))] at h1
  have h2 := (list_prod_bounds hSr tbl (fun q => sigmaR (-r) (q ^ 2))
    (fun qL => S + qL.2 + qL.2 * qL.2 / S)
    (fun qL => ⌈(S : ℝ) * sigmaR (-r) (qL.1 ^ 2)⌉₊) ?_).1
  · have h3 : ((tLo * S ^ tbl.length : ℕ) : ℝ) ≤
        ((S * (tbl.map fun qL => S + qL.2 + qL.2 * qL.2 / S).prod : ℕ) : ℝ) := by
      exact_mod_cast hlo
    simp only [Nat.cast_mul, Nat.cast_pow] at h3
    have hpow : (0 : ℝ) < (S : ℝ) ^ tbl.length := pow_pos hSr _
    have h5 : (tLo : ℝ) * (S : ℝ) ^ tbl.length ≤
        (S : ℝ) * tail (sigmaR (-r)) 19 * (S : ℝ) ^ tbl.length := by
      calc (tLo : ℝ) * (S : ℝ) ^ tbl.length
          ≤ (S : ℝ) * ((tbl.map fun qL => S + qL.2 + qL.2 * qL.2 / S).prod : ℕ) := h3
        _ ≤ (S : ℝ) * ((S : ℝ) ^ tbl.length *
              (tbl.map fun qL => sigmaR (-r) (qL.1 ^ 2)).prod) :=
            mul_le_mul_of_nonneg_left h2 hSr.le
        _ ≤ (S : ℝ) * ((S : ℝ) ^ tbl.length * tail (sigmaR (-r)) 19) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hpow.le) hSr.le
        _ = (S : ℝ) * tail (sigmaR (-r)) 19 * (S : ℝ) ^ tbl.length := by ring
    exact le_of_mul_le_mul_right h5 hpow
  · intro qL hqL
    refine ⟨?_, Nat.le_ceil _⟩
    have hq : qL.1.Prime := ((hmem qL.1).1 (List.mem_map_of_mem hqL)).1
    obtain ⟨hL1, -⟩ := hL qL hqL
    have hx0 := oX_pos hq r
    rw [sigmaR_prime_pow_eq_oG hq, oG_succ, oG_succ, oG_zero]
    have hdiv : ((qL.2 * qL.2 / S : ℕ) : ℝ) ≤ (qL.2 : ℝ) * qL.2 / S := by
      have := Nat.cast_div_le (α := ℝ) (m := qL.2 * qL.2) (n := S)
      rwa [Nat.cast_mul] at this
    have hsq : (qL.2 : ℝ) * qL.2 / S ≤ (S : ℝ) * ((qL.1 : ℝ) ^ (-r)) ^ 2 := by
      rw [div_le_iff₀ hSr]
      have hL0 : (0 : ℝ) ≤ qL.2 := Nat.cast_nonneg _
      nlinarith
    rw [Nat.cast_add, Nat.cast_add, zero_add, pow_one]
    linarith

theorem oTail_upper {r : ℝ} (hr4 : 4 ≤ r) {S X : ℕ} (hS : 0 < S) (hX : 19 ≤ X)
    {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    (hmem : ∀ q : ℕ, q ∈ tbl.map Prod.fst ↔ (q.Prime ∧ 19 < q ∧ q ≤ X))
    (hL : ∀ qL ∈ tbl, (qL.2 : ℝ) ≤ S * (qL.1 : ℝ) ^ (-r) ∧
      (S : ℝ) * (qL.1 : ℝ) ^ (-r) ≤ qL.2 + 1)
    (hLS : ∀ qL ∈ tbl, qL.2 + 1 < S) {tHi : ℕ}
    (hhi : S * (tbl.map fun qL => S * S / (S - qL.2 - 1) + 1).prod * (X ^ 3 + 1)
      ≤ tHi * S ^ tbl.length * X ^ 3) :
    (S : ℝ) * tail (sigmaR (-r)) 19 ≤ tHi := by
  have hf : IsMul (sigmaR (-r)) := sigmaR_isMul _
  have h4 : LocalBound4 (sigmaR (-r)) := sigmaR_localBound4 hr4
  have hb := bdd_of_localBound4 hf h4
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hω : ∀ q : ℕ, q.Prime → ∀ e : ℕ,
      sigmaR (-r) (q ^ e) ≤ (fun q : ℕ => 1 / (1 - (q : ℝ) ^ (-r))) q := fun q hq e => by
    rw [sigmaR_prime_pow_eq_oG hq]
    exact oG_le_omega (oX_pos hq r).le (oX_lt_one hq (by linarith)) e
  have h1 := tail_le_prod hf hb (fun q : ℕ => 1 / (1 - (q : ℝ) ^ (-r))) hω hX
  rw [prod_primes_eq_tbl hnd hmem (fun q : ℕ => 1 / (1 - (q : ℝ) ^ (-r)))] at h1
  have h2 := tail_le_of_localBound4 hf h4 (X := X) (by omega)
  have h3 := list_prod_bounds hSr tbl (fun q : ℕ => 1 / (1 - (q : ℝ) ^ (-r)))
    (fun _ => 0) (fun qL => S * S / (S - qL.2 - 1) + 1) ?_
  · obtain ⟨h3a, h3b⟩ := h3
    have hXr : (0 : ℝ) < (X : ℝ) ^ 3 := by
      have : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      positivity
    have hpow : (0 : ℝ) < (S : ℝ) ^ tbl.length := pow_pos hSr _
    have hprod : 0 ≤ (tbl.map fun qL => (fun q : ℕ => 1 / (1 - (q : ℝ) ^ (-r))) qL.1).prod := by
      have h0 : (0 : ℝ) ≤ (S : ℝ) ^ tbl.length *
          (tbl.map fun qL => (fun q : ℕ => 1 / (1 - (q : ℝ) ^ (-r))) qL.1).prod :=
        le_trans (Nat.cast_nonneg _) h3a
      exact nonneg_of_mul_nonneg_right h0 hpow
    have h5 : ((S * (tbl.map fun qL => S * S / (S - qL.2 - 1) + 1).prod * (X ^ 3 + 1) : ℕ) : ℝ)
        ≤ ((tHi * S ^ tbl.length * X ^ 3 : ℕ) : ℝ) := by exact_mod_cast hhi
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h5
    have hT0 : 0 ≤ tail (sigmaR (-r)) X := le_trans zero_le_one (one_le_tail hf hb X)
    have h6 : (S : ℝ) * tail (sigmaR (-r)) 19 * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3) ≤
        (tHi : ℝ) * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3) := by
      calc (S : ℝ) * tail (sigmaR (-r)) 19 * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3)
          ≤ (S : ℝ) * ((tbl.map fun qL => (fun q : ℕ => 1 / (1 - (q : ℝ) ^ (-r))) qL.1).prod *
              (1 + 1 / (X : ℝ) ^ 3)) * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hSr.le)
              (mul_pos hpow hXr).le
            exact h1.trans (mul_le_mul_of_nonneg_left h2 hprod)
        _ = (S : ℝ) * ((S : ℝ) ^ tbl.length *
              (tbl.map fun qL => (fun q : ℕ => 1 / (1 - (q : ℝ) ^ (-r))) qL.1).prod) *
              ((X : ℝ) ^ 3 + 1) := by
            field_simp
        _ ≤ (S : ℝ) * ((tbl.map fun qL => S * S / (S - qL.2 - 1) + 1).prod : ℕ) *
              ((X : ℝ) ^ 3 + 1) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3b hSr.le) ?_
            positivity
        _ ≤ (tHi : ℝ) * (S : ℝ) ^ tbl.length * (X : ℝ) ^ 3 := h5
        _ = (tHi : ℝ) * ((S : ℝ) ^ tbl.length * (X : ℝ) ^ 3) := by ring
    exact le_of_mul_le_mul_right h6 (mul_pos hpow hXr)
  · intro qL hqL
    have hq : qL.1.Prime := ((hmem qL.1).1 (List.mem_map_of_mem hqL)).1
    obtain ⟨-, hL2⟩ := hL qL hqL
    have hx0 := oX_pos hq r
    have hx1 := oX_lt_one hq (r := r) (by linarith)
    refine ⟨?_, oOmega_upper (hLS qL hqL) hL2⟩
    have : (0 : ℝ) ≤ 1 / (1 - (qL.1 : ℝ) ^ (-r)) := by
      apply div_nonneg zero_le_one
      linarith
    simpa using mul_nonneg hSr.le this

/-! ### The options for a small prime -/

/-- The real options for a small prime with `x = p^(-r)`: the block `{e ≥ A}` and the singletons
`e < A`. -/
noncomputable def oOptsR (x : ℝ) (A : ℕ) : List (ℝ × ℝ) :=
  (oG x A, 1 / (1 - x)) :: (List.range A).map fun e => (oG x e, oG x e)

theorem oLoHi_bounds {S : ℕ} {x : ℝ} {Ls : List ℕ}
    (hL : ∀ j < Ls.length, (Ls.getD j 0 : ℝ) ≤ S * x ^ (j + 1) ∧
      (S : ℝ) * x ^ (j + 1) ≤ Ls.getD j 0 + 1)
    {e : ℕ} (he : e ≤ Ls.length) :
    (oLo S Ls e : ℝ) ≤ S * oG x e ∧ (S : ℝ) * oG x e ≤ oHi S Ls e := by
  induction e with
  | zero => simp [oLo, oHi, oG_zero]
  | succ e ih =>
    have he' : e < Ls.length := he
    obtain ⟨ih1, ih2⟩ := ih he'.le
    obtain ⟨h1, h2⟩ := hL e he'
    have hsum : (Ls.take (e + 1)).sum = (Ls.take e).sum + Ls.getD e 0 := by
      rw [List.sum_take_succ _ _ he', List.getD_eq_getElem _ _ he']
    simp only [oLo, oHi] at ih1 ih2 ⊢
    rw [hsum, oG_succ]
    push_cast at ih1 ih2 ⊢
    constructor <;> linarith

theorem oPrimeOK_sound {a b S tLo p : ℕ} {Ls : List ℕ} (hb : 0 < b) (hp : p.Prime)
    (h : oPrimeOK a b S tLo p Ls = true) :
    1 ≤ Ls.length ∧ Ls.getD 0 0 + 1 < S ∧
    (∀ j < Ls.length, (Ls.getD j 0 : ℝ) ≤ S * ((p : ℝ) ^ (-((a : ℝ) / b))) ^ (j + 1) ∧
      (S : ℝ) * ((p : ℝ) ^ (-((a : ℝ) / b))) ^ (j + 1) ≤ Ls.getD j 0 + 1) ∧
    oHi S Ls Ls.length * S ≤ oLo S Ls (Ls.length - 1) * tLo := by
  simp only [oPrimeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun j hj => ?_, h4⟩
  have := lOK_sound hb (pow_pos hp.pos (j + 1)) (h3 j hj)
  rw [Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg p)] at this
  exact this

theorem oOpts_isBnd {S : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {Ls : List ℕ}
    (hlen : 1 ≤ Ls.length) (hL0 : Ls.getD 0 0 + 1 < S)
    (hL : ∀ j < Ls.length, (Ls.getD j 0 : ℝ) ≤ S * x ^ (j + 1) ∧
      (S : ℝ) * x ^ (j + 1) ≤ Ls.getD j 0 + 1) :
    List.Forall₂ (IsBnd (S : ℝ)) (oOptsR x (Ls.length - 1)) (oOptsB S Ls) := by
  unfold oOptsR oOptsB
  refine List.Forall₂.cons ?_ ?_
  · obtain ⟨h1, h2⟩ := oLoHi_bounds hL (e := Ls.length - 1) (by omega)
    obtain ⟨h3, h4⟩ := hL 0 (by omega)
    simp only [zero_add, pow_one] at h3 h4
    exact ⟨oG_le_omega hx0 hx1 _, h1, h2, oOmega_lower (by omega) hx1 h3, oOmega_upper hL0 h4⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro e he
    obtain ⟨h1, h2⟩ := oLoHi_bounds hL (e := e) (by have := List.mem_range.1 he; omega)
    exact ⟨le_refl _, h1, h2, h1, h2⟩

theorem oMerge {S tLo : ℕ} (hS : 0 < S) {x T : ℝ} (hx0 : 0 ≤ x) {Ls : List ℕ}
    (hlen : 1 ≤ Ls.length)
    (hL : ∀ j < Ls.length, (Ls.getD j 0 : ℝ) ≤ S * x ^ (j + 1) ∧
      (S : ℝ) * x ^ (j + 1) ≤ Ls.getD j 0 + 1)
    (htl : (tLo : ℝ) ≤ S * T)
    (hchk : oHi S Ls Ls.length * S ≤ oLo S Ls (Ls.length - 1) * tLo) :
    oG x (Ls.length - 1 + 1) ≤ oG x (Ls.length - 1) * T := by
  have hA : Ls.length - 1 + 1 = Ls.length := by omega
  rw [hA]
  obtain ⟨-, h2⟩ := oLoHi_bounds hL (e := Ls.length) le_rfl
  obtain ⟨h1, -⟩ := oLoHi_bounds hL (e := Ls.length - 1) (by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hc : (oHi S Ls Ls.length : ℝ) * S ≤ (oLo S Ls (Ls.length - 1) : ℝ) * tLo := by
    exact_mod_cast hchk
  have h3 : (S : ℝ) * oG x Ls.length * S ≤ (S : ℝ) * oG x (Ls.length - 1) * (S * T) := by
    calc (S : ℝ) * oG x Ls.length * S ≤ (oHi S Ls Ls.length : ℝ) * S :=
          mul_le_mul_of_nonneg_right h2 hSr.le
      _ ≤ (oLo S Ls (Ls.length - 1) : ℝ) * tLo := hc
      _ ≤ (S : ℝ) * oG x (Ls.length - 1) * (S * T) :=
          mul_le_mul h1 htl (Nat.cast_nonneg _) (mul_nonneg hSr.le (oG_pos hx0 _).le)
  have h5 : (S : ℝ) * S * oG x Ls.length ≤ (S : ℝ) * S * (oG x (Ls.length - 1) * T) := by
    linarith
  exact le_of_mul_le_mul_left h5 (mul_pos hSr hSr)

theorem oOpts_valid {f : ℕ → ℝ} {P p : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hfe : ∀ e, f (p ^ e) = oG x e) {A : ℕ} (hT : 1 ≤ tail f P)
    (hmerge : oG x (A + 1) ≤ oG x A * tail f P) :
    OptsValid f P p (oOptsR x A) := by
  have hstep : ∀ e, A ≤ e → oG x (e + 1) ≤ oG x e * tail f P := by
    intro e he
    have h1 : x ^ (e + 1) ≤ x ^ (A + 1) := pow_le_pow_of_le_one hx0 hx1.le (by omega)
    have h2 : oG x A ≤ oG x e := oG_mono hx0 he
    have h3 : x ^ (A + 1) ≤ oG x A * (tail f P - 1) := by
      rw [oG_succ] at hmerge
      linarith
    have h4 : oG x A * (tail f P - 1) ≤ oG x e * (tail f P - 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    rw [oG_succ]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    simp only [oOptsR, List.mem_cons, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨e, -, rfl⟩
    · exact ⟨oG_pos hx0 A, oG_le_omega hx0 hx1 A⟩
    · exact ⟨oG_pos hx0 e, le_refl _⟩
  · intro e
    rw [hfe]
    by_cases he : e < A
    · refine ⟨(oG x e, oG x e), ?_, le_refl _, le_refl _⟩
      simp only [oOptsR, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨e, he, rfl⟩
    · refine ⟨(oG x A, 1 / (1 - x)), ?_, oG_mono hx0 (by omega), oG_le_omega hx0 hx1 e⟩
      simp only [oOptsR, List.mem_cons, true_or]
  · intro o ho Y hY v hv1 hv2 ρ hρ
    simp only [oOptsR, List.mem_cons, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨e, -, rfl⟩
    · obtain ⟨e, he1, he2⟩ := oG_chain hx0 hx1 (A := A) (Y := Y) (by linarith)
        (fun e he => (hstep e he).trans (mul_le_mul_of_nonneg_left hY (oG_pos hx0 e).le))
        hv1 hv2 hρ
      exact ⟨e, by rw [hfe]; exact he1, by rw [hfe]; exact he2⟩
    · refine ⟨e, by rw [hfe]; exact hv1, ?_⟩
      rw [hfe]
      have h0 : 0 ≤ oG x e * Y := mul_nonneg (oG_pos hx0 e).le (by linarith)
      have hv2' : v ≤ oG x e * Y := hv2
      nlinarith

/-! ### Assembling the lists -/

theorem ordinary_forall₂_zipWith_left {α β γ : Type*} {Q : α → β → Prop} {R : α → γ → Prop}
    {F : α → β → γ} (hQR : ∀ a b, Q a b → R a (F a b)) {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ Q l₁ l₂) : List.Forall₂ R l₁ (List.zipWith F l₁ l₂) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hQR _ _ hab) ih

theorem ordinary_forall₂_zipWith_map {α β γ δ : Type*} {Q : α → β → Prop} {R : γ → δ → Prop}
    {F : α → β → γ} {G : β → δ} (hQR : ∀ a b, Q a b → R (F a b) (G b)) {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ Q l₁ l₂) :
    List.Forall₂ R (List.zipWith F l₁ l₂) (l₂.map G) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hQR _ _ hab) ih

/-! ### Soundness of the certificate -/

/-- **Soundness.** If the certificate check succeeds for `r = a/b ∈ [4, 108/25]`, then the closure
of the range of `σ_{-r}` has exactly `c.N` connected components. -/
theorem OCert.sound (a b : ℕ) (c : OCert) (hb : 0 < b) (h4 : 4 * b ≤ a) (hr : 25 * a ≤ 108 * b)
    (h : c.check a b = true) :
    numComponents (closure (posRange (sigmaR (-((a : ℝ) / b))))) = c.N := by
  simp only [OCert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hS, hX⟩, hlen⟩, hsmallchk⟩, htbl⟩, htail⟩, hN⟩ := h
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hr4 : (4 : ℝ) ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ hbr]
    exact_mod_cast h4
  have hr108 : (a : ℝ) / b ≤ 108 / 25 := by
    rw [div_le_div_iff₀ hbr (by norm_num)]
    exact_mod_cast (by omega : a * 25 ≤ 108 * b)
  have hr0 : (0 : ℝ) < (a : ℝ) / b := by linarith
  have hf : IsMul (sigmaR (-((a : ℝ) / b))) := sigmaR_isMul _
  have hlb : LocalBound4 (sigmaR (-((a : ℝ) / b))) := sigmaR_localBound4 hr4
  have hbd := bdd_of_localBound4 hf hlb
  have hsm := hsmall_of_localBound4 hf hlb
  have hT1 : 1 ≤ tail (sigmaR (-((a : ℝ) / b))) 19 := one_le_tail hf hbd 19
  obtain ⟨hnd, hmem, hL⟩ := tblOK_sound hb htbl
  simp only [oTailOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htail
  obtain ⟨⟨hLS, hlo⟩, hhi⟩ := htail
  have htl : (c.tLo : ℝ) ≤ c.S * tail (sigmaR (-((a : ℝ) / b))) 19 :=
    oTail_lower hr4 hS hnd hmem hL hlo
  have hth : (c.S : ℝ) * tail (sigmaR (-((a : ℝ) / b))) 19 ≤ c.tHi :=
    oTail_upper hr4 hS hX hnd hmem hL hLS hhi
  have hprimes : ∀ p ∈ smallPrimesO, p.Prime ∧ p ≤ 19 := by
    intro p hp
    simp only [smallPrimesO, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hQ : List.Forall₂ (fun p Ls => p.Prime ∧ oPrimeOK a b c.S c.tLo p Ls = true)
      smallPrimesO c.small := by
    rw [List.forall₂_iff_zip]
    refine ⟨by rw [hlen]; rfl, fun {p Ls} hpl => ⟨?_, hsmallchk (p, Ls) hpl⟩⟩
    exact (hprimes p (List.of_mem_zip hpl).1).1
  have hvalid : List.Forall₂ (OptsValid (sigmaR (-((a : ℝ) / b))) 19) smallPrimesO
      (List.zipWith
        (fun (p : ℕ) (Ls : List ℕ) => oOptsR ((p : ℝ) ^ (-((a : ℝ) / b))) (Ls.length - 1))
        smallPrimesO c.small) := by
    refine ordinary_forall₂_zipWith_left (fun p Ls hpl => ?_) hQ
    obtain ⟨hp, hchk⟩ := hpl
    obtain ⟨hlen1, -, hLp, hmrg⟩ := oPrimeOK_sound hb hp hchk
    have hx0 := oX_pos hp ((a : ℝ) / b)
    have hx1 := oX_lt_one hp hr0
    exact oOpts_valid hx0.le hx1 (fun e => sigmaR_prime_pow_eq_oG hp _ e) hT1
      (oMerge hS hx0.le hlen1 hLp htl hmrg)
  have hbnd : List.Forall₂ (List.Forall₂ (IsBnd (c.S : ℝ)))
      (List.zipWith
        (fun (p : ℕ) (Ls : List ℕ) => oOptsR ((p : ℝ) ^ (-((a : ℝ) / b))) (Ls.length - 1))
        smallPrimesO c.small) (c.small.map (oOptsB c.S)) := by
    refine ordinary_forall₂_zipWith_map (fun p Ls hpl => ?_) hQ
    obtain ⟨hp, hchk⟩ := hpl
    obtain ⟨hlen1, hL0, hLp, -⟩ := oPrimeOK_sound hb hp hchk
    exact oOpts_isBnd (oX_pos hp _).le (oX_lt_one hp hr0) hlen1 hL0 hLp
  have hall : ∀ p : ℕ, p.Prime → p ≤ 19 → p ∈ smallPrimesO := by
    intro p hp hle
    interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  have hcl := closure_posRange_eq hf hbd (P := 19) (ps := smallPrimesO) (by decide) hprimes hall
    hvalid (fun q hq h19 => sigmaR_largeOK hr4 hr108 hq h19) hsm
  rw [hcl]
  exact count_sound hS hbnd hT1 htl hth hN

end DivRanges
