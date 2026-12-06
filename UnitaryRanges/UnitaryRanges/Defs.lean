/-
Real-number side of the definitions: the two divisor functions, the number of connected
components, "rough" numbers and tails, flat items, and the hypotheses of the structure theorem.
-/
import UnitaryRanges.Checker

namespace DivRanges

open Set

/-- The unitary divisor function `σ*_t(n) = ∑_{d ∣ n, gcd(d, n/d) = 1} d^t`. -/
noncomputable def unitarySigma (t : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), (d : ℝ) ^ t

/-- The divisor function `σ_t(n) = ∑_{d ∣ n} d^t` with a real exponent. -/
noncomputable def sigmaR (t : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ) ^ t

/-- The set of values of `f` on the positive integers. -/
def posRange (f : ℕ → ℝ) : Set ℝ := f '' {n | 0 < n}

/-- The number of connected components of a set of real numbers (with the subspace topology),
as an extended natural number. -/
noncomputable def numComponents (K : Set ℝ) : ℕ∞ := ENat.card (ConnectedComponents K)

/-- `b` bounds the real interval `[xy.1, xy.2]` at scale `sc`. -/
def IsBnd (sc : ℝ) (xy : ℝ × ℝ) (b : Bnd) : Prop :=
  xy.1 ≤ xy.2 ∧ (b.xl : ℝ) ≤ sc * xy.1 ∧ sc * xy.1 ≤ b.xh ∧
    (b.yl : ℝ) ≤ sc * xy.2 ∧ sc * xy.2 ≤ b.yh

/-- A multiplicative function with values `≥ 1`. -/
structure IsMul (f : ℕ → ℝ) : Prop where
  map_one : f 1 = 1
  map_mul : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b
  one_le : ∀ n : ℕ, 0 < n → 1 ≤ f n

/-- `n` is positive and all its prime factors are `> k`. -/
def Rough (k n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → k < p

/-- The supremum of `f` over the `k`-rough numbers. -/
noncomputable def tail (f : ℕ → ℝ) (k : ℕ) : ℝ := sSup (f '' {n | Rough k n})

/-- Flat items: one option `(lo, hi)` is chosen for each small prime and the options are
multiplied coordinatewise. -/
def flatR : List (List (ℝ × ℝ)) → List (ℝ × ℝ)
  | [] => [(1, 1)]
  | os :: rest => (flatR rest).flatMap fun xy => os.map fun o => (o.1 * xy.1, o.2 * xy.2)

/-- Validity of a list of options `(lo, hi)` for the prime `p`: every local factor `f (p ^ e)`
lies in one of the intervals `[lo, hi]`, and each interval `[lo, hi * Y]` (`Y ≥ tail f P`) is
"chained" by the local factors. -/
structure OptsValid (f : ℕ → ℝ) (P p : ℕ) (os : List (ℝ × ℝ)) : Prop where
  pos : ∀ o ∈ os, 0 < o.1 ∧ o.1 ≤ o.2
  cover : ∀ e : ℕ, ∃ o ∈ os, o.1 ≤ f (p ^ e) ∧ f (p ^ e) ≤ o.2
  fill : ∀ o ∈ os, ∀ Y : ℝ, tail f P ≤ Y → ∀ v : ℝ, o.1 ≤ v → v ≤ o.2 * Y → ∀ ρ : ℝ, 1 < ρ →
    ∃ e : ℕ, f (p ^ e) ≤ v ∧ v ≤ f (p ^ e) * Y * ρ

/-- The condition on a large prime `q`: its local factors chain the interval
`[1, tail f (q - 1)]` with steps of length at most `tail f q`. -/
def LargeOK (f : ℕ → ℝ) (q : ℕ) : Prop :=
  ∀ v : ℝ, 1 ≤ v → v ≤ tail f (q - 1) → ∀ ρ : ℝ, 1 < ρ →
    ∃ e : ℕ, f (q ^ e) ≤ v ∧ v ≤ f (q ^ e) * tail f q * ρ

/-- A crude uniform bound on the local factors (valid for both divisor functions when the
exponent is `≤ -4`). -/
def LocalBound4 (f : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → ∀ e : ℕ, f (q ^ e) ≤ (q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)

end DivRanges
