/-
Computational core: a certified sweep that counts the connected components of a finite
union of closed real intervals, each of which is known only through integer bounds.

This file contains only definitions (no proofs), so that they can be evaluated by the kernel.
-/
import Mathlib

namespace DivRanges

/-- Integer bounds for a real interval `[x, y]` at some scale `sc`:
`xl ≤ sc * x ≤ xh` and `yl ≤ sc * y ≤ yh`. -/
structure Bnd where
  xl : ℕ
  xh : ℕ
  yl : ℕ
  yh : ℕ
deriving DecidableEq, Repr

/-- Fuel-based merge (structural recursion, so that the kernel can evaluate it).
When the fuel runs out the two lists are simply appended, so the result is always
a permutation of `l₁ ++ l₂`. -/
def mergeF {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l₂ => l₂
  | _ + 1, a :: l₁, [] => a :: l₁
  | n + 1, a :: l₁, b :: l₂ =>
    if le a b then a :: mergeF le n l₁ (b :: l₂) else b :: mergeF le n (a :: l₁) l₂

/-- Fuel-based merge sort; always returns a permutation of its input. -/
def msortF {α : Type} (le : α → α → Bool) : ℕ → List α → List α
  | 0, l => l
  | n + 1, l =>
    if l.length < 2 then l
    else mergeF le l.length (msortF le n (l.take (l.length / 2)))
      (msortF le n (l.drop (l.length / 2)))

/-- Sort a list of bounds by the lower bound `xl` of the left endpoint. -/
def msortB (l : List Bnd) : List Bnd := msortF (fun a b => decide (a.xl ≤ b.xl)) l.length l

/-- The sweep.  State: `sep` (everything in earlier chains is `≤ sep`, everything in the current
chain is `> sep`), `fx` (upper bound for the left endpoint of the first interval of the current
chain), `ry` (largest lower bound of a right endpoint in the current chain), `ryh` (largest upper
bound of a right endpoint seen so far).  Returns the number of chains started after the current
one, or `none` if some interval can be neither linked to the current chain nor separated from
everything before it. -/
def sweepAux : ℕ → ℕ → ℕ → ℕ → List Bnd → Option ℕ
  | _, _, _, _, [] => some 0
  | sep, fx, ry, ryh, it :: rest =>
    if sep < it.xl ∧ it.xh ≤ ry ∧ fx ≤ it.yl then
      sweepAux sep fx (max ry it.yl) (max ryh it.yh) rest
    else if ryh < it.xl then
      (sweepAux ryh it.xh it.yl (max ryh it.yh) rest).map (· + 1)
    else none

/-- Number of chains found by the sweep (`none` if the sweep is inconclusive). -/
def sweep : List Bnd → Option ℕ
  | [] => some 0
  | it :: rest => if 0 < it.xl then (sweepAux 0 it.xh it.yl it.yh rest).map (· + 1) else none

/-- Products of options: one option is chosen for each small prime. -/
def flatB : List (List Bnd) → List Bnd
  | [] => [⟨1, 1, 1, 1⟩]
  | os :: rest => (flatB rest).flatMap fun b =>
      os.map fun o => ⟨o.xl * b.xl, o.xh * b.xh, o.yl * b.yl, o.yh * b.yh⟩

/-- Multiply right endpoints by the tail (bounds `tLo`, `tHi` at scale `S`) and bring the left
endpoints to the same scale. -/
def finalB (S tLo tHi : ℕ) (bs : List Bnd) : List Bnd :=
  bs.map fun b => ⟨b.xl * S, b.xh * S, b.yl * tLo, b.yh * tHi⟩

/-- The certified component count. -/
def countB (S tLo tHi : ℕ) (optsB : List (List Bnd)) : Option ℕ :=
  sweep (msortB (finalB S tLo tHi (flatB optsB)))

end DivRanges
