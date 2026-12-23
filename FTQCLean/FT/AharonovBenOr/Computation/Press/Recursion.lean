/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Thirds

/-!
# Polynomial-time recursion over ternary plans with a file-size invariant
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

/-- Recompute each previous duration by a bounded counter. The program
is uniform in the duration even when each step expands the circuit. -/
theorem by_prior {D : Type} {a : D → Bits} {z : ℕ → D} {f : ℕ → D → D}
    {v : ℕ → ℕ} (hf : Fast₂ unary a a f) (he : ∀ t, f t (z (prior t)) = z t)
    (hv : Bound (length unary) v) (hs : ∀ t j, j ≤ t → (a (z j)).length ≤ v t) :
    Fast unary a z := by
  let c (t i : ℕ) := z (prior^[t - i] t)
  let g (t : ℕ) (p : ℕ × D) := f (prior^[t - (p.1 + 1)] t) p.2
  have hg : Fast₂ unary (both unary a) a g :=
    hf.comp (prior_many.comp Fast.fst
      (Fast₂.sub.comp Fast.fst (Fast.succ.comp (Fast.fst.comp Fast.snd))))
      (Fast.snd.comp Fast.snd)
  have hz : Fast unary a fun t => c t 0 := by
    apply (Fast.const (z 0)).of_eq
    intro t
    have := prior_small t t
    unfold c
    rw [Nat.sub_zero, show prior^[t] t = 0 by omega]
  have hi (t i : ℕ) (h : i < t) : g t (i, c t i) = c t (i + 1) := by
    simp only [g, c]
    rw [show t - i = t - (i + 1) + 1 by omega, Function.iterate_succ_apply', he]
  have hl (t i : ℕ) (_ : i ≤ t) := hs t _
    ((prior_small t (t - i)).trans (Nat.sub_le _ _))
  apply (Fast.recurse (s := c) (Fast.identity unary) hz hg hi hv hl).of_eq
  intro t
  simp [c]

theorem fixed_digit {D : Type} (a : D → Bits) (u : Fin 3 → D) :
    Fast unary a fun t => u (digit t) := by
  have h : Fast unary unary (fun t => (t - 1) % 3) :=
    Fast.snd.comp (thirds_fast.comp Fast.pred)
  apply ((Fast.isZero.comp h).cond (Fast.const (u 0))
    ((Fast₂.eq.comp h (Fast.const 1)).cond (Fast.const (u 1)) (Fast.const (u 2)))).of_eq
  intro t
  simp only [decide_eq_true_eq]
  split <;> [skip; split] <;> apply congrArg u <;> apply Fin.ext <;>
    simp only [digit] <;> omega

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
