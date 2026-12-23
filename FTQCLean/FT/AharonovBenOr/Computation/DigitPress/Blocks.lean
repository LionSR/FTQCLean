/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Groups
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Blank

/-!
# Joining the digit-specific memory array and the preparation bank
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open InputMap

theorem parallel {g : Adapter Q (words E T)} {V : Alphabet T}
    {Z : Implementation (alphabet (g.gates G)) V n}
    {u : Net G J A B} {v : Net G J C F} {a b c d l r}
    (p : Plan T (grid (side A C) E)) (hb : Numbering (A := B) b)
    (hu : RawRead g Z u (along p (fun i => (Sum.inl i.1, i.2))) a b l)
    (hv : RawRead g Z v (along p (fun i => (Sum.inr i.1, i.2))) c d r) :
    RawRead g Z (u.both v) p (concatenate a c) (concatenate b d) (l ++ r ++ [adjacent]) := by
  obtain ⟨i, hi, hx⟩ := hu
  obtain ⟨o, ho, hy⟩ := hv
  refine ⟨i.par o, ?_, ?_⟩
  · rw [expandFile, replace_adjacent]
    exact hi.par ho
  have he := (hx.par hy (hb.blocks E)).wires (splitGrid A C E) (splitGrid B F E)
  rw [concatenate_blocks, concatenate_blocks] at he
  cases p <;> exact he

theorem moving {D : Type} {a : D → Bits} {U : Type} (b : U → Bits)
    {l : ℕ → D → List (Token U)} (h : ∀ i, Fast a (file b) (l i))
    {k : D → ℕ} (hk : Fast a unary k) (n : ℕ) :
    Fast a (file b) (fun d => segments (fun i => l i d) (k d) n) := by
  induction n generalizing l with
  | zero => exact (flexible_repeat b).comp hk (h 0)
  | succ n ih =>
    exact Fast₂.append.comp (Fast₂.append.comp ((flexible_repeat b).comp hk (h 0))
      (ih (l := fun i => l (1 + i)) fun i => h _)) (Fast.const _)

theorem register [Nonempty X] {D : Type} {a : D → Bits} {U : Type} (b : U → Bits)
    {l : X → D → List (Token U)} (h : ∀ i, Fast a (file b) (l i))
    {k j : D → ℕ} (hk : Fast a unary k) (hj : Fast a unary j) :
    Fast a (file b) (fun d => registerFile (fun i => l i d) (k d) (j d)) :=
  (flexible_repeat b).comp hk
    (moving b (l := fun i => l (portAt X i)) (fun _ => h _) hj _)

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
