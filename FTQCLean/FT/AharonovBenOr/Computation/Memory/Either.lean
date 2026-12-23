/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Intersections

/-!
# Inclusion and exclusion at the join of two disjoint occurrence sets
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock RecordChronology

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ ρ σ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : Finset I → Z} {P : Finset J → Prop}

omit [DecidableEq I] in
theorem or_bound (g : Gauge Z) (W : Finset I → Z)
    (P R : Finset I → Prop) [DecidablePred P] [DecidablePred R] :
    g.size (∑ F with P F ∨ R F, W F) ≤
      g.size (∑ F with P F, W F) + g.size (∑ F with R F, W F) +
        g.size (∑ F with P F ∧ R F, W F) := by
  have he : (∑ F with P F ∨ R F, W F) = (∑ F with P F, W F) +
      (∑ F with R F, W F) + (-1 : ℤ) • (∑ F with P F ∧ R F, W F) := by
    rw [sum_filter, sum_filter, sum_filter, sum_filter, Finset.smul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : P i <;> by_cases k : R i <;> simp [h, k]
  rw [he]
  refine (g.add_le _ _).trans (add_le_add (g.add_le _ _) ?_)
  exact (g.zsmul_le _ _).trans (by simp)

theorem Charge.join {R : Finset I → Prop}
    (h : Charge P δ ρ) (r : Charge R δ σ) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) :
    Charge (fun F : Finset (J ⊕ I) => P F.toLeft ∨ R F.toRight)
      δ (ρ + σ + ρ * σ) := by
  classical
  intro V _ g W b hb hw
  let f : J ↪ J ⊕ I := ⟨Sum.inl, Sum.inl_injective⟩
  let e : I ↪ J ⊕ I := ⟨Sum.inr, Sum.inr_injective⟩
  have hf (F : Finset (J ⊕ I)) : F.toLeft = cut f F := by ext; simp [cut, f]
  have he (F : Finset (J ⊕ I)) : F.toRight = cut e F := by ext; simp [cut, e]
  have hor := or_bound g W (fun F => P (cut f F)) (fun F => R (cut e F))
  have hm := h.pair r f e (fun _ _ => Sum.inl_ne_inr) hb hδ hσ hw
  simp_rw [hf, he]
  rw [add_mul, add_mul, mul_assoc]
  exact hor.trans (add_le_add
    (add_le_add (h.single f hb hδ hw) (r.single e hb hδ hw)) hm)

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
