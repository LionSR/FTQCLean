/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ExactReset
import FTQCLean.FT.AharonovBenOr.Network.Read.Majority

/-!
# Physical majority with further corruption of measured symbols
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def copiesSpace (Q S : Ports) (n : ℕ) :=
  neighborhood (oneBlock S) n (KrausFamily.single (Code.repeat Q S))

theorem outside_symbol (s : Finset S) (b : BadPart Q s) (x : Wire S Q)
    (i : S) (hi : i ∉ s) : (siteSplit Q s).symm (b, (siteSplit Q s x).2) i = x i :=
  congrArg (fun v : BadPart Q s × GoodPart Q s => v.2 ⟨i, hi⟩)
    ((siteSplit Q s).apply_symm_apply (b, (siteSplit Q s x).2))

theorem copy_vote (q₀ : Q) {M : Act Q S one} (hm : M ∈ copiesSpace Q S n)
    (x : Wire S Q) (a : Wire one Q) (hx : M x a ≠ 0) (y : Wire S Q)
    (t : Finset S) (hy : ∀ i ∉ t, x i = y i)
    (ht : 2 * (n + t.card) < Fintype.card S) :
    Reader.voteRow S q₀ y = oneBasis Q a := by
  by_contra h
  apply hx
  refine Submodule.span_induction (p := fun N _ => N x a = 0) ?_ rfl ?_ ?_ hm
  · rintro _ ⟨s, hs, d, b, _, rfl⟩
    have he : (siteSplit Q s).symm (b, (siteSplit Q s x).2) ≠ fun _ => oneBasis Q a := by
      intro e
      apply h
      refine Reader.voted_row _ _ _ (s ∪ t) ?_ ?_
      · have h₁ := Limited.card hs
        have h₂ := card_union_le s t
        omega
      intro i hi
      have hh := not_or.mp (mt mem_union.mpr hi)
      rw [← hy i hh.2, ← outside_symbol s b x i hh.1, e]
    rw [KrausFamily.single_op]
    simp only [patch, Code.repeat, Matrix.of_apply, ite_eq_right he, ite_self]
  · intro A B _ _ ha hb
    rw [Matrix.add_apply, ha, hb, zero_add]
  intro c A _ ha
  rw [Matrix.smul_apply, ha, smul_zero]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
