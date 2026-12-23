/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Output

/-!
# The range property through a clean last layer, with unrestricted logical inputs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

theorem sector_zero {T : Act Q S one} (ht : T ∈ sector c 0) :
    ∃ z : ℂ, T = z • c.embed := by
  let V := Submodule.span ℂ ({c.embed} : Set (Act Q S one))
  have hh : sector c 0 ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, d, b, _, rfl⟩
    have he : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (Limited.card hs))
    subst s
    have hx : patch (siteSplit Q ∅) d b c.embed = c.embed := by
      ext x i
      have h (u : BadPart Q (∅ : Finset S)) : (siteSplit Q ∅ x).1 = u := by
        funext j
        exact False.elim ((notMem_empty _) j.property)
      simp only [patch, ← h d, ← h b, ite_true, Prod.mk.eta, Equiv.symm_apply_apply]
    rw [KrausFamily.single_op, hx]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨z, he⟩ := Submodule.mem_span_singleton.mp (hh ht)
  exact ⟨z, he.symm⟩

theorem output_through (T : Act Q S one) (N : Matrix Q J ℂ) :
    outputBlock T * N = T * N.submatrix (oneBasis Q) id := by
  have he := Matrix.submatrix_mul_equiv T (N.submatrix (oneBasis Q) id)
    (Equiv.refl _) (oneBasis Q).symm (Equiv.refl _)
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.coe_refl,
    Function.id_comp, Matrix.submatrix_id_id] at he
  exact he

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

theorem whole (W : SetUp Q) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire A (words S Q)) ℂ} (hm : (release W S e).act 0 M)
    (c : Code Q S) :
    ∃ L : Matrix (Wire one Q) (Wire A Q) ℂ, M * encoded c A = c.embed * L := by
  obtain ⟨L, v, hl, he⟩ := closing W hm (fun _ => outputBlock c.embed)
  obtain ⟨z, hz⟩ := sector_zero (hl.act (sector_own c 0) le_rfl)
  refine ⟨z • (exit e v).submatrix (oneBasis Q) id, ?_⟩
  have hu : (show Mat (words S Q) (words S Q) from L) * outputBlock c.embed =
      z • outputBlock c.embed := by
    rw [block_apply, hz]
    rfl
  rw [hu, Matrix.smul_mul] at he
  have hh := output_through c.embed (exit e v)
  rw [Matrix.mul_smul]
  exact he.trans (congrArg (fun N => z • N) hh)

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
