/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.HistoryMatch

/-!
# Installing a coherent zero-state reserve in the private recovery tail

SIAM §4.11 uses one other *block* for the conditional swaps. It can
be entangled across sites. The label of a source branch is retained,
whereas its word is never measured. Orthogonality comes from the
separate physical reserve register.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport RecoveryFaultLocations JointExtractionFault JointPhaseExtractionFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p

omit [DecidableEq I] in
theorem reserve_unique {a b : W} {v u : In}
    (h : attachTailEmbedding a v = attachTailEmbedding b u) : a = b := by
  funext i
  exact congrFun h (i, .inr 1)

theorem reserve_gram (a b : W) :
    (basisInjection (attachTailEmbedding a))ᴴ * basisInjection (attachTailEmbedding b) =
      if a = b then (1 : Matrix In In ℂ) else 0 := by
  by_cases h : a = b
  · rw [h, ite_eq_left rfl, basisInjection_gram]
  rw [ite_eq_right h]
  ext v u
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [Matrix.conjTranspose_apply]
  by_cases he : x = attachTailEmbedding a v
  · have hn : x ≠ attachTailEmbedding b u := fun h' => h (reserve_unique (he.symm.trans h'))
    simp [basisInjection, hn]
  · simp [basisInjection, he]

variable (s : Source I p)

def attach : KrausFamily In Out :=
  ⟨s.Label, fun j => ∑ b, s.ket j b • basisInjection (attachTailEmbedding b)⟩

theorem attach_tp : (attach s).IsTP := by
  have he (j : s.Label) : ((attach s).op j)ᴴ * (attach s).op j =
      (∑ b, star (s.ket j b) * s.ket j b) • (1 : Matrix In In ℂ) := by
    change (∑ b, s.ket j b • basisInjection (attachTailEmbedding b))ᴴ *
      (∑ b, s.ket j b • basisInjection (attachTailEmbedding b)) = _
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, sum_smul]
    refine sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum, sum_eq_single_of_mem b (mem_univ _)]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, reserve_gram,
        ite_eq_left rfl, smul_smul]
    · intro a _ ha
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, reserve_gram,
        ite_eq_right (Ne.symm ha), smul_zero, smul_zero]
  change ∑ j : s.Label, ((attach s).op j)ᴴ * (attach s).op j = 1
  simp only [he, ← sum_smul, s.gram, one_smul]

def reserveHalf (d : I → Source I p) (A : KrausFamily In In) (T : KrausFamily Out Out) :
    KrausFamily W W :=
  let D := A.comp (prepare d)
  let N := T.comp (attach s)
  splitWork ⟨D.Index × N.Index, fun a => N.op a.2 * D.op a.1⟩

theorem reserveHalf_tp (d : I → Source I p) {A : KrausFamily In In} {T : KrausFamily Out Out}
    (hA : A.IsTP) (hT : T.IsTP) : (reserveHalf s d A T).IsTP := by
  apply splitWork_tp
  let D := A.comp (prepare d)
  let N := T.comp (attach s)
  have he : (N.comp D).IsTP := (hT.comp (attach_tp s)).comp (hA.comp (prepare_tp d))
  change (∑ j : N.Index × D.Index, (N.op j.1 * D.op j.2)ᴴ * (N.op j.1 * D.op j.2)) = 1 at he
  change (∑ j : D.Index × N.Index, (N.op j.2 * D.op j.1)ᴴ * (N.op j.2 * D.op j.1)) = 1
  rw [Fintype.sum_prod_type] at he ⊢
  exact sum_comm.trans he

theorem attached_slice (i : s.Label) (T : Matrix Out Out ℂ) (k : Env) (X : Matrix In W ℂ) :
    slice k (T * (attach s).op i * X) =
      ∑ b, s.ket i b • cut b T k X := by
  change slice k (T * (∑ b, s.ket i b • basisInjection (attachTailEmbedding b)) * X) = _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    map_sum, map_smul]
  rfl

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets
