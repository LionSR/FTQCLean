/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Visibility
import FTQCLean.Codes.Quantum.PairCount
import FTQCLean.Codes.Quantum.SyndromeProjection
import FTQCLean.Quantum.Channel.GroupTest

/-!
# Logical visibility of a syndrome instrument

Every syndrome projector commutes with the normalizer. Any subspace
of the normalizer labels gives a test. A binary map with commuting
kernel exposes at least one independent coordinate per noncommuting
pair in that subspace. This also applies to the observables commuting
with any nonlinear part of a reported Pauli frame.
-/

open Finset Pauli Module Matrix KrausFamily

variable {δ A B : Type} [Fintype δ] [Fintype A]

namespace Symp

variable (V : Submodule F2 (Symp δ F2))

private def labels : Additive (ofSympSubmodule V) →+ V where
  toFun P := ⟨P.toMul.val.toSymp, mem_ofSympSubmodule.mp P.toMul.property⟩
  map_zero' := Subtype.ext GenPauli.toSymp_one
  map_add' P Q := Subtype.ext (GenPauli.toSymp_mul P.toMul.val Q.toMul.val)

private theorem labels_surjective : Function.Surjective (labels V) := by
  intro v
  have hv : (ofSymp v.val : Pauli δ) ∈ ofSympSubmodule V :=
    mem_ofSympSubmodule.mpr (by rw [GenPauli.toSymp_ofSymp]; exact v.property)
  exact ⟨Additive.ofMul ⟨_, hv⟩, Subtype.ext (GenPauli.toSymp_ofSymp _)⟩

open scoped Classical in
/-- Mean visibility bound for an arbitrary subspace of tested labels. -/
theorem visibility [Fintype ↥(ofSympSubmodule V)]
    (L : Symp δ F2 →ₗ[F2] (A → F2)) (h : IsIsotropic (LinearMap.ker L))
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ P : ofSympSubmodule V, a ^ hammingNorm (L P.val.toSymp)) ≤
      Fintype.card (ofSympSubmodule V) * ((1 + a) / 2) ^ pairCount V := by
  let f := L.comp V.subtype
  have hb := f.sum_visibility (pairCount_le_rank V L h) ha ha'
  have he := (labels V).sum_pushforward (labels_surjective V) (fun v => a ^ hammingNorm (f v))
  rw [Fintype.card_additive, ← Equiv.sum_comp (Additive.ofMul : ofSympSubmodule V ≃ _)] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Fintype.card V)
  refine he.le.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  exact mul_left_comm _ _ _

end Symp

/-- Syndrome targets commute with every Pauli in any tested subspace
of the normalizer, independently of the classical reporting algorithm. -/
theorem StabCode.IsGeneratedBy.subspace_test [DecidableEq δ] {C : StabCode δ} {M : B → Pauli δ}
    {V : Submodule F2 (Symp δ F2)} [Fintype ↥(ofSympSubmodule V)] (hM : C.IsGeneratedBy M)
    (hv : V ≤ Symp.dual C.hat) (K : KrausFamily (δ → F2) (δ → F2)) (s : K.Index → B → F2) :
    Fintype.card (ofSympSubmodule V) *
      (K.instrumentScore (fun i => (syndromeSpace M (s i)).projMatrix) * Fintype.card (δ → F2)) ≤
      ∑ P : ofSympSubmodule V, (K.transfer (toMatrix P.val) (toMatrix P.val)).re := by
  refine instrumentScore_group K _ (toMatrix.comp (ofSympSubmodule V).subtype)
    (fun P => toMatrix_mem_unitaryGroup P.val) ?_
  exact fun P => (TransferTest.syndrome_targets hM le_rfl ∅ s).fixed P.val
    (hv (mem_ofSympSubmodule.mp P.property))
