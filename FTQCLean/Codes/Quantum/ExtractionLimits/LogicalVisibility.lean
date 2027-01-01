/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Visibility
import FTQCLean.Codes.Quantum.ExtractionLimits.PairCount
import FTQCLean.Codes.Quantum.ExtractionLimits.SyndromeProjection
import FTQCLean.Quantum.Channel.Control.GroupTest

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

/-- Tests that depend just on the label are uniform across the subspace. -/
theorem sum_labels [Fintype ↥(ofSympSubmodule V)] [Fintype ↥V]
    (G : Symp δ F2 → ℝ) :
    Fintype.card V * (∑ P : ofSympSubmodule V, G P.val.toSymp) =
      Fintype.card (ofSympSubmodule V) * ∑ v : V, G v.val := by
  have h := (labels V).sum_pushforward (labels_surjective V) (fun v => G v.val)
  rw [Fintype.card_additive, ← Equiv.sum_comp (Additive.ofMul : ofSympSubmodule V ≃ _)] at h
  exact h

/-- If the transfer coefficients vanish outside `W`, only the fraction
`2^(dim W - dim V)` of a uniform test can contribute. -/
theorem sum_supported [Fintype ↥(ofSympSubmodule V)] (W : Submodule F2 (Symp δ F2))
    (F : ofSympSubmodule V → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ P, F P ≤ D) (hz : ∀ P : ofSympSubmodule V, P.val.toSymp ∉ W → F P = 0) :
    2 ^ finrank F2 V * (∑ P, F P) ≤
      Fintype.card (ofSympSubmodule V) * ((2 : ℝ) ^ finrank F2 W * D) := by
  classical
  let G := fun x => if x ∈ W then D else 0
  have hs : (∑ v : V, G v.val) ≤ Fintype.card W * D := by
    let S := (univ : Finset V).filter (fun v => v.val ∈ W)
    let f : S → W := fun v => ⟨v.val.val, (mem_filter.mp v.property).2⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext (congrArg
      (fun v : W => v.val) h))
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hc
    unfold G
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hd
  have h₀ (P : ofSympSubmodule V) : F P ≤ G P.val.toSymp := by
    unfold G
    split
    · exact hb P
    · exact (hz P (by assumption)).le
  have he := ((mul_le_mul_of_nonneg_left (sum_le_sum fun P _ => h₀ P)
    (Nat.cast_nonneg (Fintype.card V))).trans_eq (sum_labels V G)).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  simpa only [Module.card_eq_pow_finrank (K := F2) (V := V),
    Module.card_eq_pow_finrank (K := F2) (V := W), ZMod.card, Nat.cast_pow, Nat.cast_ofNat] using he

open scoped Classical in
/-- Mean visibility bound for an arbitrary subspace of tested labels. -/
theorem visibility [Fintype ↥(ofSympSubmodule V)]
    (L : Symp δ F2 →ₗ[F2] (A → F2)) (h : IsIsotropic (LinearMap.ker L))
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ P : ofSympSubmodule V, a ^ hammingNorm (L P.val.toSymp)) ≤
      Fintype.card (ofSympSubmodule V) * ((1 + a) / 2) ^ pairCount V := by
  let f := L.comp V.subtype
  have hb := f.sum_visibility (pairCount_le_rank V L h) ha ha'
  have he := sum_labels V (fun v => a ^ hammingNorm (L v))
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
