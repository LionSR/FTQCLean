/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Visibility
import FTQCLean.Clifford.LogicalEncoder
import FTQCLean.Codes.Quantum.SyndromeProjection
import FTQCLean.Quantum.Channel.GroupTest

/-!
# Logical visibility of a syndrome instrument

Every exact syndrome projector commutes with the normalizer. Tracking
this group through a Clifford suffix leaves at least `k` independent
X components at every cut. Its kernel is isotropic on the original
data, so even a large number of extra physical atoms cannot evade the
bound. An output frame depending on the measurement record can break
this argument.
-/

open Finset Pauli Module Matrix KrausFamily CliffordRelabel

variable {δ A B : Type} [Fintype δ] [Fintype A]

namespace StabCode

omit [Fintype A] in
/-- A subspace of `n + k` Pauli labels has at least `k` observable
directions whenever all invisible directions commute. -/
theorem visible_rank (C : StabCode δ) (L : Symp δ F2 →ₗ[F2] (A → F2))
    (h : Symp.IsIsotropic (LinearMap.ker L)) :
    C.numLogical ≤ finrank F2 (LinearMap.range (L.comp (Symp.dual C.hat).subtype)) := by
  let N := Symp.dual C.hat
  let f := L.comp N.subtype
  have hker : finrank F2 (LinearMap.ker f) ≤ Fintype.card δ := by
    rw [(Submodule.equivMapOfInjective N.subtype N.subtype_injective _).finrank_eq]
    have hs : (LinearMap.ker f).map N.subtype ≤ LinearMap.ker L := by
      rintro _ ⟨v, hv, rfl⟩
      exact hv
    exact (Submodule.finrank_mono hs).trans h.finrank_le
  have hd : finrank F2 N = Fintype.card δ + C.numLogical := C.finrank_dual_hat
  have hr := f.finrank_range_add_finrank_ker
  change C.numLogical ≤ finrank F2 (LinearMap.range f)
  omega

private def labels (C : StabCode δ) : Additive C.normalizer →+ (Symp.dual C.hat) where
  toFun P := ⟨P.toMul.val.toSymp, mem_normalizer_iff_toSymp.mp P.toMul.property⟩
  map_zero' := Subtype.ext GenPauli.toSymp_one
  map_add' P Q := Subtype.ext (GenPauli.toSymp_mul P.toMul.val Q.toMul.val)

private theorem labels_surjective (C : StabCode δ) : Function.Surjective C.labels := by
  intro v
  have hv : (ofSymp v.val : Pauli δ) ∈ C.normalizer :=
    mem_normalizer_iff_toSymp.mpr (by rw [GenPauli.toSymp_ofSymp]; exact v.property)
  exact ⟨Additive.ofMul ⟨_, hv⟩, Subtype.ext (GenPauli.toSymp_ofSymp _)⟩

open scoped Classical in
theorem normalizer_visibility (C : StabCode δ) (L : Symp δ F2 →ₗ[F2] (A → F2))
    (h : Symp.IsIsotropic (LinearMap.ker L)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ P : C.normalizer, a ^ hammingNorm (L P.val.toSymp)) ≤
      Fintype.card C.normalizer * ((1 + a) / 2) ^ C.numLogical := by
  let N := Symp.dual C.hat
  let f := L.comp N.subtype
  have hb := f.sum_visibility (C.visible_rank L h) ha ha'
  have he := C.labels.sum_pushforward C.labels_surjective (fun v => a ^ hammingNorm (f v))
  rw [Fintype.card_additive, ← Equiv.sum_comp (Additive.ofMul : C.normalizer ≃ _)] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Fintype.card N)
  refine he.le.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  exact mul_left_comm _ _ _

private noncomputable def extendSymp (j : δ ↪ A) : Symp δ F2 →ₗ[F2] Symp A F2 :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun v => Symp.mk (Function.extend j (Symp.x v) 0) (Function.extend j (Symp.z v) 0)
      map_zero' := by
        change (CliffordRelabel.extP j (1 : Pauli δ)).toSymp = 0
        rw [extP_one, GenPauli.toSymp_one]
      map_add' := fun u v => by simp only [map_add, extend_add, Symp.mk_add] }

open scoped Classical in
/-- The mean visibility bound after any Clifford change of basis, including
an arbitrary embedding of the data into a larger register. -/
theorem clifford_visibility (C : StabCode δ) (j : δ ↪ A) (φ : PauliAut A)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ P : C.normalizer, a ^ hammingNorm (φ (extP j P.val)).x) ≤
      Fintype.card C.normalizer * ((1 + a) / 2) ^ C.numLogical := by
  let L := (AddMonoidHom.toZModLinearMap 2 φ.sympImage).comp (extendSymp j)
  have he (P : Pauli δ) : L P.toSymp = (φ (extP j P)).toSymp :=
    φ.toSymp_apply_congr (GenPauli.toSymp_ofSymp (extP j P).toSymp)
  have hf (u v : Symp δ F2) : Symp.form (L u) (L v) = Symp.form u v := by
    change Symp.form (φ (ofSymp (extendSymp j u))).toSymp
      (φ (ofSymp (extendSymp j v))).toSymp = _
    rw [PauliAut.form_toSymp_apply, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp]
    exact congrArg₂ (· - ·) (dotProduct_extend j (Symp.z u) (Symp.x v))
      (dotProduct_extend j (Symp.x u) (Symp.z v))
  have hi : Symp.IsIsotropic (LinearMap.ker (Symp.x.comp L)) := by
    refine Symp.isIsotropic_iff.mpr fun u hu v hv => ?_
    change Symp.x (L u) = 0 at hu
    change Symp.x (L v) = 0 at hv
    rw [← hf, Symp.form_apply, hu, hv, dotProduct_zero, zero_dotProduct, sub_zero]
  simpa only [LinearMap.comp_apply, he, GenPauli.x_toSymp] using
    C.normalizer_visibility (Symp.x.comp L) hi ha ha'

open scoped Classical in
/-- The measured bits can change the report but not the normalizer
observables that an unframed target must preserve. -/
theorem IsGeneratedBy.normalizer_test [DecidableEq δ] {C : StabCode δ} {M : B → Pauli δ}
    (hM : C.IsGeneratedBy M) (K : KrausFamily (δ → F2) (δ → F2)) (s : K.Index → B → F2) :
    Fintype.card C.normalizer *
      (K.instrumentScore (fun i => (syndromeSpace M (s i)).projMatrix) * Fintype.card (δ → F2)) ≤
      ∑ P : C.normalizer, (K.transfer (toMatrix P.val) (toMatrix P.val)).re := by
  refine instrumentScore_group K _ (toMatrix.comp C.normalizer.subtype)
    (fun P => toMatrix_mem_unitaryGroup P.val) ?_
  exact fun P => (TransferTest.syndrome_targets hM le_rfl ∅ s).fixed P.val
    (mem_normalizer_iff_toSymp.mp P.property)

end StabCode
