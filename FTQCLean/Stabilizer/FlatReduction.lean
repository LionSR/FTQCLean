/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.Stabilizer.Hilbert.CodeSpace
import FTQCLean.Stabilizer.ErasureRank
import FTQCLean.Quantum.Code.InfoTheoretic

/-!
# Flat marginals of a stabilizer projector

Trace out the complement of a region and lift the resulting operator back to the whole
register by tensoring with identity. For a stabilizer projector, the result is a scalar
multiple of the supercheck projector. Its scale depends only on the number of traced
qubits and the number of independent stabilizers lost.
-/

open Finset Matrix Pauli

namespace StabCode

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def liftReduction (A : Finset ι) :
    Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ where
  toFun X := placeOn (X := fun _ : ι => F2) A (reducedOn A X)
  map_add' X Y := by rw [reducedOn_add, placeOn_add]
  map_smul' c X := by rw [reducedOn_smul, placeOn_smul]; rfl

private theorem liftReduction_pauli (A : Finset ι) (P : Pauli ι) :
    liftReduction A (toMatrix P) =
      if P.support ⊆ A then (2 : ℂ) ^ Aᶜ.card • toMatrix P else 0 := by
  change placeOn (X := fun _ : ι => F2) A (reducedOn A (toMatrix P)) = _
  by_cases h : P.support ⊆ A
  · rw [ite_eq_left h]
    obtain ⟨X, he⟩ := isSupportedOn_iff_exists_placeOn.1 ((isSupportedOn_toMatrix P).mono h)
    have hc : Fintype.card ({i // i ∉ A} → F2) = 2 ^ Aᶜ.card := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe, card_compl]
    rw [he, reducedOn_placeOn, placeOn_smul, hc, Nat.cast_pow, Nat.cast_ofNat]
  rw [ite_eq_right h]
  have hz : reducedOn (X := fun _ : ι => F2) A (toMatrix P) = 0 := by
    rw [← zero_smul ℂ (1 : Matrix ({i // i ∈ A} → F2) ({i // i ∈ A} → F2) ℂ)]
    refine KrausFamily.eq_smul_one_of_forall_trace_mul _ _ fun ρ => ?_
    rw [trace_mul_comm, ← trace_placeOn_mul (X := fun _ : ι => F2) A ρ, trace_mul_comm,
      zero_mul]
    exact GenPauli.trace_toMatrix_mul_eq_zero_of_not_subset phaseChar
      isPrimitive_phaseChar_toPhase h (isSupportedOn_placeOn (X := fun _ : ι => F2) A ρ)
  rw [hz]
  ext x y
  simp [placeOn_apply]

variable (S : StabCode ι)

/-- The unique nonzero eigenvalue of the unnormalized marginal on `A`. -/
noncomputable def marginalScale (A : Finset ι) : ℝ :=
  2 ^ Aᶜ.card * 2 ^ S.stabilizerCount A / 2 ^ S.rank

theorem marginalScale_pos (A : Finset ι) : 0 < S.marginalScale A := by
  unfold marginalScale
  positivity

/-- **Exact marginal identity.** The lifted reduction is proportional to the projector
onto the common fixed space of all stabilizers supported entirely on the retained region. -/
theorem placeOn_reducedOn_projector (A : Finset ι) :
    placeOn (X := fun _ : ι => F2) A (reducedOn A S.projector) =
      (S.marginalScale A : ℂ) • (S.superchecks Aᶜ).projector := by
  classical
  change liftReduction A S.projector = _
  have hs : (S.superchecks Aᶜ).rank = S.stabilizerCount A := by
    rw [← stabilizerCount_compl, compl_compl]
  have he : ((univ.filter (· ∈ S)).filter fun P : Pauli ι => P.support ⊆ A) =
      univ.filter (· ∈ S.superchecks Aᶜ) := by
    ext P
    simp only [mem_filter, mem_univ, true_and, mem_superchecks,
      ← subset_compl_iff_disjoint_right, compl_compl]
  rw [projector, projector, map_smul, map_sum]
  simp only [liftReduction_pauli]
  rw [← sum_filter, he, ← Finset.smul_sum, smul_smul, smul_smul, card_eq, card_eq, hs]
  congr 1
  unfold marginalScale
  push_cast
  field_simp

/-- **Flat spectrum of every stabilizer marginal**, in polynomial form. -/
theorem reducedOn_projector_mul_self (A : Finset ι) :
    let X := reducedOn (X := fun _ : ι => F2) A S.projector
    X * X = (S.marginalScale A : ℂ) • X := by
  dsimp only
  apply placeOn_injective (X := fun _ : ι => F2) A
  rw [placeOn_mul (X := fun _ : ι => F2) A, placeOn_smul (X := fun _ : ι => F2) A,
    placeOn_reducedOn_projector,
    Matrix.smul_mul, Matrix.mul_smul, projector_eq_projMatrix, Submodule.projMatrix_mul_self]

end StabCode

namespace KrausFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The output of `traceOut E` and the reduction on `Eᶜ` differ only by the two
presentations of the complement in the register types. -/
theorem traceOut_reducedOn_compl (E : Finset ι) :
    ∃ e : (∀ i : {i // i ∉ E}, X i) ≃ (∀ i : {i // i ∈ Eᶜ}, X i),
      ∀ (M : Matrix (∀ i, X i) (∀ i, X i) ℂ) y z,
        (traceOut (X := X) E).map M y z = reducedOn (X := X) Eᶜ M (e y) (e z) := by
  let e : (∀ i : {i // i ∉ E}, X i) ≃ (∀ i : {i // i ∈ Eᶜ}, X i) :=
    ⟨fun y i => y ⟨i, mem_compl.1 i.property⟩, fun y i => y ⟨i, mem_compl.2 i.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let f : (∀ i : {i // i ∈ E}, X i) ≃ (∀ i : {i // i ∉ Eᶜ}, X i) :=
    ⟨fun a i => a ⟨i, by simpa using i.property⟩, fun a i => a ⟨i, by simp [i.property]⟩,
      fun _ => rfl, fun _ => rfl⟩
  have he (a : ∀ i : {i // i ∈ E}, X i) (y : ∀ i : {i // i ∉ E}, X i) :
      (Register.cut X E).symm (a, y) = (Register.cut X Eᶜ).symm (e y, f a) := by
    funext j
    by_cases h : j ∈ E
    · rw [Register.cut_symm_apply_of_mem a y h,
        Register.cut_symm_apply_of_notMem (e y) (f a) (show j ∉ Eᶜ by simp [h])]
      rfl
    · rw [Register.cut_symm_apply_of_notMem a y h,
        Register.cut_symm_apply_of_mem (e y) (f a) (mem_compl.2 h)]
      rfl
  refine ⟨e, fun M y z => ?_⟩
  rw [map_traceOut_apply, reducedOn_apply]
  exact Fintype.sum_equiv f _ _ fun a => by rw [he a y, he a z]

/-- Flatness transports across the two partial-trace conventions. -/
theorem traceOut_mul_self_of_reducedOn (E : Finset ι)
    (M : Matrix (∀ i, X i) (∀ i, X i) ℂ) {b : ℂ}
    (h : reducedOn Eᶜ M * reducedOn Eᶜ M = b • reducedOn Eᶜ M) :
    (traceOut (X := X) E).map M * (traceOut (X := X) E).map M =
      b • (traceOut (X := X) E).map M := by
  obtain ⟨e, he⟩ := traceOut_reducedOn_compl (X := X) E
  ext y z
  have hyz := congrArg (fun T => T (e y) (e z)) h
  simp only [Matrix.mul_apply, Matrix.smul_apply, he] at hyz ⊢
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans hyz

end KrausFamily
