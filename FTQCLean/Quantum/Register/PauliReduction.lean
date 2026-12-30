/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.Quantum.Code.InfoTheoretic

/-!
# Action of a lifted partial trace in the Pauli basis

After tracing out the complement of a region and tensoring back with
identity, precisely the Pauli terms supported in the region remain.
-/

open Finset Pauli

namespace Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Reduce to A and tensor the result with identity on the complement. -/
noncomputable def liftReduction (A : Finset ι) :
    Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ where
  toFun X := placeOn (X := fun _ : ι => F2) A (reducedOn A X)
  map_add' X Y := by rw [reducedOn_add, placeOn_add]
  map_smul' c X := by rw [reducedOn_smul, placeOn_smul]; rfl

/-- The unnormalized lifted reduction is diagonal in the Pauli basis. -/
theorem liftReduction_pauli (A : Finset ι) (P : Pauli ι) :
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

end Matrix
