/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.Basic
import QICLean.Channel.PartialTrace.PartialTrace

/-!
# Spectral bounds under reduction to a register

Upper and lower bounds relative to the maximally mixed state pass
unchanged to every marginal. The result holds for inhomogeneous sites.
-/

open Finset ConditionalMovement.QuantumSSA
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

/-- Operator bounds relative to identity divided by dimension. -/
def RelativeBounds {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ) (a b : ℝ) : Prop :=
  ρ ∈ Set.Icc ((a / Fintype.card α) • (1 : Matrix α α ℂ)) ((b / Fintype.card α) • 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] {ρ σ : Matrix (∀ i, X i) (∀ i, X i) ℂ}

theorem PosSemidef.reducedOn (h : ρ.PosSemidef) (A : Finset ι) :
    (Matrix.reducedOn A ρ).PosSemidef :=
  ptrR_posSemidef (h.submatrix (Register.cut X A).symm)

theorem reducedOn_mono (A : Finset ι) (h : ρ ≤ σ) :
    reducedOn A ρ ≤ reducedOn A σ := by
  have he : reducedOn A (σ - ρ) = reducedOn A σ - reducedOn A ρ := by
    ext
    simp [reducedOn_apply, sum_sub_distrib]
  exact Matrix.le_iff.mpr (he ▸ (Matrix.le_iff.mp h).reducedOn A)

variable [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]

theorem reducedOn_scaled_identity (A : Finset ι) (a : ℝ) :
    reducedOn (X := X) A ((a / Fintype.card (∀ i, X i)) • (1 : Matrix (∀ i, X i) _ ℂ)) =
      (a / Fintype.card (∀ i : {i // i ∈ A}, X i)) • 1 := by
  have hi : reducedOn (X := X) A (1 : Matrix (∀ i, X i) _ ℂ) =
      (Fintype.card (∀ i : {i // i ∉ A}, X i) : ℝ) • 1 := by
    ext x y
    simp [reducedOn_apply, Matrix.one_apply, Complex.real_smul]
  rw [← Complex.coe_smul, reducedOn_smul, Complex.coe_smul, hi, smul_smul,
    Fintype.card_congr (Register.cut X A), Fintype.card_prod, Nat.cast_mul]
  congr 1
  field_simp

/-- The same relative bounds hold simultaneously on every region. -/
theorem RelativeBounds.reducedOn {a b : ℝ} (h : RelativeBounds ρ a b) (A : Finset ι) :
    RelativeBounds (Matrix.reducedOn A ρ) a b := by
  have hl := reducedOn_mono A h.1
  have hu := reducedOn_mono A h.2
  rw [reducedOn_scaled_identity] at hl hu
  exact ⟨hl, hu⟩

end Matrix
