/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.Input
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.LogicalMap

/-!
# Encoders of two logical qubits, and the ideal output

An encoder `V` maps two qubits to the two patches. The ideal output of merge and split
(`idealOutput`), which is defined by physical operators, is on encoded states the ideal measurement
of `Z₁ Z₂` on the two qubits (`idealOutput_encoded`).
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise
open scoped ComplexOrder

namespace LogicalQubits

/-- **An encoder of two qubits** for the operators `A₁`, `A₂` and `B`: an isometry through which
they act as `Z₁`, `Z₂` and `X₁ X₂`. -/
structure IsLogicalBasis {n : Type} [Fintype n] (A₁ A₂ B : Matrix n n ℂ)
    (V : Matrix n (F2 × F2) ℂ) : Prop where
  /-- It is an isometry. -/
  isometry : Vᴴ * V = 1
  /-- `A₁` acts as `Z₁`. -/
  z₁ : ∀ φ : F2 × F2 → ℂ, A₁ *ᵥ (V *ᵥ φ) = V *ᵥ fun x => F2.sign ℂ x.1 * φ x
  /-- `A₂` acts as `Z₂`. -/
  z₂ : ∀ φ : F2 × F2 → ℂ, A₂ *ᵥ (V *ᵥ φ) = V *ᵥ fun x => F2.sign ℂ x.2 * φ x
  /-- `B` acts as `X₁ X₂`. -/
  xx : ∀ φ : F2 × F2 → ℂ, B *ᵥ (V *ᵥ φ) = V *ᵥ fun x => φ (x + (1, 1))

section Basis

variable {n : Type} [Fintype n] [DecidableEq n] {A₁ A₂ B : Matrix n n ℂ} {V : Matrix n (F2 × F2) ℂ}

omit [DecidableEq n] in
/-- An encoder preserves inner products. -/
theorem IsLogicalBasis.inner (h : IsLogicalBasis A₁ A₂ B V) (u v : F2 × F2 → ℂ) :
    star (V *ᵥ u) ⬝ᵥ (V *ᵥ v) = star u ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h.isometry, one_mulVec]

/-- The projector on a value of an operator that acts as a diagonal operator. -/
theorem proj_mulVec_encoded {A : Matrix n n ℂ} {f : F2 × F2 → F2}
    (h : ∀ φ : F2 × F2 → ℂ, A *ᵥ (V *ᵥ φ) = V *ᵥ fun x => F2.sign ℂ (f x) * φ x) (z : F2)
    (φ : F2 × F2 → ℂ) : proj A z *ᵥ (V *ᵥ φ) = V *ᵥ fun x => if f x = z then φ x else 0 := by
  rw [proj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, h, ← mulVec_smul, ← mulVec_add,
    ← mulVec_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h1 : ∀ a z : F2, ¬ a = z → z + a = 1 := by decide
  rw [← mul_assoc, ← F2.sign_add]
  split_ifs with hx
  · rw [hx, CharTwo.add_self_eq_zero, F2.sign_zero]
    ring
  · rw [h1 _ _ hx, F2.sign_one]
    ring

/-- **On encoded states the ideal output is the ideal measurement of `Z₁ Z₂`.** -/
theorem registerState_idealState_encoded (h : IsLogicalBasis A₁ A₂ B V) {S : Matrix n n ℂ}
    (hS : ∀ φ : F2 × F2 → ℂ, S *ᵥ (V *ᵥ φ) = V *ᵥ fun x => F2.sign ℂ (x.1 + x.2) * φ x)
    (φ : F2 × F2 → ℂ) : registerState (idealState A₁ A₂ B S (V *ᵥ φ)) =
      measureZZ (vecMulVec φ (star φ)) := by
  -- the components of the state after the measurement
  have hvec : ∀ o x, logicalVec A₁ A₂ B (proj S o *ᵥ (V *ᵥ φ)) x =
      V *ᵥ ((if x.1 + x.2 = o then φ x else 0) • Pi.single (0, x.1 + x.2) 1) := by
    intro o x
    rw [logicalVec, proj_mulVec_encoded hS, proj_mulVec_encoded h.z₂, proj_mulVec_encoded h.z₁]
    have hB : ∀ (z : F2) (u : F2 × F2 → ℂ),
        bpow B z *ᵥ (V *ᵥ u) = V *ᵥ fun w => u (w + (z, z)) := by
      intro z u
      rcases F2.eq_zero_or_eq_one z with rfl | rfl
      · rw [bpow, ite_eq_right (by decide), one_mulVec, show ((0 : F2), (0 : F2)) = 0 from rfl]
        simp only [add_zero]
      · rw [bpow, ite_eq_left rfl, h.xx]
    rw [hB]
    congr 1
    funext w
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    have h1 : ∀ w x : F2 × F2, (w = (0, x.1 + x.2)) = (w + (x.1, x.1) = x) := by decide
    simp only [h1]
    by_cases hw : w + (x.1, x.1) = x
    · rw [hw]
      simp
    · rw [ite_eq_right hw, mul_zero]
      split_ifs with h2 h3
      · exact absurd (Prod.ext h2 h3) hw
      · rfl
      · rfl
      · rfl
  ext i j
  rw [measureZZ_apply]
  simp only [registerState, idealState, logicalState, of_apply]
  by_cases h1 : i.1 = j.1
  swap
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 h2.1]
  rw [ite_eq_left h1, hvec, hvec, h.inner, star_smul, smul_dotProduct, dotProduct_smul]
  by_cases h2 : i.2.1 + i.2.2 = i.1
  swap
  · rw [ite_eq_right h2, zero_smul, smul_zero, ite_self, ite_eq_right fun h3 => h2 h3.2.1]
  by_cases h3 : j.2.1 + j.2.2 = j.1
  swap
  · rw [ite_eq_right (fun h4 => h3 (h4.symm.trans (h2.trans h1))),
      ite_eq_right fun h4 => h3 h4.2.2]
  rw [ite_eq_left (h2.trans (h1.trans h3.symm)), ite_eq_left h2, ite_eq_left (h3.trans h1.symm),
    ite_eq_left ⟨h1, h2, h3⟩, h2, h3, h1, vecMulVec_apply, Pi.star_apply]
  simp [mul_comm]

end Basis

end LogicalQubits
