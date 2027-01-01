/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Terminal

/-!
# Normalizing the fresh qubits in a growth step

The existing preparation uses an unnormalized uniform sum for fresh
pluses. Every computational column has the same nonzero squared norm
and distinct columns have disjoint supports. Scale all columns by one
constant to get an isometry, also on inputs outside the code.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Expansion

variable {P Q : Type} [Fintype Q] [Fintype P] [DecidableEq P]
  (e : Q ↪ P) (plus : Bool)

omit [Fintype Q] [Fintype P] [DecidableEq P] in
private theorem extension (y : Q → F2) :
    ∃ v : P → F2, v ∘ e = y ∧ CodeGrowth.PrepOK e plus v := by
  classical
  let v : P → F2 := fun p => if hp : ∃ q, e q = p then y hp.choose else 0
  refine ⟨v, ?_, Or.inr ?_⟩
  · funext q
    have h : ∃ q', e q' = e q := ⟨q, rfl⟩
    simp only [Function.comp_apply, v, dite_eq_left h]
    rw [e.injective h.choose_spec]
  · intro p hp
    exact dite_eq_right (fun h => hp h.choose h.choose_spec)

noncomputable def size : ℝ := mass (fun x => CodeGrowth.prep e plus x 0)

theorem size_pos : 0 < size e plus := by
  apply lt_of_le_of_ne (mass_nonneg _)
  intro h
  have hz := (mass_eq_zero_iff _).mp h.symm
  have he := congrFun hz 0
  have h0 : CodeGrowth.PrepOK e plus 0 := Or.inr fun _ _ => rfl
  simp [CodeGrowth.prep, h0] at he

theorem gram : (CodeGrowth.prep e plus)ᴴ * CodeGrowth.prep e plus =
    (size e plus : ℂ) • (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
  ext y z
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : y = z
  · subst z
    rw [ite_eq_left rfl, mul_one, size, mass_complex, dotProduct]
    obtain ⟨v, hv, hok⟩ := extension e plus y
    rw [← Equiv.sum_comp (Equiv.addRight v)]
    refine sum_congr rfl fun x _ => ?_
    have he : CodeGrowth.prep e plus (x + v) y = CodeGrowth.prep e plus x 0 := by
      have hxy : (x + v) ∘ e = y ↔ x ∘ e = 0 := by
        change x ∘ e + v ∘ e = y ↔ _
        rw [hv, add_eq_right]
      simp only [CodeGrowth.prep, hxy, CodeGrowth.prepOK_add e plus v x hok]
    rw [Matrix.conjTranspose_apply, show (Equiv.addRight v) x = x + v from rfl, he]
    rfl
  · rw [ite_eq_right h, mul_zero]
    apply sum_eq_zero
    intro x _
    rw [Matrix.conjTranspose_apply]
    by_cases he : x ∘ e = y
    · simp [CodeGrowth.prep, he, h]
    · simp [CodeGrowth.prep, he]

noncomputable def scale : ℂ := (Real.sqrt (size e plus) : ℂ)⁻¹

noncomputable def fresh := scale e plus • CodeGrowth.prep e plus

theorem fresh_iso : (fresh e plus)ᴴ * fresh e plus = 1 := by
  rw [fresh, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, gram, smul_smul,
    smul_smul]
  have h : star (scale e plus) * scale e plus * (size e plus : ℂ) = 1 := by
    have hp := size_pos e plus
    rw [mul_comm (star _), Complex.star_def, Complex.mul_conj, scale, map_inv₀,
      Complex.normSq_ofReal, Real.mul_self_sqrt hp.le, Complex.ofReal_inv,
      inv_mul_cancel₀ (by exact_mod_cast hp.ne')]
  rw [h, one_smul]

end Expansion

end LatticeSurgery.Seam.Parallel.Register.Factory
