/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.CertDet

/-!
# Encoders of measured blocks of the Steane code

After a transversal measurement every qubit of the block has been measured; the output of the
measurement fragment is the block in `|0…0⟩` tensored with the eigenstate `ψ_m` of the measured
operator with the read logical outcome `m`: `|m⟩` for a measurement of `Z`, `|±⟩` for a
measurement of `X` (`Steane.measPsi`). The encoder of a measured block is `|0…0⟩⟨ψ_m|`, whose
square `|ψ_m⟩⟨ψ_m|` is the projection of the measurement (`Steane.locMat_meas`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1
(transversal measurements of the Steane code).

## Main definitions

* `FTQCLean.Tower.Steane.measEnc`: the encoder of a measured block.

## Main statements

* `FTQCLean.Tower.Steane.measEnc_proj`: the encoder of a measured block fixes the outcome.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.Steane

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-- The normalization `1 / √2`. -/
noncomputable def c2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem star_c2 : star c2 = c2 := by
  simp [c2, Complex.conj_ofReal]

theorem c2_mul_c2 : c2 * c2 = 1 / 2 := by
  have h : (0 : ℝ) ≤ 2 := by norm_num
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h
  simp only [c2]
  rw [← mul_inv, ← Complex.ofReal_mul, hs]
  norm_num

theorem star_sgnC (a : F2) : star (sgnC a) = sgnC a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

/-- The eigenstate of the measured operator with outcome `m`: `|m⟩` for a measurement of `Z`,
`(|0⟩ + (-1)^m |1⟩) / √2` for a measurement of `X`. -/
noncomputable def measPsi (k : Kind) (m w : F2) : ℂ :=
  match k with
  | .measX => c2 * sgnC (m * w)
  | _ => if w = m then 1 else 0

/-- **The encoder of a measured block**: `|0…0⟩⟨ψ_m|`. -/
noncomputable def measEnc (k : Kind) (m : F2) : Matrix (Fin 7 → F2) F2 ℂ :=
  fun z w => if z = 0 then star (measPsi k m w) else 0

/-- The projection `|ψ_m⟩⟨ψ_m|`. -/
noncomputable def measP (k : Kind) (m : F2) : Matrix F2 F2 ℂ :=
  fun a b => measPsi k m a * star (measPsi k m b)

theorem measEnc_ne_zero {k : Kind} {m : F2} {z : Fin 7 → F2} {w : F2} (h : measEnc k m z w ≠ 0) :
    z = 0 := by
  by_contra hz
  exact h (by simp [measEnc, hz])

theorem univ_F2 : (Finset.univ : Finset F2) = {0, 1} := by decide

theorem sum_F2 (f : F2 → ℂ) : ∑ a, f a = f 0 + f 1 := by
  rw [univ_F2, Finset.sum_pair (by decide)]

theorem norm_measPsi (k : Kind) (m : F2) : ∑ a, star (measPsi k m a) * measPsi k m a = 1 := by
  rw [sum_F2]
  have hX : star (c2 * sgnC (m * 0)) * (c2 * sgnC (m * 0)) +
      star (c2 * sgnC (m * 1)) * (c2 * sgnC (m * 1)) = 1 := by
    rw [star_mul', star_mul', star_c2, star_sgnC, star_sgnC]
    linear_combination (c2 * c2) * sgnC_mul_self (m * 0) + (c2 * c2) * sgnC_mul_self (m * 1) +
      2 * c2_mul_c2
  have hZ : star (if (0 : F2) = m then (1 : ℂ) else 0) * (if (0 : F2) = m then 1 else 0) +
      star (if (1 : F2) = m then (1 : ℂ) else 0) * (if (1 : F2) = m then 1 else 0) = 1 := by
    rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> norm_num
  cases k <;> first | exact hX | exact hZ

theorem conjTranspose_measEnc_mul (k : Kind) (m : F2) :
    (measEnc k m)ᴴ * measEnc k m = measP k m := by
  ext a b
  rw [mul_apply, Finset.sum_eq_single 0]
  · simp [measEnc, measP]
  · intro z _ hz
    simp [measEnc, hz]
  · simp

theorem measP_mul_self (k : Kind) (m : F2) : measP k m * measP k m = measP k m := by
  ext a b
  simp only [mul_apply, measP]
  have h := norm_measPsi k m
  calc ∑ c, measPsi k m a * star (measPsi k m c) * (measPsi k m c * star (measPsi k m b))
      = measPsi k m a * (∑ c, star (measPsi k m c) * measPsi k m c) * star (measPsi k m b) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by rw [h, mul_one]

theorem fin1_eq_iff (s t : Fin 1 → F2) : s = t ↔ s 0 = t 0 :=
  ⟨fun h => h ▸ rfl, fun h => funext fun i => Subsingleton.elim i 0 ▸ h⟩

theorem fin1_eq_add_iff (s t : Fin 1 → F2) : s = t + Pi.single 0 1 ↔ s 0 = t 0 + 1 := by
  rw [fin1_eq_iff]
  simp

theorem placeAt_fin1_apply (K : Matrix F2 F2 ℂ) (s t : Fin 1 → F2) :
    ManyBody.placeAt (X := fun _ : Fin 1 => F2) 0 K s t = K (s 0) (t 0) := by
  rw [ManyBody.placeAt_apply, ite_eq_left fun u hu => absurd (Subsingleton.elim u 0) hu]

theorem measProj_Z_fin1 (m : F2) :
    Pauli.measProj (Pauli.Z (0 : Fin 1)) m =
      ManyBody.placeAt (X := fun _ : Fin 1 => F2) 0 (measP .measZ m) := by
  have h2 : (2 : ZMod 4).val = 2 := rfl
  ext s t
  rw [placeAt_fin1_apply, Pauli.measProj, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Pauli.toMatrix_apply]
  simp only [Pauli.signed, GenPauli.Z, GenPauli.ofZ, add_zero, single_one_dotProduct,
    fin1_eq_iff, measP, measPsi]
  generalize s 0 = a
  generalize t 0 = b
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> norm_num [Tableau.F2.val_one', h2]

theorem measProj_X_fin1 (m : F2) :
    Pauli.measProj (Pauli.X (0 : Fin 1)) m =
      ManyBody.placeAt (X := fun _ : Fin 1 => F2) 0 (measP .measX m) := by
  have h2 : (2 : ZMod 4).val = 2 := rfl
  ext s t
  rw [placeAt_fin1_apply, Pauli.measProj, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Pauli.toMatrix_apply]
  simp only [Pauli.signed, GenPauli.X, GenPauli.ofX, zero_dotProduct, fin1_eq_iff,
    Pi.add_apply, Pi.single_eq_same, measP, measPsi, star_mul', star_c2, star_sgnC]
  generalize s 0 = a
  generalize t 0 = b
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    norm_num [Tableau.F2.val_one', h2, c2_mul_c2] <;> decide

/-- **The projection of a measurement** of one qubit is `|ψ_m⟩⟨ψ_m|`. -/
theorem locMat_meas (k : Kind) (hk : k.IsMeas) (m : F2) :
    (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat m =
      ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ (measP k m) := by
  cases k <;> try exact absurd hk id
  · exact measProj_Z_fin1 m
  · exact measProj_X_fin1 m

/-- **The encoder of a measured block fixes the outcome of the measurement.** -/
theorem measEnc_proj (k : Kind) (hk : k.IsMeas) (m : F2) (j : Fin k.arity) :
    ManyBody.placeAt (X := fun _ : Fin k.arity => F2) j ((measEnc k m)ᴴ * measEnc k m) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat m =
      (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat m := by
  have hj : j = ⟨0, k.arity_pos⟩ := by
    cases k <;> first | exact absurd hk id |
      exact Fin.ext (by have := j.isLt; change j.val < 1 at this; change j.val = 0; omega)
  subst hj
  rw [locMat_meas k hk, conjTranspose_measEnc_mul, Qubit.onSite_mul, measP_mul_self]

end FTQCLean.Tower.Steane
