/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Matrix
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Program

/-!
# Effective control of the phase in the special-unitary compiler
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k l : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

open BitTime Turing

def PolySet (S : Set Un) := ∀ U ∈ S, PolyEntries U.val

theorem AlgebraicSet.poly (h : AlgebraicSet S) : PolySet S :=
  fun U hu => (h U hu).polynomial

theorem poly_lift [Nonempty (Fin d)] {U : SU} {V : FMat} {z : ℂ}
    (h : U.val = z • V) (hv : PolyEntries V) : PolyEntries U.val := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  rw [h, Matrix.det_smul] at hd
  have he : z ^ Fintype.card (Fin d) = V.det⁻¹ := eq_inv_of_mul_eq_one_left hd
  rw [h]
  apply hv.scale
  apply PolyNumber.of_pow (Fintype.card_pos (α := Fin d))
  rw [he]
  exact hv.det.inv

theorem Addresses.poly [Nonempty E] (ha : Addresses S e g A on)
    (hs : PolySet S) : ∀ i, PolyEntries (g i).val := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  intro i
  obtain ⟨z, _, he⟩ := ha.letter i
  apply poly_lift he
  apply PolyEntries.reindex
  cases hi : on i with
  | false =>
    rw [ha.idle i hi]
    exact (Algebraic.one _).polynomial
  | true => exact hs _ (ha.active i hi)

theorem lift_poly [Nonempty E] (e : Fin d ≃ E) {V : Un} (h : PolyEntries V.val) :
    ∃ (U : SU) (μ : ℂ), ‖μ‖ = 1 ∧ μ • U.val = (relabel e V).val ∧ PolyEntries U.val := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  obtain ⟨μ, hμ, hV⟩ := exists_phase_mem_specialUnitaryGroup (relabel e V)
  let U : Matrix.specialUnitaryGroup (Fin d) ℂ := ⟨_, hV⟩
  have hm : μ ≠ 0 := fun h => by simp [h] at hμ
  exact ⟨U, μ, hμ, smul_inv_smul₀ hm _, poly_lift (z := μ⁻¹) rfl (h.reindex e)⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
