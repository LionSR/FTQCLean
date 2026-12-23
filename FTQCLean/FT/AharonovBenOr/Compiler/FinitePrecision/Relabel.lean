/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Addresses

/-!
# Interpretation of the emitted gate addresses
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

theorem Addresses.mem (ha : Addresses S e g A on) (w : Word (Fin m)) :
    ∀ u ∈ (clean on w).map A, u ∈ S := by
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
  obtain ⟨j, _, hij⟩ := List.mem_flatMap.mp hi
  split at hij
  next h =>
    obtain rfl := List.mem_singleton.mp hij
    exact ha.active _ h
  · exact False.elim (List.not_mem_nil hij)

theorem Addresses.identity_product (ha : Addresses S e g A on) (w : Word (Fin m)) :
    ((clean on w).map A).prod = (w.map A).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    unfold clean at *
    cases h : on i with
    | false => simp [h, ha.idle i h, ih]
    | true => simp [h, ih]

theorem Addresses.phase (ha : Addresses S e g A on) (w : Word (Fin m)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      (run g w).val = z • (relabel e ((clean on w).map A).prod).val := by
  rw [ha.identity_product]
  induction w with
  | nil => exact ⟨1, norm_one, by simp [run]⟩
  | cons i w ih =>
    obtain ⟨z, hz, he⟩ := ih
    obtain ⟨v, hv, hf⟩ := ha.letter i
    refine ⟨v * z, by rw [norm_mul, hv, hz, one_mul], ?_⟩
    change (g i).val * (run g w).val = _
    rw [List.map_cons, List.prod_cons, map_mul, Submonoid.coe_mul, hf, he,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem relabel_norm (e : Fin d ≃ E) (U V : Un) (z : ℂ) :
    ‖z • (relabel e U).val - (relabel e V).val‖ = ‖z • U.val - V.val‖ := by
  rw [relabel_apply, relabel_apply]
  exact StarAlgEquiv.norm_map (Matrix.reindexStarAlgEquiv ℂ ℂ e.symm) (z • U.val - V.val)

end

end FTQCLean.AharonovBenOr.FinitePrecision
