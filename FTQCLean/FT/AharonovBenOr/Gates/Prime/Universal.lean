/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Positive

/-!
# Aharonov and Ben-Or, Theorem 10

For each prime p above three, positive words over a finite
subfamily of the gates in section 4.2 generate the projective
unitary group densely on five p-state systems. The symmetric
presentation adds only inverses represented by those words.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

theorem plane_universal (hp : 3 < p) : Universal (plane p) := by
  refine ⟨plane_inverse, ?_⟩
  let K := Subgroup.closure (plane p ∪ ScalarSet D)
  have hg : AllPhases K := fun _ h => Subgroup.subset_closure (.inr h)
  have hP : AllPerm K := fun e => Subgroup.subset_closure (.inl (.inl (.inl ⟨e, rfl⟩)))
  have hd : phase (1 : F) ∈ K := Subgroup.subset_closure (.inl (.inl (.inr ⟨_, rfl⟩)))
  have hf : fourier (1 : Fˣ) ∈ K := Subgroup.subset_closure (.inl (.inr ⟨_, rfl⟩))
  let d := fun x : D => QuditPauli.phaseChar p (1 * x.2)
  have hr := relative_phases_of_nonreal (root_nonreal hp) hP hd (d := d) rfl
    (a := (0, 1)) (b := (0, 0)) (by simp) (by simp [d, root])
    (by simp [d, AddChar.map_zero_eq_one])
  exact hr.dense (plane_large hp) hP hg hf mixes (a := (0, 0)) (b := (1, 0))
    (by simp) fourier_trace (residue hp)

theorem theorem10 (hp : 3 < p) :
    (native p).Finite ∧ Dense (Submonoid.closure (native p ∪ ScalarSet W) : Set U₅) ∧
    (symmetric p).Finite ∧ Universal (symmetric p) ∧
    ∀ g ∈ native p, g⁻¹ ∈ Submonoid.closure (native p) :=
  ⟨native_finite, positive hp (plane_universal hp), symmetric_finite,
    universal_of_plane hp (plane_universal hp), fun _ => inverse_word⟩

end

end FTQCLean.AharonovBenOr.PrimeGates
