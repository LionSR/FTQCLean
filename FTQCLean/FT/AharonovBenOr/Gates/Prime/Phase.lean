/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Plane
import FTQCLean.FT.AharonovBenOr.Density.Binary.Edges
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialGates

/-!
# A nonreal phase over every prime field of order above three

The same one-register gate is applied on every row. The inverse
uses the opposite coefficient from the list on page 1234.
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

open TwoBlockSumBoundary.PolynomialFrame

def phase (c : F) : U₂ :=
  ⟨diagonal (fun x : D => QuditPauli.phaseChar p (c * x.2)),
    Matrix.mem_unitaryGroup_iff'.mpr (phase_gram (fun _ => FieldGate.phase_norm _))⟩

theorem phase_inverse (c : F) : (phase c)⁻¹ = phase (-c) := by
  apply Subtype.ext
  rw [coe_inv']
  change (diagonal (fun x : D => QuditPauli.phaseChar p (c * x.2)))ᴴ = diagonal _
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  rw [Pi.star_apply, GenPauli.star_addChar, neg_mul]

def root (p : ℕ) [Fact p.Prime] := QuditPauli.phaseChar p 1

theorem root_nonreal (hp : 3 < p) : (root p).im ≠ 0 := by
  intro h
  have he : star (root p) = root p := by
    apply Complex.ext <;> simp [h]
  rw [root, GenPauli.star_addChar] at he
  have hu := QuditPauli.phaseChar_injective p he
  have ht : (↑(2 : ℕ) : F) = 0 := by
    rw [Nat.cast_ofNat, one_add_one_eq_two.symm, ← neg_eq_iff_add_eq_zero]
    exact hu
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))
    ((ZMod.natCast_eq_zero_iff _ _).mp ht)

end

end FTQCLean.AharonovBenOr.PrimeGates
