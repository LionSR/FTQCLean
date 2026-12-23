/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Trace
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Interpolation
import FTQCLean.FT.AharonovBenOr.Density.Universal.Relabel
import FTQCLean.FT.AharonovBenOr.Density.Binary.Swap

/-!
# The two-register intermediate gate set of section 6.3

The last coordinate admits a phase and a weighted Fourier gate.
All classical permutations will use a third register, returned
identically on every branch.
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

def plane (p : ℕ) [Fact p.Prime] :
    Set (Matrix.unitaryGroup (ZMod p × ZMod p) ℂ) :=
  Set.range permutation ∪ Set.range phase ∪ Set.range fourier

theorem plane_finite : (plane p).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

theorem plane_inverse : ∀ g ∈ plane p, g⁻¹ ∈ plane p := by
  rintro _ ((⟨e, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩)
  · exact .inl (.inl ⟨e⁻¹, permutation_inv e⟩)
  · exact .inl (.inr ⟨-c, (phase_inverse c).symm⟩)
  exact .inr ⟨-c, (fourier_inverse c).symm⟩

def packed : U₂ →* U₃ := located (Equiv.refl T)

def permHom (N : Type) [DecidableEq N] [Fintype N] :
    Perm N →* Matrix.unitaryGroup N ℂ where
  toFun := permutation
  map_one' := permutation_one
  map_mul' := permutation_mul

theorem packed_perm (e : Perm D) :
    packed (permutation e) = permutation (extend e) := by
  apply Subtype.ext
  ext ⟨x, a⟩ ⟨y, b⟩
  change factor (Equiv.refl T) (permutation e).val (x, a) (y, b) =
    ReversibleArithmetic.forwardMatrix (extend e) (x, a) (y, b)
  rw [factor_entry, forward_entry]
  change (if a = b then ReversibleArithmetic.forwardMatrix e x y else 0) =
    if (e.symm x, a) = (y, b) then 1 else 0
  rw [forward_entry]
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

end

end FTQCLean.AharonovBenOr.PrimeGates
