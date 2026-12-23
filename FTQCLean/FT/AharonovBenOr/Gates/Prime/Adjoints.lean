/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Five

/-!
# A uniform three-tick implementation of adjoints

Conjugating the target of the Toffoli by multiplication by
minus one subtracts the product. The other six adjoints
are each single letters.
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

theorem shift_inverse (c : F) :
    (primitive (.shift c))⁻¹ = primitive (.shift (-c)) := by
  rw [primitive, primitive, ← permutation_inv]
  congr 1
  apply Equiv.ext
  rintro ⟨⟨x, y⟩, z⟩
  rfl

theorem scale_inverse (u : Fˣ) :
    (primitive (.scale u))⁻¹ = primitive (.scale u⁻¹) := by
  rw [primitive, primitive, ← permutation_inv]
  rfl

theorem pair_inverse :
    (primitive (.swapXY : Basic p))⁻¹ = primitive .swapXY := by
  rw [primitive, ← permutation_inv]
  rfl

theorem outside_inverse :
    (primitive (.swapXZ : Basic p))⁻¹ = primitive .swapXZ := by
  rw [primitive, ← permutation_inv]
  rfl

theorem toffoli_inverse :
    (primitive (.toffoli : Basic p))⁻¹ =
      primitive (.scale (-1)) * (primitive .toffoli * primitive (.scale (-1))) := by
  rw [primitive, primitive, ← permutation_inv, ← permutation_mul, ← permutation_mul]
  congr 1
  apply Equiv.ext
  rintro ⟨⟨x, y⟩, z⟩
  change ((x - y * z, y), z) =
    ((((-1 : Fˣ) : F) * (((-1 : Fˣ) : F) * x + y * z), y), z)
  simp [sub_eq_add_neg, add_comm]

end

end FTQCLean.AharonovBenOr.PrimeGates
