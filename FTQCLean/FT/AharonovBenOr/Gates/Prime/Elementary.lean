/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Set
import Mathlib.Tactic.DeriveFintype

/-!
# An elementary subfamily of the polynomial gates

The first five constructors are classical on the three ordered
registers. Each of the other two acts on just the second coordinate.
The first and third qudits remain spectators for these two gates.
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

inductive Basic (p : ℕ) [Fact p.Prime]
  | shift (c : ZMod p)
  | scale (u : (ZMod p)ˣ)
  | swapXY
  | swapXZ
  | toffoli
  | phase (c : ZMod p)
  | fourier (c : (ZMod p)ˣ)
  deriving Fintype

def primitive : Basic p → U₃
  | .shift c => permutation (slide (fun _ => c))
  | .scale u => permutation (extend (scaleRow u))
  | .swapXY => permutation (extend (exchange p))
  | .swapXZ => permutation (swapXZ p)
  | .toffoli => permutation (multiply p)
  | .phase c => packed (phase c)
  | .fourier c => packed (fourier c)

variable {K : Subgroup (Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ)}

theorem elementary (h : ∀ g : Basic p, primitive g ∈ K) : Arithmetic (K.comap (permHom T)) :=
  ⟨fun c => h (.shift c), fun u => h (.scale u), h .swapXY, h .swapXZ, h .toffoli⟩

theorem borrow (hp : 3 < p) (h : ∀ g : Basic p, primitive g ∈ K)
    {u : U₂} (hu : u ∈ plane p) : packed u ∈ K := by
  rcases hu with (⟨e, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩
  · rw [packed_perm]
    exact (elementary h).all hp e
  · exact h (.phase c)
  exact h (.fourier c)

end

end FTQCLean.AharonovBenOr.PrimeGates
