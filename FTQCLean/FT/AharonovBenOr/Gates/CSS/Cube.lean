/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Binary.Swap

/-!
# The Toffoli exchange connects the three-bit basis

In a subgroup containing a flip of the last bit and a wire
rotation, conjugating the Toffoli exchange suffices to reach every
basis vector from the all-ones vector.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

abbrev Pair := Bool × Bool
abbrev Cube := Pair × Bool

def top : Cube := ((true, true), true)
def below : Cube := ((true, true), false)
def origin : Cube := ((false, false), false)
def unit : Cube := ((false, false), true)

def flip : Equiv.Perm Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩
def last : Equiv.Perm Cube := Equiv.prodCongr (Equiv.refl Pair) flip

def cycle : Equiv.Perm Cube where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def toffoli : Equiv.Perm Cube := Equiv.swap top below

theorem toffoli_action (x y z : Bool) :
    toffoli ((x, y), z) = ((x, y), z ^^ (x && y)) := by
  cases x <;> cases y <;> cases z <;> decide

variable {K : Subgroup U₃}

attribute [local irreducible] permutation

theorem permutations (hc : permutation cycle ∈ K) (hx : permutation last ∈ K)
    (ht : permutation toffoli ∈ K) : AllPerm K := by
  have step {v : Cube} (h : PolynomialDensity.Connected K top v) :
      PolynomialDensity.Connected K top (cycle v) := h.move (e := cycle) hc
  have change (x y z : Bool) (h : PolynomialDensity.Connected K top ((x, y), true)) :
      PolynomialDensity.Connected K top ((x, y), z) := by
    cases z
    · exact (show PolynomialDensity.Connected K top below from ht).trans (h.move (e := last) hx)
    exact h
  apply PolynomialDensity.Connected.all top
  rintro ⟨⟨x, y⟩, z⟩
  have h₁ := step (change true true x (PolynomialDensity.Connected.refl K top))
  have h₂ := step (change true x y h₁)
  exact change x y z h₂

end

end FTQCLean.AharonovBenOr.CSSGates
