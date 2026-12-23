/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Dilation

/-!
# A borrowed third field register

Commuting the Toffoli operation with translation of a third
register multiplies the translation function by one coordinate.
The third register may be arbitrary and is restored exactly.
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

def extend : Perm D →* Perm T where
  toFun e := Equiv.prodCongr e (Equiv.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

def slide (f : F → F) : Perm T := extend (horizontal f)

def swapXZ (p : ℕ) : Perm ((ZMod p × ZMod p) × ZMod p) where
  toFun r := ((r.2, r.1.2), r.1.1)
  invFun r := ((r.2, r.1.2), r.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

def multiply (p : ℕ) : Perm ((ZMod p × ZMod p) × ZMod p) where
  toFun r := ((r.1.1 + r.1.2 * r.2, r.1.2), r.2)
  invFun r := ((r.1.1 - r.1.2 * r.2, r.1.2), r.2)
  left_inv _ := by simp
  right_inv _ := by simp

def extra (f : F → F) : Perm T := swapXZ p * slide f * swapXZ p

theorem extra_action (f : F → F) (x y z : F) :
    extra f ((x, y), z) = ((x, y), z + f y) := rfl

theorem next_power (f : F → F) :
    multiply p * extra f = slide (fun y => f y * y) * (extra f * multiply p) := by
  apply Equiv.ext
  rintro ⟨⟨x, y⟩, z⟩
  change ((x + y * (z + f y), y), z + f y) = ((x + y * z + f y * y, y), z + f y)
  rw [mul_add, mul_comm y (f y), add_assoc]

structure Arithmetic (H : Subgroup (Perm T)) : Prop where
  shifts : ∀ c : F, slide (fun _ => c) ∈ H
  scale : ∀ u : Fˣ, extend (scaleRow u) ∈ H
  swap : extend (exchange p) ∈ H
  spare : swapXZ p ∈ H
  toffoli : multiply p ∈ H

end

end FTQCLean.AharonovBenOr.PrimeGates
