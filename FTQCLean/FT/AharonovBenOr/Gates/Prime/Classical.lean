/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Corner
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Dilation

/-!
# Every permutation of two prime-field registers

Once the alternating group is available, one odd dilation
covers its other coset.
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

theorem Lines.all {H : Subgroup (Perm D)} (h : Lines H) (hp : 3 < p)
    (hs : ∀ u : Fˣ, scaleRow u ∈ H) (e : Perm D) : e ∈ H := by
  rcases Int.units_eq_one_or (Perm.sign e) with he | he
  · exact h.alternating (Equiv.Perm.mem_alternatingGroup.mpr he)
  obtain ⟨u, hu⟩ := odd_scale hp
  have hm : scaleRow u * e ∈ H := by
    apply h.alternating
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, hu, he, neg_mul_neg, one_mul]
  simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem (hs u)) hm

end

end FTQCLean.AharonovBenOr.PrimeGates
