/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Plane

/-!
# An odd field permutation with no extra register

Multiplying by a generator cycles all nonzero elements and fixes
zero. Its sign remains negative when the other free coordinate
ranges over a field of odd cardinality.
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

def dilate : Fˣ →* Perm F where
  toFun u := u.mulLeft
  map_one' := by
    apply Equiv.ext
    intro x
    exact one_mul x
  map_mul' u v := by
    apply Equiv.ext
    intro x
    exact mul_assoc (u : F) (v : F) x

theorem moved {u : Fˣ} (hu : u ≠ 1) (x : F) : dilate u x ≠ x ↔ x ≠ 0 := by
  change u.val * x ≠ x ↔ _
  constructor
  · intro he hc
    exact he (by rw [hc, mul_zero])
  intro hx he
  exact hu (Units.ext (mul_right_cancel₀ hx (he.trans (one_mul x).symm)))

theorem dilate_cycle {u : Fˣ} (hu : u ≠ 1)
    (hg : Function.Surjective (u ^ · : ℤ → Fˣ)) : (dilate u).IsCycle := by
  refine ⟨1, (moved hu 1).mpr one_ne_zero, ?_⟩
  intro y hy
  obtain ⟨n, hn⟩ := hg (Units.mk0 y ((moved hu y).mp hy))
  refine ⟨n, ?_⟩
  dsimp only at hn
  rw [← map_zpow, hn]
  exact mul_one y

theorem generator (hp : 3 < p) :
    ∃ u : Fˣ, u ≠ 1 ∧ Function.Surjective (u ^ · : ℤ → Fˣ) := by
  obtain ⟨u, hg⟩ : ∃ u : Fˣ, Function.Surjective (u ^ · : ℤ → Fˣ) :=
    IsCyclic.exists_zpow_surjective
  refine ⟨u, ?_, hg⟩
  intro he
  have hc : 1 < Fintype.card Fˣ := by rw [ZMod.card_units]; omega
  let := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨x, hx⟩ := exists_ne (1 : Fˣ)
  obtain ⟨n, hn⟩ := hg x
  dsimp only at hn
  exact hx (hn.symm.trans (by rw [he, one_zpow]))

def scaleRow (u : Fˣ) : Perm D := Equiv.prodCongrLeft fun _ => dilate u

theorem odd_scale (hp : 3 < p) : ∃ u : Fˣ, Perm.sign (scaleRow u) = -1 := by
  obtain ⟨u, hu, hg⟩ := generator hp
  have he : (dilate u).support = univ.erase 0 := by
    ext x
    simp [moved hu]
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ho' : Even (p - 1) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
  have hs := (dilate_cycle hu hg).sign
  rw [he, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, ho'.neg_one_pow] at hs
  refine ⟨u, ?_⟩
  rw [scaleRow, Perm.sign_prodCongrLeft]
  simp only [hs, prod_const, card_univ, ZMod.card, ho.neg_one_pow]

end

end FTQCLean.AharonovBenOr.PrimeGates
