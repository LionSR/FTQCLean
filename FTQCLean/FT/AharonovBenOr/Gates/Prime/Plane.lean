/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Independent translations of rows and columns

Moving two distinct points to the same canonical ordered pair
proves double transitivity without a classification of finite
permutation groups.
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

def horizontal (f : F → F) : Perm D :=
  Equiv.prodCongrLeft fun y => Equiv.addRight (f y)

def vertical (f : F → F) : Perm D :=
  Equiv.prodCongrRight fun x => Equiv.addRight (f x)

def exchange (p : ℕ) : Perm (ZMod p × ZMod p) := Equiv.prodComm _ _

structure Lines (H : Subgroup (Perm D)) : Prop where
  rows : ∀ f, horizontal f ∈ H
  swap : exchange p ∈ H

variable {H : Subgroup (Perm (ZMod p × ZMod p))}

theorem Lines.columns (h : Lines H) (f : F → F) : vertical f ∈ H :=
  H.mul_mem (H.mul_mem h.swap (h.rows f)) h.swap

theorem Lines.normalize_y (h : Lines H) (a b : D) (hab : a.2 ≠ b.2) :
    ∃ e ∈ H, e a = (0, 0) ∧ e b = (1, 1) := by
  let r : F → F := fun y => if y = a.2 then -a.1 else 1 - b.1
  let c : F → F := fun x => if x = 0 then -a.2 else 1 - b.2
  refine ⟨vertical c * horizontal r, H.mul_mem (h.columns c) (h.rows r), ?_, ?_⟩
  · change (a.1 + r a.2, a.2 + c (a.1 + r a.2)) = _
    simp [c, r]
  change (b.1 + r b.2, b.2 + c (b.1 + r b.2)) = _
  simp [c, r, hab.symm, add_sub_cancel]

theorem Lines.normalize (h : Lines H) {a b : D} (hab : a ≠ b) :
    ∃ e ∈ H, e a = (0, 0) ∧ e b = (1, 1) := by
  by_cases hy : a.2 ≠ b.2
  · exact h.normalize_y a b hy
  have hx : a.1 ≠ b.1 := fun e => hab (Prod.ext e (not_not.mp hy))
  obtain ⟨e, he, ea, eb⟩ := h.normalize_y (exchange p a) (exchange p b) hx
  exact ⟨e * exchange p, H.mul_mem he h.swap, ea, eb⟩

theorem Lines.primitive (h : Lines H) : MulAction.IsPreprimitive H D := by
  apply MulAction.isPreprimitive_of_is_two_pretransitive
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨e, he, ea, eb⟩ := h.normalize hab
  obtain ⟨f, hf, fc, fd⟩ := h.normalize hcd
  refine ⟨⟨f⁻¹ * e, H.mul_mem (H.inv_mem hf) he⟩, ?_, ?_⟩
  · exact f.symm_apply_eq.mpr (ea.trans fc.symm)
  exact f.symm_apply_eq.mpr (eb.trans fd.symm)

end

end FTQCLean.AharonovBenOr.PrimeGates
