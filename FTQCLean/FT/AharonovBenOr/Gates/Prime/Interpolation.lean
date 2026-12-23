/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Borrow
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Classical

/-!
# Classical plane permutations from the gates of section 4.2

Iterating the multiplication identity gives every monomial. A
finite interpolation then gives independent row translations.
The resulting permutation acts as identity on the borrowed qudit.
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

variable {H : Subgroup (Perm ((ZMod p × ZMod p) × ZMod p))}

theorem Arithmetic.successor (h : Arithmetic H) {f : F → F} (hf : slide f ∈ H) :
    slide (fun y => f y * y) ∈ H := by
  have he : extra f ∈ H := H.mul_mem (H.mul_mem h.spare hf) h.spare
  have hc := H.mul_mem h.toffoli he
  rw [next_power] at hc
  simpa only [mul_inv_cancel_right] using H.mul_mem hc (H.inv_mem (H.mul_mem he h.toffoli))

theorem Arithmetic.monomial (h : Arithmetic H) (c : F) (n : ℕ) :
    slide (fun y => c * y ^ n) ∈ H := by
  induction n with
  | zero => simpa using h.shifts c
  | succ n ih => simpa only [pow_succ, mul_assoc] using h.successor ih

theorem slide_add (f g : F → F) :
    slide (fun y => f y + g y) = slide g * slide f := by
  apply Equiv.ext
  rintro ⟨⟨x, y⟩, z⟩
  change ((x + (f y + g y), y), z) = ((x + f y + g y, y), z)
  rw [add_assoc]

theorem Arithmetic.polynomial (h : Arithmetic H) (P : Polynomial F) :
    slide (fun y => P.eval y) ∈ H := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add, slide_add]
    exact H.mul_mem hg hf
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact h.monomial a n

theorem Arithmetic.row (h : Arithmetic H) (f : F → F) : slide f ∈ H := by
  let P := Lagrange.interpolate univ id f
  have he : (fun y => P.eval y) = f :=
    funext fun y => Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (mem_univ y)
  exact he ▸ h.polynomial P

theorem Arithmetic.all (h : Arithmetic H) (hp : 3 < p) (e : Perm D) :
    extend e ∈ H := by
  have hl : Lines (H.comap extend) := ⟨h.row, h.swap⟩
  exact hl.all hp h.scale e

end

end FTQCLean.AharonovBenOr.PrimeGates
