/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Elementary

/-!
# Inverse words using the actual elementary letters

Classical permutations have finite order, and both quantum
families have their inverse in the listed parameter range. The
printed third operation is not needed as an inverse of SUM.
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

theorem finite_inverse {A B : Type} [Group A] [Finite A] [Group B]
    (f : A →* B) (M : Submonoid B) (g : A) (hg : f g ∈ M) : (f g)⁻¹ ∈ M := by
  have h : f g ^ (orderOf g - 1) = (f g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), ← map_pow, pow_orderOf_eq_one, map_one]
  rw [← h]
  exact M.pow_mem hg _

theorem primitive_inverse (M : Submonoid U₃) (h : ∀ g : Basic p, primitive g ∈ M) :
    ∀ g : Basic p, (primitive g)⁻¹ ∈ M
  | .shift c => finite_inverse (permHom T) M (slide (fun _ => c)) (h (.shift c))
  | .scale u => finite_inverse (permHom T) M (extend (scaleRow u)) (h (.scale u))
  | .swapXY => finite_inverse (permHom T) M (extend (exchange p)) (h .swapXY)
  | .swapXZ => finite_inverse (permHom T) M (swapXZ p) (h .swapXZ)
  | .toffoli => finite_inverse (permHom T) M (multiply p) (h .toffoli)
  | .phase c => by
    rw [primitive, ← map_inv, phase_inverse]
    exact h (.phase (-c))
  | .fourier c => by
    rw [primitive, ← map_inv, fourier_inverse]
    exact h (.fourier (-c))

theorem positive_words {G : Type} [Group G] {S : Set G} (M : Submonoid G)
    (h : ∀ g ∈ S, g ∈ M ∧ g⁻¹ ∈ M) {x : G}
    (hx : x ∈ Subgroup.closure S) : x ∈ M ∧ x⁻¹ ∈ M := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact ⟨M.one_mem, by rw [inv_one]; exact M.one_mem⟩
  | mul x y _ _ a b =>
    exact ⟨M.mul_mem a.1 b.1, by rw [_root_.mul_inv_rev]; exact M.mul_mem b.2 a.2⟩
  | inv x _ a => exact ⟨a.2, by rw [inv_inv]; exact a.1⟩

end

end FTQCLean.AharonovBenOr.PrimeGates
