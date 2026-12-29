/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Weight
import FTQCLean.Pauli.Qubit

/-!
# Odd repetition of binary Pauli labels

Copying every label an odd number of times preserves the symplectic
pairing. Its adjoint sums the labels in each block and ignores the
extra sites. This parity map does not increase weight and has a
weight-preserving section.
-/

open Finset

namespace Symp.Repetition

variable {ι τ : Type*}

/-- One extra site for each index, and two layers for each index
besides the original data layer. -/
abbrev Site (ι τ : Type*) := τ ⊕ (ι × Option (τ × Bool))

/-- Repeat each label and act trivially on the extra sites. -/
def lift (τ : Type*) : Symp ι F2 →ₗ[F2] Symp (Site ι τ) F2 where
  toFun v := mk (Sum.elim 0 (fun a => x v a.1)) (Sum.elim 0 (fun a => z v a.1))
  map_add' u v := by apply ext_xz <;> funext j <;> cases j <;> simp
  map_smul' c v := by apply ext_xz <;> funext j <;> cases j <;> simp

/-- Place all labels in the original layer. -/
def first (τ : Type*) (v : Symp ι F2) : Symp (Site ι τ) F2 :=
  mk (Sum.elim 0 (fun a => a.2.elim (x v a.1) 0))
    (Sum.elim 0 (fun a => a.2.elim (z v a.1) 0))

variable [Fintype τ]

/-- Sum the labels in each block. -/
def parity : Symp (Site ι τ) F2 →ₗ[F2] Symp ι F2 where
  toFun v := mk (fun i => ∑ j, x v (.inr (i, j))) (fun i => ∑ j, z v (.inr (i, j)))
  map_add' u v := by apply ext_xz <;> funext i <;> simp [sum_add_distrib]
  map_smul' c v := by apply ext_xz <;> funext i <;> simp [mul_sum, mul_add]

@[simp] theorem parity_lift (v : Symp ι F2) : parity (lift τ v) = v := by
  apply ext_xz <;> funext i <;>
    simp [parity, lift, Fintype.sum_option, Fintype.sum_prod_type, F2.add_self]

@[simp] theorem parity_first (v : Symp ι F2) : parity (first τ v) = v := by
  apply ext_xz <;> funext i <;> simp [parity, first, Fintype.sum_option]

omit [Fintype τ] in
theorem lift_injective : Function.Injective (lift (ι := ι) τ) := by
  intro u v h
  apply ext_xz <;> funext i
  · exact congrFun h (.inl (.inr (i, none)))
  · exact congrFun h (.inr (.inr (i, none)))

variable [Fintype ι]

theorem form_lift (v : Symp ι F2) (w : Symp (Site ι τ) F2) :
    form (lift τ v) w = form v (parity w) := by
  simp [form_apply, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    lift, parity, mul_sum, mul_add]

@[simp] theorem form_lift_lift (u v : Symp ι F2) :
    form (lift τ u) (lift τ v) = form u v := by rw [form_lift, parity_lift]

theorem mem_dual_map {U : Submodule F2 (Symp ι F2)} {w : Symp (Site ι τ) F2} :
    w ∈ dual (U.map (lift τ)) ↔ parity w ∈ dual U := by
  constructor
  · intro h v hv
    rw [← form_lift]
    exact h _ ⟨v, hv, rfl⟩
  · rintro h _ ⟨v, hv, rfl⟩
    exact (form_lift _ _).trans (h v hv)

theorem weight_first (v : Symp ι F2) : weight (first τ v) = weight v := by
  rw [weight_eq_sum, weight_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  conv_lhs => lhs; simp [first]
  rw [zero_add]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_option]
  by_cases h : v (.inl i) ≠ 0 ∨ v (.inr i) ≠ 0 <;> simp [first, h]

theorem weight_parity_le (v : Symp (Site ι τ) F2) : weight (parity v) ≤ weight v := by
  rw [weight_eq_sum, weight_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  apply le_add_left
  refine sum_le_sum fun i _ => ?_
  split
  · by_contra! h
    have hh (j) : v (.inl (.inr (i, j))) = 0 ∧ v (.inr (.inr (i, j))) = 0 := by
      have hu := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).1 hu j (mem_univ j)
      simpa using ht
    simp [parity, fun j => (hh j).1, fun j => (hh j).2] at *
  · exact Nat.zero_le _

end Symp.Repetition
