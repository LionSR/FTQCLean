/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Extend

/-!
# A counter for the physical window fit

A fixed numbering of the columns determines the order. Each step
tests one bit pattern and keeps the first lightest feasible pattern.
The counter starts at zero and stops after the last possible word.
On an infeasible right hand side the incumbent stays at zero.
-/

open Finset Matrix

namespace SurfaceComputation.Window

namespace Search

variable {V J : Type} [Fintype V] [Fintype J]

def word (order : V ≃ Fin (Fintype.card V)) (k : ℕ) (v : V) : F2 :=
  if k.testBit (order v).val then 1 else 0

omit [Fintype J] in
theorem covers (order : V ≃ Fin (Fintype.card V)) (x : V → F2) :
    ∃ k < 2 ^ Fintype.card V, word order k = x := by
  classical
  let e : Fin (2 ^ Fintype.card V) → (V → F2) := fun i => word order i.val
  have inj : Function.Injective e := by
    intro i j h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro a
    by_cases ha : a < Fintype.card V
    · have t := congrFun h (order.symm ⟨a, ha⟩)
      simp only [e, word, Equiv.apply_symm_apply] at t
      cases hi : i.val.testBit a <;> cases hj : j.val.testBit a <;> simp_all only
        [Bool.false_eq_true, ↓reduceIte, one_ne_zero, zero_ne_one]
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt ha)
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le t),
      Nat.testBit_eq_false_of_lt (j.isLt.trans_le t)]
  have size : Fintype.card (Fin (2 ^ Fintype.card V)) = Fintype.card (V → F2) := by
    rw [Fintype.card_fin, Fintype.card_fun]
    rfl
  obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card e).mpr ⟨inj, size⟩).2 x
  exact ⟨k.val, k.isLt, hk⟩

abbrev State (J V : Type) [Fintype V] :=
  (J → F2) × Fin (2 ^ Fintype.card V + 1) × (V → F2)

variable (H : Matrix J V F2) (order : V ≃ Fin (Fintype.card V))

def select (y : J → F2) (a x : V → F2) :=
  if H *ᵥ x = y ∧ (H *ᵥ a ≠ y ∨ hammingNorm x < hammingNorm a) then x else a

def tick (s : State J V) : State J V :=
  let (y, k, a) := s
  if h : k.val < 2 ^ Fintype.card V then
    (y, ⟨k.val + 1, by omega⟩, select H y a (word order k.val))
  else s

def start (y : J → F2) : State J V := (y, 0, 0)

def run (y : J → F2) (k : ℕ) := (tick H order)^[k] (start y)

def solve (y : J → F2) := (run H order y (2 ^ Fintype.card V)).2.2

theorem next (y : J → F2) (k : ℕ) :
    run H order y (k + 1) = tick H order (run H order y k) :=
  Function.iterate_succ_apply' _ _ _

theorem clock (y : J → F2) {k : ℕ} (hk : k ≤ 2 ^ Fintype.card V) :
    (run H order y k).1 = y ∧ (run H order y k).2.1.val = k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    rw [next]
    simp [tick, b, show k < 2 ^ Fintype.card V by omega, a]

end Search

end SurfaceComputation.Window
