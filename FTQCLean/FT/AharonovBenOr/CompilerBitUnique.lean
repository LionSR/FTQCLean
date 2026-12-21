/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitDigits

/-!
# The input and output codes distinguish all values
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem pair_eq {s t u v : Bits} (h : pair s t = pair u v) : s = u ∧ t = v := by
  induction s generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons => simp at h
  | cons b l ih =>
    cases u with
    | nil => simp at h
    | cons a r =>
      rw [pair_cons, pair_cons] at h
      obtain ⟨he, hh⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨hu, hv⟩ := ih hh
      exact ⟨by rw [he, hu], hv⟩

theorem both_inj (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (both a b) := by
  intro x y h
  obtain ⟨hx, hy⟩ := pair_eq h
  exact Prod.ext (ha hx) (hb hy)

theorem lists_inj (ha : Function.Injective a) : Function.Injective (lists a) := by
  intro x y h
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons => simp [lists] at h
  | cons b l ih =>
    cases y with
    | nil => simp [lists] at h
    | cons v r =>
      rw [lists, lists] at h
      obtain ⟨he, hh⟩ := pair_eq (List.cons.inj h).2
      rw [ha he, ih hh]

theorem array_inj (n : ℕ) (ha : Function.Injective a) :
    Function.Injective (array n a) :=
  fun _ _ h => List.ofFn_injective (lists_inj ha h)

theorem unary_inj : Function.Injective unary := by
  intro x y h
  simpa using congrArg List.length h

theorem binary_inj : Function.Injective binary := by
  have hi : Function.Injective flag := fun _ _ h => (List.cons.inj h).1
  intro x y h
  simpa only [number_bits] using congrArg number (lists_inj hi h)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
