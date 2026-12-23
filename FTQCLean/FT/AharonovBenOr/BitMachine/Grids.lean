/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Signed

/-!
# Finite matrix multiplication, shifts and comparisons in polynomial time
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open Fast (fst snd)

theorem grid_add : Fast₂ (grid d) (grid d) (grid d) ((· + ·) : Grid d → Grid d → Grid d) := by
  apply Fast₂.mk
  exact Fast.make_grid fun i j => digit_add.comp (fst.grid_entry i j) (snd.grid_entry i j)

theorem grid_diag (d : ℕ) : Fast binary (grid d) (Grid.diag d) := by
  refine Fast.make_grid fun i j => ?_
  by_cases h : i = j
  · simp only [Grid.diag, ite_eq_left h]
    exact ((Fast.identity _).pair (Fast.const 0)).pair (Fast.const (0, 0))
  · simp only [Grid.diag, ite_eq_right h]
    exact Fast.const _

theorem digit_sum {f : α → Fin n → Digit}
    (hf : ∀ i, Fast a digitCode fun x => f x i) (s : Finset (Fin n)) :
    Fast a digitCode fun x => ∑ i ∈ s, f x i := by
  induction s using Finset.induction with
  | empty => simpa using (Fast.const (a := a) (b := digitCode) (0 : Digit))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using digit_add.comp (hf i) ih

theorem grid_times : Fast₂ (grid d) (grid d) (grid d) (@Grid.times d) := by
  apply Fast₂.mk
  exact Fast.make_grid fun i j => digit_sum
    (fun r => digit_times.comp (fst.grid_entry i r) (snd.grid_entry r j)) Finset.univ

theorem grid_cut {p q : α → ℕ} {X : α → Grid d} (hp : Fast a unary p)
    (hq : Fast a unary q) (hx : Fast a (grid d) X) :
    Fast a (grid d) fun x => Grid.cut (2 ^ p x) (2 ^ q x) (X x) :=
  Fast.make_grid fun i j => digit_cut hp hq (hx.grid_entry i j)

theorem grid_close (t : ℕ) : Fast₂ (grid d) (grid d) flag (@Grid.close d t) := by
  apply Fast₂.mk
  unfold Grid.close
  refine Fast.all fun i => Fast.all fun j => ?_
  apply ((digit_close t).comp (fst.grid_entry i j) (snd.grid_entry i j)).of_eq
  simp

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
