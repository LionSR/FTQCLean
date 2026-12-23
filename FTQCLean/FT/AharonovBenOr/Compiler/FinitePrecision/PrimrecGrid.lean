/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.PrimrecArithmetic

/-!
# Computability of the finite matrix operations
-/

open Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.Effective

noncomputable section

variable {d n j k a b c m : ℕ} {Γ α β δ : Type}
  [Primcodable α] [Primcodable β] [Primcodable δ] [Primcodable Γ]

open Primrec (fst snd nat_add nat_mul nat_div)

theorem array {f : α → Fin n → β} (h : ∀ i, Primrec fun a => f a i) : Primrec f :=
  Primrec.fin_curry.mpr
    (Primrec₂.swap ((Primrec.fin_curry₁ (f := fun i a => f a i)).mpr h))

theorem entry {f : α → Grid d} (hf : Primrec f) (i j : Fin d) :
    Primrec fun a => f a i j :=
  Primrec.fin_app.comp (Primrec.fin_app.comp hf (Primrec.const i)) (Primrec.const j)

theorem grid_add : Primrec₂ ((· + ·) : Grid d → Grid d → Grid d) := by
  apply Primrec₂.mk
  exact array fun i => array fun j => digit_add.comp (entry fst i j) (entry snd i j)

theorem grid_diag (d : ℕ) : Primrec (Grid.diag d) := by
  refine array fun i => array fun j => ?_
  by_cases hij : i = j
  · simp only [Grid.diag, ite_eq_left hij]
    exact (Primrec.id.pair (Primrec.const 0)).pair (Primrec.const (0, 0))
  · simp only [Grid.diag, ite_eq_right hij]
    exact Primrec.const _

theorem digit_sum {f : α → Fin n → Digit} (h : ∀ i, Primrec fun a => f a i)
    (s : Finset (Fin n)) : Primrec fun a => ∑ i ∈ s, f a i := by
  induction s using Finset.induction with
  | empty => simpa using (Primrec.const (α := α) (0 : Digit))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using digit_add.comp (h i) ih

theorem finite_all {p : α → Fin n → Prop} (h : ∀ i, PrimrecPred fun a => p a i) :
    PrimrecPred fun a => ∀ i, p a i := by
  suffices ∀ s : Finset (Fin n), PrimrecPred fun a => ∀ i ∈ s, p a i by
    simpa using this univ
  intro s
  induction s using Finset.induction with
  | empty =>
    apply (Primrec.eq.comp (Primrec.const true) (Primrec.const true)).of_eq
    simp
  | insert i s hi ih =>
    apply ((h i).and ih).of_eq
    simp

theorem grid_times : Primrec₂ (@Grid.times d) := by
  apply Primrec₂.mk
  exact array fun i => array fun j => digit_sum
    (fun r => digit_times.comp (entry fst i r) (entry snd r j)) univ

theorem grid_cut {p q : α → ℕ} {x : α → Grid d} (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec x) : Primrec fun a => Grid.cut (p a) (q a) (x a) :=
  array fun i => array fun j => digit_cut hp hq (entry hx i j)

theorem grid_close (t : ℕ) : Primrec₂ (@Grid.close d t) := by
  apply Primrec₂.mk
  unfold Grid.close
  apply PrimrecPred.decide
  refine finite_all fun i => finite_all fun j => ?_
  exact Primrec.eq.comp ((digit_close t).comp (entry fst i j) (entry snd i j))
    (Primrec.const true)

end

end FTQCLean.AharonovBenOr.FinitePrecision.Effective
