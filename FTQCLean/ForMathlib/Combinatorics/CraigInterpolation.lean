/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Function.Basic

/-!
# Craig interpolation for propositional logic

Propositional formulas over variables `α` (`CraigInterpolation.Formula`) are evaluated at
assignments `x : α → Bool`.

* `CraigInterpolation.complete` (functional completeness, via Shannon expansion
  `f = (a ∧ f|_{a=1}) ∨ (¬a ∧ f|_{a=0})`): every Boolean function depending only on the
  variables in a finite set `s` is computed by a formula with variables in `s`.
* `CraigInterpolation.interpolation` (Craig 1957): if `φ ⊨ ψ` then there is a formula `θ`
  using only variables common to `φ` and `ψ` with `φ ⊨ θ` and `θ ⊨ ψ`. The interpolant
  computes `x ↦ ∃ x' agreeing with x on the common variables, φ(x')`.

## References

* W. Craig, *Linear reasoning. A new form of the Herbrand–Gentzen theorem*, J. Symb. Logic 22
  (1957).
-/

open Finset

namespace CraigInterpolation

variable {α : Type*} [DecidableEq α]

/-- Propositional formulas. -/
inductive Formula (α : Type*)
  | tt : Formula α
  | ff : Formula α
  | var : α → Formula α
  | neg : Formula α → Formula α
  | and : Formula α → Formula α → Formula α
  | or : Formula α → Formula α → Formula α

namespace Formula

/-- Evaluation at an assignment. -/
def eval (x : α → Bool) : Formula α → Bool
  | tt => true
  | ff => false
  | var a => x a
  | neg φ => !φ.eval x
  | and φ ψ => φ.eval x && ψ.eval x
  | or φ ψ => φ.eval x || ψ.eval x

/-- The variables of a formula. -/
def vars : Formula α → Finset α
  | tt => ∅
  | ff => ∅
  | var a => {a}
  | neg φ => φ.vars
  | and φ ψ => φ.vars ∪ ψ.vars
  | or φ ψ => φ.vars ∪ ψ.vars

/-- A formula only reads its own variables. -/
theorem eval_congr (φ : Formula α) {x y : α → Bool} (h : ∀ a ∈ φ.vars, x a = y a) :
    φ.eval x = φ.eval y := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | var a => exact h a (by simp [vars])
  | neg φ ih => simp only [eval, ih h]
  | and φ ψ ih₁ ih₂ =>
    simp only [eval, ih₁ fun a ha => h a (mem_union_left _ ha),
      ih₂ fun a ha => h a (mem_union_right _ ha)]
  | or φ ψ ih₁ ih₂ =>
    simp only [eval, ih₁ fun a ha => h a (mem_union_left _ ha),
      ih₂ fun a ha => h a (mem_union_right _ ha)]

end Formula

open Formula

/-- `f` depends only on the variables in `s`. -/
def DependsOn (f : (α → Bool) → Bool) (s : Finset α) : Prop :=
  ∀ x y, (∀ a ∈ s, x a = y a) → f x = f y

/-- **Functional completeness** (Shannon expansion). -/
theorem complete (s : Finset α) :
    ∀ f : (α → Bool) → Bool, DependsOn f s → ∃ φ : Formula α, φ.vars ⊆ s ∧ ∀ x, φ.eval x = f x := by
  induction s using Finset.induction_on with
  | empty =>
    intro f hf
    have hc : ∀ x, f x = f (fun _ => false) := fun x => hf _ _ (by simp)
    cases h : f (fun _ => false)
    · exact ⟨ff, by simp [vars], fun x => by rw [hc x, h]; rfl⟩
    · exact ⟨tt, by simp [vars], fun x => by rw [hc x, h]; rfl⟩
  | insert a s ha ih =>
    intro f hf
    have hdep : ∀ b, DependsOn (fun x => f (Function.update x a b)) s := fun b x y hxy => by
      refine hf _ _ fun c hc => ?_
      by_cases hca : c = a
      · subst hca; simp
      · rw [Function.update_of_ne hca, Function.update_of_ne hca]
        exact hxy c ((mem_insert.1 hc).resolve_left hca)
    obtain ⟨φ₁, hv₁, he₁⟩ := ih _ (hdep true)
    obtain ⟨φ₀, hv₀, he₀⟩ := ih _ (hdep false)
    refine ⟨or (and (var a) φ₁) (and (neg (var a)) φ₀), ?_, fun x => ?_⟩
    · simp only [vars]
      intro c hc
      simp only [mem_union, mem_singleton] at hc
      rcases hc with (rfl | hc) | (rfl | hc)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hv₁ hc)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hv₀ hc)
    · simp only [eval, he₁, he₀]
      have hx : Function.update x a (x a) = x := Function.update_eq_self a x
      cases hxa : x a
      · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
        rw [← hxa, hx]
      · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
        rw [← hxa, hx]

/-- **Craig interpolation.** -/
theorem interpolation (φ ψ : Formula α) (h : ∀ x, φ.eval x = true → ψ.eval x = true) :
    ∃ θ : Formula α, θ.vars ⊆ φ.vars ∩ ψ.vars ∧ (∀ x, φ.eval x = true → θ.eval x = true) ∧
      ∀ x, θ.eval x = true → ψ.eval x = true := by
  classical
  set c := φ.vars ∩ ψ.vars
  -- the semantic interpolant: some assignment agreeing on the common variables satisfies `φ`
  let f : (α → Bool) → Bool := fun x =>
    decide (∃ x' : α → Bool, (∀ a ∈ c, x' a = x a) ∧ φ.eval x' = true)
  have hf : DependsOn f c := fun x y hxy => by
    simp only [f]
    congr 1
    exact propext ⟨fun ⟨x', h1, h2⟩ => ⟨x', fun a ha => (h1 a ha).trans (hxy a ha), h2⟩,
      fun ⟨x', h1, h2⟩ => ⟨x', fun a ha => (h1 a ha).trans (hxy a ha).symm, h2⟩⟩
  obtain ⟨θ, hv, he⟩ := complete c f hf
  refine ⟨θ, hv, fun x hx => ?_, fun x hx => ?_⟩
  · rw [he]; simpa [f] using ⟨x, fun _ _ => rfl, hx⟩
  · rw [he] at hx
    obtain ⟨x', h1, h2⟩ := by simpa [f] using hx
    -- glue `x'` on the variables of `φ` with `x` elsewhere
    let z : α → Bool := fun a => if a ∈ φ.vars then x' a else x a
    have hz1 : φ.eval z = true := by
      rw [← h2]; exact φ.eval_congr fun a ha => by simp [z, ha]
    have hz2 := h z hz1
    rw [← hz2]
    refine ψ.eval_congr fun a ha => ?_
    simp only [z]
    split_ifs with h'
    · exact (h1 a (mem_inter.2 ⟨h', ha⟩)).symm
    · rfl

end CraigInterpolation
