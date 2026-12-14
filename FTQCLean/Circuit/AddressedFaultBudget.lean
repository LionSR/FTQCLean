/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedFaultHistory

/-!
# Counting occurrences in addressed histories

An occurrence is a replaced step in a physical schedule. In particular,
two replacements at the same port still cost two occurrences. Support
projection to data lanes is a separate estimate.
-/

open Matrix ManyBody

namespace FTQCLean.AddressedFaultSupport

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- Count replaced occurrences even when they use identical ports. -/
def replacementCount : List (Step X) → ℕ
  | [] => 0
  | .ideal _ :: rest => replacementCount rest
  | .replaced _ _ _ :: rest => replacementCount rest + 1

@[simp] theorem replacementCount_ideal (gates : List (Gate X)) :
    replacementCount (gates.map Step.ideal) = 0 := by
  induction gates with
  | nil => rfl
  | cons g rest ih => exact ih

theorem replacementCount_append (steps rest : List (Step X)) :
    replacementCount (steps ++ rest) = replacementCount steps + replacementCount rest := by
  induction steps with
  | nil => simp [replacementCount]
  | cons step steps ih =>
    cases step with
    | ideal g => exact ih
    | replaced g F hF =>
      simp only [List.cons_append, replacementCount, ih]
      omega

/-- Zero marked occurrences identifies the original chronological list,
rather than only asserting that its evaluation happens to be ideal. -/
theorem eq_ideal_of_replacementCount_eq_zero (steps : List (Step X))
    (h : replacementCount steps = 0) : steps = (steps.map Step.gate).map Step.ideal := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | ideal g => exact congrArg (List.cons (.ideal g)) (ih h)
    | replaced g F hF =>
      change replacementCount rest + 1 = 0 at h
      omega

@[simp] theorem evalHistory_ideal (gates : List (Gate X)) :
    evalHistory (gates.map Step.ideal) = eval gates := by
  induction gates with
  | nil => rfl
  | cons g rest ih => simp only [List.map_cons, evalHistory, Step.op, eval, ih]

theorem evalHistory_eq_eval_of_replacementCount_eq_zero (steps : List (Step X))
    (h : replacementCount steps = 0) :
    evalHistory steps = eval (steps.map Step.gate) := by
  calc
    _ = evalHistory ((steps.map Step.gate).map Step.ideal) :=
      congrArg evalHistory (eq_ideal_of_replacementCount_eq_zero steps h)
    _ = _ := evalHistory_ideal _

theorem faultPorts_eq_empty_of_replacementCount_eq_zero (steps : List (Step X))
    (h : replacementCount steps = 0) : faultPorts steps = ∅ := by
  calc
    _ = faultPorts ((steps.map Step.gate).map Step.ideal) :=
      congrArg faultPorts (eq_ideal_of_replacementCount_eq_zero steps h)
    _ = _ := by
      simpa only [List.append_nil, faultPorts] using
        faultPorts_ideal_prefix (steps.map Step.gate) []

/-- A gate contributes at most its footprint bound to the projected
union. The estimate permits overlap but never refunds an occurrence. -/
theorem card_image_faultPorts_le_replacementCount {J : Type} [DecidableEq J]
    (site : S → J) (steps : List (Step X)) (d : ℕ)
    (h : ∀ g ∈ steps.map Step.gate, (g.ports.image site).card ≤ d) :
    ((faultPorts steps).image site).card ≤ replacementCount steps * d := by
  induction steps with
  | nil => simp [faultPorts, replacementCount]
  | cons step rest ih =>
    have hrest (g : Gate X) (hg : g ∈ rest.map Step.gate) :
        (g.ports.image site).card ≤ d := h g (List.mem_cons_of_mem _ hg)
    cases step with
    | ideal g => exact ih hrest
    | replaced g F hF =>
      have hg := h g (List.mem_cons_self (a := g) (l := rest.map Step.gate))
      simp only [faultPorts, Finset.image_union, replacementCount, Nat.add_mul, Nat.one_mul]
      exact (Finset.card_union_le _ _).trans (by
        rw [Nat.add_comm]
        exact Nat.add_le_add (ih hrest) hg)

/-- The single-lane case supplies the standard support bound for a
coordinate-local gate schedule. -/
theorem card_image_faultPorts_le_count {J : Type} [DecidableEq J]
    (site : S → J) (steps : List (Step X))
    (h : ∀ g ∈ steps.map Step.gate, (g.ports.image site).card ≤ 1) :
    ((faultPorts steps).image site).card ≤ replacementCount steps := by
  simpa only [Nat.mul_one] using card_image_faultPorts_le_replacementCount site steps 1 h

theorem card_image_ports_le_one_of_constant {J : Type} [DecidableEq J]
    (site : S → J) (g : Gate X) (j : J) (h : ∀ x ∈ g.ports, site x = j) :
    (g.ports.image site).card ≤ 1 := by
  have hsub : g.ports.image site ⊆ {j} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_singleton.mpr (h y hy)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton j)

end FTQCLean.AddressedFaultSupport
