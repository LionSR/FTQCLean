/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedFaultSupport

/-! # Simultaneous replacements in an addressed circuit -/

open Matrix ManyBody
open scoped Matrix

namespace FTQCLean.AddressedFaultSupport

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- A chronological location carries its ideal gate and, when faulty,
one arbitrary replacement on its declared physical ports. -/
inductive Step (X : S → Type) [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] where
  | ideal (g : Gate X)
  | replaced (g : Gate X) (F : Matrix (Config X) (Config X) ℂ)
      (hF : F ∈ ManyBody.supportedOperators X g.ports)

def Step.gate : Step X → Gate X
  | .ideal g | .replaced g _ _ => g

def Step.op : Step X → Matrix (Config X) (Config X) ℂ
  | .ideal g => g.op
  | .replaced _ F _ => F

/-- Union of the original ports of the marked positions. -/
def faultPorts : List (Step X) → Finset S
  | [] => ∅
  | .ideal _ :: rest => faultPorts rest
  | .replaced g _ _ :: rest => g.ports ∪ faultPorts rest

@[simp] theorem faultPorts_ideal_prefix (gates : List (Gate X)) (steps : List (Step X)) :
    faultPorts (gates.map Step.ideal ++ steps) = faultPorts steps := by
  induction gates with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Evaluate all replacements in their original chronological order. -/
def evalHistory : List (Step X) → Matrix (Config X) (Config X) ℂ
  | [] => 1
  | g :: rest => evalHistory rest * g.op

/-- Pulling all replacements to the output adds the union of their
individual forward regions under the ideal suffixes. -/
def historyForward : List (Step X) → Finset S
  | [] => ∅
  | .ideal _ :: rest => historyForward rest
  | .replaced g _ _ :: rest =>
      forward (rest.map Step.gate) g.ports ∪ historyForward rest

/-- The chronological replacement product is one supported factor
times the ideal circuit. The factorization is an exact matrix equality,
including when some replacement terms have zero amplitude. -/
theorem evalHistory_factor (steps : List (Step X)) :
    ∃ E ∈ ManyBody.supportedOperators X (historyForward steps),
      evalHistory steps = E * eval (steps.map Step.gate) := by
  induction steps with
  | nil => exact ⟨1, one_mem _, (Matrix.one_mul 1).symm⟩
  | cons step rest ih =>
    obtain ⟨E, hE, hEq⟩ := ih
    cases step with
    | ideal g =>
      refine ⟨E, hE, ?_⟩
      change evalHistory rest * g.op = E * (eval (rest.map Step.gate) * g.op)
      rw [hEq, Matrix.mul_assoc]
    | replaced g F hF =>
      obtain ⟨A, hA, hAeq⟩ := replace_one [] (rest.map Step.gate) g F hF
      have heq : eval (rest.map Step.gate) * F = A * eval (g :: rest.map Step.gate) := by
        simpa only [eval, Matrix.mul_one, List.nil_append] using hAeq
      refine ⟨E * A, mul_mem (ManyBody.supportedOperators_mono Finset.subset_union_right hE)
        (ManyBody.supportedOperators_mono Finset.subset_union_left hA), ?_⟩
      change evalHistory rest * F = (E * A) * eval (g :: rest.map Step.gate)
      rw [hEq, Matrix.mul_assoc, heq, Matrix.mul_assoc]

/-- If the marked ports start inside a region closed under the ideal
schedule, the entire output factor stays inside that region. -/
theorem historyForward_subset_of_closed (steps : List (Step X)) {D : Finset S}
    (hF : faultPorts steps ⊆ D)
    (hD : ∀ g ∈ steps.map Step.gate, Disjoint D g.ports ∨ g.ports ⊆ D) :
    historyForward steps ⊆ D := by
  induction steps with
  | nil => exact Finset.empty_subset _
  | cons step rest ih =>
    have hrest (g : Gate X) (hg : g ∈ rest.map Step.gate) :
        Disjoint D g.ports ∨ g.ports ⊆ D :=
      hD g (List.mem_cons_of_mem _ hg)
    cases step with
    | ideal g => exact ih hF hrest
    | replaced g F h =>
      exact Finset.union_subset
        (forward_subset_of_closed _ (Finset.subset_union_left.trans hF) hrest)
        (ih (Finset.subset_union_right.trans hF) hrest)

end FTQCLean.AddressedFaultSupport
