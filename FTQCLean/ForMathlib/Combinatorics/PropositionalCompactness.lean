/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.CraigInterpolation
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic

/-!
# The compactness theorem of propositional logic

**Theorem** (`PropositionalCompactness.compactness`; Gödel 1930, Mal'cev 1936). A set of
propositional formulas, over any set of variables, is satisfiable as soon as each of its finite
subsets is.

**Proof.** Give `α → Bool` the product topology, compact by Tychonoff's theorem. The models of a
formula form a closed set (`PropositionalCompactness.isClosed_models`), since evaluation reads
finitely many coordinates; closed sets with the finite intersection property in a compact space
have a common point.

Consequences include the De Bruijn–Erdős theorem (an infinite graph is `k`-colourable iff all its
finite subgraphs are) and König's lemma.

## References

* K. Gödel, *Die Vollständigkeit der Axiome des logischen Funktionenkalküls*, Monatsh. Math.
  Phys. 37 (1930).
-/

open CraigInterpolation CraigInterpolation.Formula

namespace PropositionalCompactness

variable {α : Type*}

/-- Evaluation is continuous for the product topology on assignments. -/
theorem continuous_eval (φ : Formula α) : Continuous fun x : α → Bool => φ.eval x := by
  induction φ with
  | tt => exact continuous_const
  | ff => exact continuous_const
  | var a => exact continuous_apply a
  | neg φ ih => exact (continuous_of_discreteTopology (f := not)).comp ih
  | and φ ψ ih₁ ih₂ =>
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
      (ih₁.prodMk ih₂)
  | or φ ψ ih₁ ih₂ =>
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 || p.2)).comp
      (ih₁.prodMk ih₂)

/-- The models of a formula form a closed set. -/
theorem isClosed_models (φ : Formula α) : IsClosed {x : α → Bool | φ.eval x = true} :=
  (isClosed_discrete {true}).preimage (continuous_eval φ)

/-- **The compactness theorem.** -/
theorem compactness (Γ : Set (Formula α))
    (h : ∀ Δ : Finset (Formula α), (Δ : Set (Formula α)) ⊆ Γ → ∃ x, ∀ φ ∈ Δ, φ.eval x = true) :
    ∃ x : α → Bool, ∀ φ ∈ Γ, φ.eval x = true := by
  classical
  obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty
    (fun φ : Γ => {x : α → Bool | φ.val.eval x = true}) (fun φ => isClosed_models φ.val) fun u => by
      obtain ⟨x, hx⟩ := h (u.map (Function.Embedding.subtype _)) (by
        intro φ hφ
        simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
          Finset.mem_coe] at hφ
        obtain ⟨ψ, -, rfl⟩ := hφ
        exact ψ.property)
      refine ⟨x, Set.mem_univ _, ?_⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro φ hφ
      exact hx φ.val (Finset.mem_map_of_mem _ hφ)
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
  exact ⟨x, fun φ hφ => hx ⟨φ, hφ⟩⟩

end PropositionalCompactness
