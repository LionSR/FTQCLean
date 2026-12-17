/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# An interactive proof for graph non-isomorphism

The Goldreich–Micali–Wigderson protocol, for an arbitrary finite group `G` acting on a set `X`.
The verifier holds `x₀, x₁ ∈ X` and wants to be convinced they lie in *different* orbits.
It flips a coin `b`, draws a uniform `g ∈ G`, and sends `g • x_b`.  The prover answers with a
bit `P (g • x_b)` and wins if the answer is `b`.

* **Completeness** (`complete`).  If the orbits differ, the prover that recognises the orbit of
  `x₁` wins on all `2 |G|` random choices.
* **Soundness** (`sound`).  If `x₁ = σ • x₀`, the message has the same distribution for
  `b = 0, 1`, so *every* prover wins on exactly `|G|` of the `2 |G|` random choices.

For graph non-isomorphism (`gni_sound`, `gni_complete`), `G = Perm V` acts on adjacency
matrices `V → V → Bool` by relabelling the vertices.
-/

open Finset

namespace GNI

section Action

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- The random choices `(b, g)` on which prover `P` answers correctly. -/
def wins (P : X → Bool) (x : Bool → X) : Finset (Bool × G) :=
  univ.filter fun p => P (p.2 • x p.1) = p.1

theorem card_wins (P : X → Bool) (x : Bool → X) :
    (wins (G := G) P x).card = (univ.filter fun g : G => P (g • x false) = false).card +
      (univ.filter fun g : G => P (g • x true) = true).card := by
  simp only [wins, card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- **Soundness.**  If `x₁ = σ • x₀`, every prover wins on exactly `|G|` of the `2|G|` random
choices: success probability exactly `1/2`. -/
theorem sound (P : X → Bool) (x : Bool → X) (σ : G) (hσ : x true = σ • x false) :
    (wins (G := G) P x).card = Fintype.card G := by
  rw [card_wins (G := G), hσ]
  have h : (univ.filter fun g : G => P (g • σ • x false) = true).card =
      (univ.filter fun g : G => P (g • x false) = true).card := by
    refine card_bij (fun g _ => g * σ) (fun g hg => ?_) (fun g _ g' _ h => mul_right_cancel h)
      (fun g hg => ⟨g * σ⁻¹, ?_, by simp⟩)
    · simpa [mul_smul] using hg
    · simpa [mul_smul] using hg
  have hc := card_filter_add_card_filter_not (s := (univ : Finset G))
    (fun g => P (g • x false) = true)
  simp only [Bool.not_eq_true, card_univ] at hc
  omega

/-- **Completeness.**  If `x₀` and `x₁` lie in different orbits, the prover answering "is the
message in the orbit of `x₁`?" always wins. -/
theorem complete (x : Bool → X) (hx : ∀ σ : G, x true ≠ σ • x false) :
    ∃ P : X → Bool, (wins (G := G) P x).card = 2 * Fintype.card G := by
  classical
  refine ⟨fun y => decide (∃ g : G, y = g • x true), ?_⟩
  rw [card_wins (G := G)]
  have h1 : (univ.filter fun g : G =>
      decide (∃ g' : G, g • x true = g' • x true) = true) = univ :=
    filter_true_of_mem fun g _ => by simpa using ⟨g, rfl⟩
  have h0 : (univ.filter fun g : G =>
      decide (∃ g' : G, g • x false = g' • x true) = false) = univ := by
    refine filter_true_of_mem fun g _ => ?_
    simp only [decide_eq_false_iff_not, not_exists]
    intro g' he
    refine hx (g'⁻¹ * g) ?_
    rw [mul_smul, he, inv_smul_smul]
  rw [h0, h1, card_univ]
  ring

end Action

section Graph

variable {V : Type*}

/-- Relabelling the vertices of an adjacency matrix. -/
instance : MulAction (Equiv.Perm V) (V → V → Bool) where
  smul π A i j := A (π⁻¹ i) (π⁻¹ j)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem perm_smul_apply (π : Equiv.Perm V) (A : V → V → Bool) (i j : V) :
    (π • A) i j = A (π⁻¹ i) (π⁻¹ j) := rfl

/-- Two adjacency matrices are isomorphic if some relabelling maps one onto the other. -/
def Iso (A B : V → V → Bool) : Prop := ∃ σ : Equiv.Perm V, ∀ i j, B (σ i) (σ j) = A i j

theorem iso_iff_smul (A B : V → V → Bool) : Iso A B ↔ ∃ σ : Equiv.Perm V, B = σ • A := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, funext fun i => funext fun j => ?_⟩
    rw [perm_smul_apply, ← hσ]
    simp
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, fun i j => by simp [perm_smul_apply]⟩

/-- **GNI soundness.**  For isomorphic graphs every prover wins with probability exactly `1/2`:
on `n!` of the `2 · n!` random choices. -/
theorem gni_sound [Fintype V] [DecidableEq V] (A B : V → V → Bool) (h : Iso A B)
    (P : (V → V → Bool) → Bool) :
    (wins (G := Equiv.Perm V) P (fun b => if b then B else A)).card =
      Fintype.card (Equiv.Perm V) := by
  obtain ⟨σ, hσ⟩ := (iso_iff_smul A B).1 h
  exact sound P _ σ (by simpa using hσ)

/-- **GNI completeness.**  For non-isomorphic graphs an all-powerful prover always wins. -/
theorem gni_complete [Fintype V] [DecidableEq V] (A B : V → V → Bool) (h : ¬Iso A B) :
    ∃ P : (V → V → Bool) → Bool,
      (wins (G := Equiv.Perm V) P (fun b => if b then B else A)).card =
        2 * Fintype.card (Equiv.Perm V) := by
  refine complete _ fun σ hσ => h ((iso_iff_smul A B).2 ⟨σ, by simpa using hσ⟩)

end Graph

end GNI
