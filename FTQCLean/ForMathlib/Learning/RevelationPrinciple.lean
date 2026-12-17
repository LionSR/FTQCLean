/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi

/-!
# The revelation principle

A *mechanism* lets each agent `i` send a message `m_i ∈ M i` and maps the message profile to an
outcome `g m ∈ O`.  Agent `i` with private type `θ_i ∈ Θ i` values outcome `o` at
`v i θ_i o`.  The *direct mechanism* induced by a strategy profile `s` (with
`s i : Θ i → M i`) asks agents for their types and plays `g ∘ s`.

* `dominant`: if `s` is a dominant-strategy equilibrium of `(M, g)`, then truth-telling is a
  dominant strategy in the direct mechanism `g ∘ s`.  So `g ∘ s` is DSIC and implements the
  same social choice function.
* `bayesian`: likewise for Bayes–Nash equilibria with a common prior `π` on type profiles.

In both cases a lie `t` in the direct mechanism amounts to playing `s i t` in the original
mechanism, which cannot beat `s i θ_i`.
-/

open Finset

namespace Revelation

variable {ι : Type*} [DecidableEq ι] {Θ M : ι → Type*} {O : Type*}

/-- Apply a strategy profile to a type profile. -/
def play (s : ∀ i, Θ i → M i) (θ : ∀ i, Θ i) : ∀ i, M i := fun i => s i (θ i)

theorem play_update (s : ∀ i, Θ i → M i) (θ : ∀ i, Θ i) (i : ι) (t : Θ i) :
    play s (Function.update θ i t) = Function.update (play s θ) i (s i t) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [play]
  · simp [play, hj]

/-- `s` is a dominant-strategy equilibrium of the mechanism `g`. -/
def Dominant (v : ∀ i, Θ i → O → ℝ) (g : (∀ i, M i) → O) (s : ∀ i, Θ i → M i) : Prop :=
  ∀ i (θi : Θ i) (m : ∀ i, M i) (mi : M i),
    v i θi (g (Function.update m i mi)) ≤ v i θi (g (Function.update m i (s i θi)))

/-- Truth-telling is dominant in a direct mechanism `f`. -/
def DSIC (v : ∀ i, Θ i → O → ℝ) (f : (∀ i, Θ i) → O) : Prop :=
  ∀ i (θ : ∀ i, Θ i) (t : Θ i), v i (θ i) (f (Function.update θ i t)) ≤ v i (θ i) (f θ)

/-- **Revelation principle (dominant strategies).** -/
theorem dominant {v : ∀ i, Θ i → O → ℝ} {g : (∀ i, M i) → O} {s : ∀ i, Θ i → M i}
    (h : Dominant v g s) : DSIC v (fun θ => g (play s θ)) := by
  intro i θ t
  have := h i (θ i) (play s θ) (s i t)
  have e : Function.update (play s θ) i (s i (θ i)) = play s θ := Function.update_eq_self i _
  simp only [play_update]
  rwa [e] at this

section Bayes

variable [Fintype ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]

/-- Interim utility of agent `i` of type `θi` sending `mi` while the others follow `s`:
`∑_{θ : θ_i = θi} π θ · v_i(θi, g(m_i, s_{-i}(θ_{-i})))`. -/
noncomputable def interim (π : (∀ i, Θ i) → ℝ) (v : ∀ i, Θ i → O → ℝ) (g : (∀ i, M i) → O)
    (s : ∀ i, Θ i → M i) (i : ι) (θi : Θ i) (mi : M i) : ℝ :=
  ∑ θ ∈ univ.filter (fun θ : ∀ i, Θ i => θ i = θi),
    π θ * v i θi (g (Function.update (play s θ) i mi))

/-- `s` is a Bayes–Nash equilibrium. -/
def BNE (π : (∀ i, Θ i) → ℝ) (v : ∀ i, Θ i → O → ℝ) (g : (∀ i, M i) → O)
    (s : ∀ i, Θ i → M i) : Prop :=
  ∀ i (θi : Θ i) (mi : M i), interim π v g s i θi mi ≤ interim π v g s i θi (s i θi)

/-- Truth-telling is a Bayes–Nash equilibrium of the direct mechanism `f`. -/
def BIC (π : (∀ i, Θ i) → ℝ) (v : ∀ i, Θ i → O → ℝ) (f : (∀ i, Θ i) → O) : Prop :=
  ∀ i (θi t : Θ i),
    ∑ θ ∈ univ.filter (fun θ : ∀ i, Θ i => θ i = θi), π θ * v i θi (f (Function.update θ i t)) ≤
      ∑ θ ∈ univ.filter (fun θ : ∀ i, Θ i => θ i = θi), π θ * v i θi (f θ)

/-- **Revelation principle (Bayes–Nash).** -/
theorem bayesian {π : (∀ i, Θ i) → ℝ} {v : ∀ i, Θ i → O → ℝ} {g : (∀ i, M i) → O}
    {s : ∀ i, Θ i → M i} (h : BNE π v g s) : BIC π v (fun θ => g (play s θ)) := by
  intro i θi t
  have key := h i θi (s i t)
  unfold interim at key
  have e1 : ∀ θ ∈ univ.filter (fun θ : ∀ i, Θ i => θ i = θi),
      π θ * v i θi (g (play s (Function.update θ i t))) =
        π θ * v i θi (g (Function.update (play s θ) i (s i t))) := by
    intro θ _
    rw [play_update]
  have e2 : ∀ θ ∈ univ.filter (fun θ : ∀ i, Θ i => θ i = θi),
      π θ * v i θi (g (play s θ)) = π θ * v i θi (g (Function.update (play s θ) i (s i θi))) := by
    intro θ hθ
    rw [← (mem_filter.1 hθ).2]
    congr 3
    exact (Function.update_eq_self i (play s θ)).symm
  rw [sum_congr rfl e1, sum_congr rfl e2]
  exact key

end Bayes

end Revelation
