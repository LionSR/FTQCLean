/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.GraphNonIsomorphism
import Mathlib.Data.Fintype.Pi

/-!
# Parallel repetition of the graph non-isomorphism protocol

In the `k`-fold parallel version of the GNI protocol, the verifier draws independent bits
`b ∈ {0,1}^k` and group elements `g ∈ G^k` and sends all messages `(g_i • x_{b_i})_i` at once.
The prover answers with a vector of bits and wins only if all `k` are correct.

* `sound`: if `x₁ = σ • x₀`, **every** prover wins on exactly `|G|^k` of the `(2|G|)^k` random
  choices, so its success probability is exactly `2^{-k}`.  Substituting `g'_i = g_i τ(b_i)`,
  with `τ(0) = 1` and `τ(1) = σ`, makes the messages independent of `b`, and for each message
  only the single answer vector `b = P(message)` wins.
* `complete`: for different orbits, an all-powerful prover wins on all `(2|G|)^k` choices.
-/

open Finset

namespace GNI

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X] {k : ℕ}

/-- The random choices `(b, g)` on which a parallel prover answers every round correctly. -/
def winsK (P : (Fin k → X) → Fin k → Bool) (x : Bool → X) :
    Finset ((Fin k → Bool) × (Fin k → G)) :=
  univ.filter fun p => P (fun i => p.2 i • x (p.1 i)) = p.1

/-- The re-randomisation `g ↦ g τ(b)`. -/
def shift (σ : G) : (Fin k → Bool) × (Fin k → G) ≃ (Fin k → Bool) × (Fin k → G) where
  toFun p := (p.1, fun i => p.2 i * if p.1 i then σ else 1)
  invFun p := (p.1, fun i => p.2 i * (if p.1 i then σ else 1)⁻¹)
  left_inv p := Prod.ext rfl (funext fun i => by by_cases h : p.1 i = true <;> simp [h])
  right_inv p := Prod.ext rfl (funext fun i => by by_cases h : p.1 i = true <;> simp [h])

/-- **Soundness of parallel repetition.**  For `x₁ = σ • x₀`, every prover wins on exactly
`|G|^k` of the `(2|G|)^k` random choices: success probability exactly `2^{-k}`. -/
theorem soundK (P : (Fin k → X) → Fin k → Bool) (x : Bool → X) (σ : G)
    (hσ : x true = σ • x false) :
    (winsK (G := G) P x).card = Fintype.card G ^ k := by
  classical
  have hmsg : ∀ p : (Fin k → Bool) × (Fin k → G),
      (fun i => p.2 i • x (p.1 i)) = fun i => (shift σ p).2 i • x false := by
    intro p
    funext i
    simp only [shift, Equiv.coe_fn_mk, mul_smul]
    cases p.1 i
    · simp
    · simp [hσ]
  rw [winsK, card_filter]
  calc (∑ p : (Fin k → Bool) × (Fin k → G),
        if P (fun i => p.2 i • x (p.1 i)) = p.1 then 1 else 0)
      = ∑ p : (Fin k → Bool) × (Fin k → G),
          if P (fun i => p.2 i • x false) = p.1 then 1 else 0 := by
        refine Fintype.sum_equiv (shift σ) _ _ fun p => ?_
        rw [hmsg p]
        rfl
    _ = ∑ g : Fin k → G, ∑ b : Fin k → Bool,
          if P (fun i => g i • x false) = b then 1 else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ _g : Fin k → G, 1 := by
        refine sum_congr rfl fun g _ => ?_
        rw [sum_ite_eq]
        simp
    _ = Fintype.card G ^ k := by simp

/-- **Completeness of parallel repetition.**  For different orbits the orbit-recognising prover
wins on every one of the `(2|G|)^k` random choices. -/
theorem completeK (x : Bool → X) (hx : ∀ σ : G, x true ≠ σ • x false) :
    ∃ P : (Fin k → X) → Fin k → Bool,
      (winsK (G := G) P x).card = (2 * Fintype.card G) ^ k := by
  classical
  refine ⟨fun m i => decide (∃ g : G, m i = g • x true), ?_⟩
  have : winsK (G := G) (k := k) (fun m i => decide (∃ g : G, m i = g • x true)) x = univ := by
    refine filter_true_of_mem fun p _ => funext fun i => ?_
    cases hb : p.1 i
    · simp only [decide_eq_false_iff_not, not_exists]
      intro g' he
      refine hx (g'⁻¹ * p.2 i) ?_
      rw [hb] at he
      rw [mul_smul, he, inv_smul_smul]
    · simp only [hb, decide_eq_true_eq]
      exact ⟨p.2 i, rfl⟩
  rw [this, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, mul_pow]

end GNI
