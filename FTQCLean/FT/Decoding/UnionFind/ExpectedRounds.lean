/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.Tail
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Degree bounds and explicit constants for the general union-find theorems

* `UnionFind.card_neighborFinset_edgeGraph_le`: if at most `D` edges end at every vertex that is not
  open, every edge is adjacent to at most `2 (D - 1)` others.
* `UnionFind.expected_rounds_le_logb`: for rates `p ≤ (4eΔ)⁻³` the expected number of rounds of
  growth is at most `4 + 2 log₂ N` on a graph with at most `N` edges.

Compare Yoshida, Lake and Yamasaki, arXiv:2602.20238, Theorem 2, on the mean parallel runtime. Here
only the number of rounds of growth is bounded; a running time is not formalized.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-! ### The degree of the edge graph -/

omit [Fintype V] [DecidablePred O] [DecidableEq E] in
/-- If at most `D` edges end at every vertex that is not open, every edge is adjacent to at most
`2 (D - 1)` other edges. -/
theorem card_neighborFinset_edgeGraph_le [DecidableRel (edgeGraph ends O).Adj] {D : ℕ}
    (hD : ∀ v, ¬ O v → #(univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v) ≤ D) (e : E) :
    #((edgeGraph ends O).neighborFinset e) ≤ 2 * (D - 1) := by
  classical
  let N : V → Finset E := fun v =>
    if O v then ∅ else (univ.filter fun f => (ends f).1 = v ∨ (ends f).2 = v).erase e
  have hN : ∀ v, ((ends e).1 = v ∨ (ends e).2 = v) → #(N v) ≤ D - 1 := by
    intro v hv
    simp only [N]
    split_ifs with h
    · simp
    · rw [card_erase_of_mem (by simpa using hv)]
      exact Nat.sub_le_sub_right (hD v h) 1
  have hsub : (edgeGraph ends O).neighborFinset e ⊆ N (ends e).1 ∪ N (ends e).2 := by
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨hne, w, hw, h1, h2⟩ := hf
    rw [mem_union]
    have key : f ∈ N w := by
      simp only [N, hw, ite_false, mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨hne.symm, h2⟩
    rcases h1 with h | h
    · exact Or.inl (h ▸ key)
    · exact Or.inr (h ▸ key)
  have h1 := hN _ (Or.inl rfl)
  have h2 := hN _ (Or.inr rfl)
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-! ### The expected number of rounds -/

theorem rounds_le_maxRounds {Φ : Finset E} {z : E → F2} {ε : Finset E} (h : faults z ε ⊆ Φ) :
    rounds ends O z ε ≤ maxRounds ends O Φ := by
  by_contra hlt
  exact lt_irrefl _ (lt_maxRounds.2 ⟨z, ε, h, not_le.1 hlt⟩)

/-- **The expected number of rounds of growth is logarithmic**, a form of
`UnionFind.expected_rounds_le_log` with explicit constants. For local stochastic faults of rate
`p ≤ (4eΔ)⁻³` on a graph with at most `N ≥ 1` edges, the expectation of the largest number of
rounds of growth for an error and an erasure inside the fault set is at most `4 + 2 log₂ N`. -/
theorem expected_rounds_le_logb [DecidableRel (edgeGraph ends O).Adj] {Δ : ℕ}
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) {w : Finset E → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p ≤ (1 / (4 * Real.exp 1 * (Δ : ℝ))) ^ 3) {N : ℕ}
    (hN : 1 ≤ N) (hE : Fintype.card E ≤ N) :
    ∑ Φ, w Φ * (maxRounds ends O Φ : ℝ) ≤ 4 + 2 * Real.logb 2 N := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have heΔ : 2 ≤ Real.exp 1 * (Δ : ℝ) := by nlinarith
  have hr : 2 * Real.exp 1 * (Δ : ℝ) * (1 / (4 * Real.exp 1 * (Δ : ℝ))) = 1 / 2 := by
    field_simp; norm_num
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set k := ⌈Real.logb 2 N⌉₊ with hk
  have hk1 : (k : ℝ) < Real.logb 2 N + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hN')
  have hk2 : (Fintype.card E : ℝ) ≤ 2 ^ k := by
    refine (Nat.cast_le.2 hE).trans ?_
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
    exact Nat.le_ceil _
  refine (expected_rounds_le hΔ hΔ1 h hp0 (q := 1 / (4 * Real.exp 1 * (Δ : ℝ))) (by positivity)
    ?_ hp (by rw [hr]; norm_num) k).trans ?_
  · rw [div_le_one (by positivity)]; linarith
  rw [hr]
  have h1 : (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) ≤ 2 ^ k / 2 :=
    div_le_div₀ (by positivity) hk2 (by norm_num) heΔ
  have h2 : (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (1 / 2) ^ (k + 1) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [pow_succ, one_div, inv_pow]
    field_simp
    norm_num
  have h3 : 2 * ((Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ))) * (1 / 2) ^ (k + 1) /
      (1 - 1 / 2) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by norm_num), mul_assoc]
    linarith
  linarith

end UnionFind
