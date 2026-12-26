/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.MatchingGrowthState
import FTQCLean.FT.Counting.WeightedMatching
import FTQCLean.FT.UnionFind.MatchingGraph

/-!
# The growth time of matching on the matching graph of a circuit

`MatchingGrowth.sum_exp_growthTime_le` bounds the growth time of minimum-weight matching on a finite
graph with one fault per edge. Here it is applied to a `MatchingGraph` of a detector error model:
the edges are the links that some fault of the circuit has, and the open vertices are the boundary
vertices, as in `FTQCLean/FT/UnionFind/MatchingGraph.lean`, where `relBd_linkVec` shows that the
syndrome of the graph is that of the circuit. The length of a link `e` is `-log (ε e)`, the cost
used by the matching decoder of `FTQCLean/FT/Counting/WeightedMatching.lean`. The noise acts on the
faults of the circuit.

## Main results

* `MatchingGraph.sum_exp_growth_le`, `MatchingGraph.mean_growth_le`: under the condition of
  `MatchingGraph.prob_logicalFail_le`, the growth time `T` satisfies
  `E exp (T / 2) ≤ 1 + 3 κ n / (1 - ρ)` and has mean at most `2 log (1 + 3 κ n / (1 - ρ))`.
-/

open Finset Matrix MatchingGrowth

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq V]
  {P : DistProblem Con Obs ι} (G : MatchingGraph P V)

/-- The length of a link. -/
noncomputable def linkLength (ε : Sym2 V → ℝ) (e : G.Edge) : ℝ := -Real.log (ε e.val)

section Probability

variable [DecidableEq ι]

open Classical in
/-- The **growth time** of minimum-weight matching on the matching graph for the faults `Φ`. -/
noncomputable def growth (ε : Sym2 V → ℝ) (Φ : Finset ι) : ℝ :=
  growthTime G.ends G.IsOpen (G.linkLength ε) (labelSet G.edgeLab Φ)

omit [DecidableEq ι] in
private theorem sum_pushWeight_mul {E : Type*} [Fintype E] [DecidableEq E] (f : ι → Option E)
    (w : Finset ι → ℝ) (g : Finset E → ℝ) : ∑ Ψ, pushWeight f w Ψ * g Ψ =
      ∑ Φ, w Φ * g (labelSet f Φ) := by
  unfold pushWeight
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := labelSet f) fun _ _ => mem_univ _]
  refine sum_congr rfl fun Ψ _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun Φ hΦ => by rw [(mem_filter.1 hΦ).2]

variable [AddCommGroup V] {steps : Finset V} {ε : Sym2 V → ℝ}
  {w : Finset ι → ℝ} {q : ι → ℝ} {κ ρ : ℝ}

open Classical in
omit [DecidableEq ι] in
private theorem sum_links_le (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    {g : Sym2 V → ℝ} (hg : ∀ e, 0 ≤ g e) (v : G.Vertex) :
    ∑ e with (G.ends e).1 = v ∨ (G.ends e).2 = v, g e.val ≤
      ∑ x ∈ steps, g s(v.val, v.val + x) := by
  have hinj : Set.InjOn (fun x => s(v.val, v.val + x)) (steps : Set V) := by
    intro x _ y _ h
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact add_left_cancel h
    · have hy : y = 0 := by simpa using h1.symm
      have hx : x = 0 := by simpa using h2
      rw [hx, hy]
  rw [← sum_image (f := g) hinj, ← sum_image (f := g) (g := Subtype.val)
    (Subtype.val_injective.injOn)]
  refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => hg e
  obtain ⟨e, he', rfl⟩ := mem_image.1 he
  have hmem : ∀ u, e.val = s(v.val, u) → e.val ∈ steps.image fun x => s(v.val, v.val + x) := by
    intro u hu
    obtain ⟨μ, hμ⟩ := mem_links.1 e.property
    refine mem_image.2 ⟨u - v.val, hsteps μ _ _ (hu ▸ hμ), ?_⟩
    simp only [add_sub_cancel]
    exact hu.symm
  rcases (mem_filter.1 he').2 with rfl | rfl
  · exact hmem _ (G.mk_ends e).symm
  · exact hmem _ ((G.mk_ends e).symm.trans Sym2.eq_swap)

/-- **Exponential moment of the growth time on a matching graph.** Under the condition of
`prob_logicalFail_le` (the usual threshold condition of matching, for unequal rates),
`E exp (T / 2) ≤ 1 + 3 κ n / (1 - ρ)`, where `n` is the number of vertices of links. -/
theorem sum_exp_growth_le (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε1 : ∀ μ e, G.lab μ = some e → ε e ≤ 1) (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    (hw : IsLocalStochastic w q) (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1) :
    ∑ Φ, w Φ * Real.exp (G.growth ε Φ / 2) ≤ 1 + 3 * κ * Fintype.card G.Vertex / (1 - ρ) := by
  classical
  have hq := hw.rate_nonneg
  have hpos : ∀ e : G.Edge, 0 < ε e.val := fun e =>
    let ⟨μ, h⟩ := mem_links.1 e.property
    hε0 μ e h
  have hsqrt : ∀ e : G.Edge, Real.exp (-(1 * G.linkLength ε e / 2)) = √(ε e.val) := fun e => by
    rw [linkLength, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hpos e)]
    congr 1
    ring
  have h := sum_exp_growthTime_le (ends := G.ends) (O := G.IsOpen) (ℓ := G.linkLength ε)
    (θ := 1) (ρ := ρ) (hw.pushWeight G.edgeLab) (fun e => linkRate_nonneg hq e)
    (fun e =>
      let ⟨μ, h⟩ := mem_links.1 e.property
      neg_nonneg.2 (Real.log_nonpos (hε0 μ e h).le (hε1 μ e h))) one_pos hκ
    (fun e => ?_) hρ0 hρ1 fun v _ => ?_
  · rw [sum_pushWeight_mul G.edgeLab w fun Ψ =>
      Real.exp (1 / 2 * growthTime G.ends G.IsOpen (G.linkLength ε) Ψ)] at h
    refine le_trans (le_of_eq (sum_congr rfl fun Φ _ => ?_)) h
    rw [growth, div_eq_inv_mul, one_div]
  · have h1 : linkRate G.edgeLab q e = linkRate G.lab q e.val :=
      sum_congr (filter_congr fun μ _ => G.edgeLab_eq_some) fun _ _ => rfl
    have h2 : openFactor G.ends G.IsOpen κ e = G.boundaryFactor κ e.val := by
      unfold openFactor boundaryFactor
      refine if_congr ?_ rfl rfl
      rw [← G.mk_ends e]
      simp [IsOpen]
    rw [h1, h2, one_mul, linkLength, neg_neg, Real.exp_log (hpos e)]
    exact hrate e.val
  · simp_rw [hsqrt]
    exact (G.sum_links_le hsteps (g := fun e => 2 * √(ε e) / (ρ + 2 * √(ε e)))
      (fun e => by positivity) v).trans (hsum v.val)

/-- **The mean growth time on a matching graph is `O(log n)`.** -/
theorem mean_growth_le (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε1 : ∀ μ e, G.lab μ = some e → ε e ≤ 1) (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    (hw : IsLocalStochastic w q) (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1)
    {n : ℕ} (hn : Fintype.card G.Vertex ≤ n) :
    ∑ Φ, w Φ * G.growth ε Φ ≤ 2 * Real.log (1 + 3 * κ * n / (1 - ρ)) := by
  have hn' : (Fintype.card G.Vertex : ℝ) ≤ n := by exact_mod_cast hn
  have h1ρ : 0 < 1 - ρ := by linarith
  have h := (G.sum_exp_growth_le hsteps hε1 hε0 hw hκ hrate hρ0 hρ1 hsum).trans
    (add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn' (by linarith)) h1ρ.le) 1)
  set M := 1 + 3 * κ * (n : ℝ) / (1 - ρ)
  have hM : 0 < M := by
    have : 0 ≤ 3 * κ * (n : ℝ) / (1 - ρ) :=
      div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) h1ρ.le
    positivity
  have h1 : ∀ Φ, w Φ * (G.growth ε Φ / 2 - Real.log M + 1) ≤
      w Φ * Real.exp (G.growth ε Φ / 2) / M := fun Φ => by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg Φ)
    have := Real.add_one_le_exp (G.growth ε Φ / 2 - Real.log M)
    rwa [Real.exp_sub, Real.exp_log hM] at this
  have h2 := sum_le_sum fun Φ (_ : Φ ∈ univ) => h1 Φ
  rw [← sum_div] at h2
  have h3 : ∑ Φ, w Φ * (G.growth ε Φ / 2 - Real.log M + 1) =
      (∑ Φ, w Φ * G.growth ε Φ) / 2 - Real.log M + 1 := by
    have : ∀ Φ, w Φ * (G.growth ε Φ / 2 - Real.log M + 1) =
        w Φ * G.growth ε Φ / 2 + (1 - Real.log M) * w Φ := fun Φ => by ring
    rw [sum_congr rfl fun Φ _ => this Φ, sum_add_distrib, ← sum_div, ← mul_sum, hw.sum_eq_one]
    ring
  have h4 := h2.trans ((div_le_one hM).2 h)
  rw [h3] at h4
  linarith

end Probability

end MatchingGraph
