/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.GreedyTail
import FTQCLean.FT.Decoding.UnionFind.MatchingGraph

/-!
# The greedy matching decoder of a detector error model

Let every fault of a detector error model flip the detectors at the ends of one link of a matching
graph (`MatchingGraph`). The greedy decoder of the model runs on this graph, as the union-find
decoder in `FTQCLean/FT/Decoding/UnionFind/MatchingGraph.lean`.

* `MatchingGraph.IsGreedy dec`: the decoder `dec` returns, on every syndrome, the output of some
  run of the greedy decoder; ties may be broken in any way.
* `MatchingGraph.exists_isGreedy`, `MatchingGraph.IsGreedy.isConsistent`: such decoders exist, and
  return a correction with the measured syndrome.
* `MatchingGraph.IsGreedy.rpow_le_card`: a logical error needs at least `(d/4) ^ log_3 2` faults.
* `MatchingGraph.exists_faults_forall_greedy_fail`: on a shortest path between the boundaries there
  are at most `3 (d/2) ^ log_3 2` faults on which every greedy decoder fails.
* `MatchingGraph.prob_greedy_fail_le`: the threshold theorem with exponent `(d/4) ^ log_3 2`.
-/

open Finset Matrix Peeling GreedyMatching

namespace GreedyMatching

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype V]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-- The greedy decoder returns a correction with the measured syndrome. -/
theorem Decodes.relBd_eq {z C : E → F2} (h : Decodes ends O z C) :
    relBd ends O C = relBd ends O z := by
  obtain ⟨F, R, -, hc, h0⟩ := exists_cover_of_run zero_le_one (Run.approx h).2
  have hR : relBd ends O R = 0 := by
    funext v
    rw [hc.relBd_eq]
    simp
  rw [map_add, map_add, hR, add_zero] at h0
  funext v
  have h1 := congrFun h0 v
  rw [Pi.add_apply, Pi.zero_apply] at h1
  rw [eq_neg_of_add_eq_zero_left h1, F2.neg_eq]

end GreedyMatching

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq V]
  {P : DistProblem Con Obs ι} (G : MatchingGraph P V)

/-! ### The decoder -/

/-- **Greedy decoders of a detector error model.** For the syndrome of every error `f`, the links of
the correction of `dec` are the output of a complete run of the greedy decoder that starts from the
measured defects. The order among the shortest walks is free. -/
def IsGreedy (dec : Decoder P) : Prop :=
  ∀ f : ι → F2, GreedyMatching.Run G.ends G.IsOpen
    (univ.filter (G.vertexSyndrome (P.H *ᵥ f) · ≠ 0), 0) (∅, G.linkVec (dec.decode (P.H *ᵥ f)))

theorem defects_linkVec (f : ι → F2) :
    defects G.ends G.IsOpen (G.linkVec f) =
      univ.filter (G.vertexSyndrome (P.H *ᵥ f) · ≠ 0) := by
  rw [defects, G.relBd_linkVec]

variable {G} in
theorem IsGreedy.decodes {dec : Decoder P} (h : G.IsGreedy dec) (f : ι → F2) :
    Decodes G.ends G.IsOpen (G.linkVec f) (G.linkVec (dec.decode (P.H *ᵥ f))) := by
  rw [Decodes, G.defects_linkVec]
  exact h f

/-- Every vector of links comes from faults that are not more in number. -/
theorem exists_linkVec_eq (z : G.Edge → F2) :
    ∃ f : ι → F2, G.linkVec f = z ∧ #(univ.filter (f · ≠ 0)) ≤ #(univ.filter (z · ≠ 0)) := by
  classical
  choose rep hrep using fun e : G.Edge => mem_links.1 e.property
  refine ⟨fun μ => ∑ e, if rep e = μ then z e else 0, funext fun e => ?_, ?_⟩
  · unfold linkVec
    rw [sum_comm]
    rw [sum_eq_single e]
    · rw [sum_ite_eq]
      simp [G.edgeLab_eq_some, hrep]
    · intro e' _ hne
      rw [sum_ite_eq]
      refine ite_eq_right fun h => hne ?_
      have h1 := (mem_filter.1 h).2
      rw [G.edgeLab_eq_some, hrep, Option.some.injEq] at h1
      exact Subtype.ext h1
    · simp
  · refine (card_le_card fun μ hμ => ?_).trans (card_image_le (f := rep))
    obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 hμ).2
    split_ifs at he with h
    · exact mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, he⟩, h⟩
    · exact absurd rfl he

/-- The links of an error are not more than its faults. -/
theorem card_linkVec_le (f : ι → F2) :
    #(univ.filter (G.linkVec f · ≠ 0)) ≤ #(univ.filter (f · ≠ 0)) := by
  classical
  rw [← card_image_of_injective _ (Option.some_injective G.Edge)]
  refine (card_le_card fun e he => ?_).trans (card_image_le (f := G.edgeLab))
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  obtain ⟨μ, hμ, hne⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 he').2
  exact mem_image.2 ⟨μ, mem_filter.2 ⟨mem_univ _, hne⟩, (mem_filter.1 hμ).2⟩

/-- **Greedy decoders exist.** -/
theorem exists_isGreedy : ∃ dec : Decoder P, G.IsGreedy dec := by
  classical
  have key : ∀ σ : Con → F2, ∃ c : ι → F2, (∃ f, P.H *ᵥ f = σ) →
      GreedyMatching.Run G.ends G.IsOpen
        (univ.filter (G.vertexSyndrome σ · ≠ 0), 0) (∅, G.linkVec c) := by
    intro σ
    by_cases h : ∃ f, P.H *ᵥ f = σ
    · obtain ⟨f, rfl⟩ := h
      obtain ⟨C, hC⟩ := exists_decodes (ends := G.ends) (O := G.IsOpen) (G.linkVec f)
      obtain ⟨c, rfl⟩ := G.linkVec_surjective C
      rw [Decodes, G.defects_linkVec] at hC
      exact ⟨c, fun _ => hC⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose c hc using key
  exact ⟨⟨c⟩, fun f => hc _ ⟨f, rfl⟩⟩

variable {G}

/-- **Greedy decoders return a correction with the measured syndrome.** -/
theorem IsGreedy.isConsistent {dec : Decoder P} (h : G.IsGreedy dec) : dec.IsConsistent := by
  intro f
  have h1 := (h.decodes f).relBd_eq
  rw [G.relBd_linkVec, G.relBd_linkVec] at h1
  funext d
  rw [← G.vertexSyndrome_pos, ← G.vertexSyndrome_pos, h1]

theorem mulVec_L_eq_zero_iff [Nonempty Obs] {x : ι → F2} :
    P.L *ᵥ x = 0 ↔ G.linkVec x ∈ G.trivialSpace := by
  refine ⟨fun h => ?_, G.mulVec_L_eq_zero⟩
  have h1 := congrFun h (Classical.arbitrary Obs)
  simp only [mulVec, dotProduct, G.L_eq, Pi.zero_apply] at h1
  rw [G.sum_elim_mul] at h1
  exact h1

theorem IsGreedy.notMem {dec : Decoder P} {f : ι → F2}
    (hfail : P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0) :
    G.linkVec f + G.linkVec (dec.decode (P.H *ᵥ f)) ∉ G.trivialSpace :=
  fun hmem => hfail (G.mulVec_L_eq_zero (G.linkVec_add _ _ ▸ hmem))

/-! ### The number of faults of a logical error -/

/-- **A logical error of a greedy decoder needs at least `(d/4) ^ log_3 2` faults.** -/
theorem IsGreedy.rpow_le_card {dec : Decoder P} (h : G.IsGreedy dec) {d : ℕ}
    (hd : ∀ x, relBd G.ends G.IsOpen x = 0 → #(univ.filter (x · ≠ 0)) < d → x ∈ G.trivialSpace)
    {f : ι → F2} (hfail : P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0) :
    ((d : ℝ) / 4) ^ Real.logb 3 2 ≤ #(univ.filter (f · ≠ 0)) :=
  (rpow_le_card_of_fail hd (h.decodes f) (IsGreedy.notMem hfail)).trans
    (Nat.cast_le.2 (G.card_linkVec_le f))

/-- **There are at most `3 (d/2) ^ log_3 2` faults on which every greedy decoder makes a logical
error**, on every shortest nontrivial cycle of the matching graph. -/
theorem exists_faults_forall_greedy_fail [Nonempty Obs] {d : ℕ} {γ : ℕ → G.Vertex}
    {ε : ℕ → G.Edge} (hc : ShortCycle G.ends G.IsOpen G.trivialSpace d γ ε) :
    ∃ f : ι → F2, (#(univ.filter (f · ≠ 0)) : ℝ) ≤ 3 * ((d : ℝ) / 2) ^ Real.logb 3 2 ∧
      ∀ dec : Decoder P, G.IsGreedy dec → P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0 := by
  classical
  obtain ⟨c, S, hS, hcS, hle⟩ := exists_sparse d hc.pos
  obtain ⟨f, hf, hcard⟩ := G.exists_linkVec_eq (cantorError ε d S)
  refine ⟨f, le_trans ?_ hle, fun dec hdec h0 => ?_⟩
  · have := card_cantorError_le (ε := ε) hS
    exact_mod_cast hcard.trans (by omega)
  · rw [G.mulVec_L_eq_zero_iff, G.linkVec_add, hf] at h0
    exact not_mem_of_decodes hc hS (hf ▸ hdec.decodes f) h0

/-! ### Probabilities -/

theorem exists_lab_of_joins {e : G.Edge} {u v : G.Vertex} (h : Joins G.ends e u v) :
    ∃ μ, G.lab μ = some s(u.val, v.val) := by
  obtain ⟨μ, hμ⟩ := mem_links.1 e.property
  refine ⟨μ, hμ.trans ?_⟩
  rw [← G.mk_ends e]
  rcases h with h | h <;> rw [h]
  exact congrArg some Sym2.eq_swap

theorem card_edgesAt_le [AddCommGroup V] {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps) (u : G.Vertex) :
    #(edgesAt G.ends u) ≤ #steps := by
  classical
  refine (card_le_card fun e he => ?_).trans (card_filter_ends_le hsteps u)
  obtain ⟨v, h | h⟩ := (mem_filter.1 he).2
  · exact mem_filter.2 ⟨mem_univ _, Or.inl (by rw [h])⟩
  · exact mem_filter.2 ⟨mem_univ _, Or.inr (by rw [h])⟩

/-- **The threshold theorem for greedy decoders of a detector error model.** Let the links that
occur be local stochastic with rate `q`, let at most `Δ` links meet at a detector and at most
`Λ r ^ D` vertices be within distance `r ≥ 1` of it, and let every relative cycle that flips an
observable have at least `d ≥ 2` links. With `K = 2 ^ (3 D + 4) Λ Δ` and `K q < 1`, the probability
that the fault set contains an error on which a greedy decoder makes a logical error is at most
`N (K q) ^ ((d/4) ^ log_3 2) / (1 - K q)`, where `N` is the number of vertices. -/
theorem prob_greedy_fail_le {dec : Decoder P} (hdec : G.IsGreedy dec) {d D Δ : ℕ} {Λ : ℝ}
    (hd2 : 2 ≤ d)
    (hd : ∀ x, relBd G.ends G.IsOpen x = 0 → #(univ.filter (x · ≠ 0)) < d → x ∈ G.trivialSpace)
    (hΛ : 1 ≤ Λ) (hΔ : ∀ u, ¬ G.IsOpen u → #(edgesAt G.ends u) ≤ Δ)
    (hball : ∀ u, ¬ G.IsOpen u → ∀ r, 1 ≤ r →
      (#(ball G.ends G.IsOpen u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    {w : Finset ι → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) {q : ℝ}
    (hw : IsLocalStochastic (pushWeight G.edgeLab w) (fun _ => q)) (hq0 : 0 ≤ q)
    (hq : rateConst Λ D Δ * q < 1) :
    eventProb w (fun Φ => ∃ f : ι → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧
        P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0) ≤
      #G.vertices * (rateConst Λ D Δ * q) ^ (((d : ℝ) / 4) ^ Real.logb 3 2) /
        (1 - rateConst Λ D Δ * q) := by
  classical
  have h1 := GreedyMatching.prob_greedy_fail_le hd2 hd hΛ hΔ hball hw hq0 hq
  rw [Fintype.card_coe] at h1
  refine le_trans ?_ h1
  rw [sum_pushWeight, sum_filter_eq_eventProb]
  refine eventProb_mono hw0 fun Φ ⟨f, hf, hfail⟩ =>
    ⟨G.linkVec f, _, fun e he => ?_, hdec.decodes f, IsGreedy.notMem hfail⟩
  obtain ⟨μ, hμ, hne⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 he).2
  exact mem_labelSet.2 ⟨μ, hf μ hne, (mem_filter.1 hμ).2⟩

end MatchingGraph
