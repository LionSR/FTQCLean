/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.Gap.Matching

/-!
# Matching with weak spots

The threshold theorem for weighted matching (`FT/Decoding/Matching/WeightedMatching.lean`) needs a
distance `d` between the two boundaries. When a state is injected into a code, the boundaries come
close to each other at the injection point, and a single fault there can cause a logical error. Here
every boundary vertex `a` has its own distance `D a` to the other boundary
(`MatchingGraph.prob_logicalFail_le_sum`):

  `P(fail) ≤ ∑ e ∈ N, rate e + ∑ a ∈ S, κ² K ρ ^ (max (D a) 3 - 1) / (1 - ρ)`,

where `N` contains the links of all connections with at most two links. So the failures of first
order in the rate come from the links of `N` only, and the vertices far from the weak spot
contribute an exponentially small term.
-/

open Finset Matrix

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
  {P : DistProblem Con Obs ι} [AddCommGroup V] [DecidableEq V] (G : MatchingGraph P V)
  {ε : Sym2 V → ℝ}

/-- **The threshold bound with a distance for every boundary vertex.** The walks between the
boundaries that start at `a ∈ S` have at least `D a` links, and the links of those with at most two
links lie in `N`. -/
theorem prob_logicalFail_le_sum {steps : Finset V} (hneg : ∀ x ∈ steps, -x ∈ steps)
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e) (hε1 : ∀ μ e, G.lab μ = some e → ε e < 1)
    (hAB : ∀ v ∈ G.A, v ∉ G.B)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S) {D : V → ℕ}
    (hD : ∀ a ∈ S, ∀ l : List V, (∀ x ∈ l, x ∈ steps) → a + l.sum ∈ G.B → D a ≤ l.length)
    {N : Finset (Sym2 V)} (hN : ∀ a ∈ S, a ∈ G.A → ∀ l : List V, (∀ x ∈ l, x ∈ steps) →
      a + l.sum ∈ G.B → (∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) → l.length ≤ 2 →
      ∀ e ∈ stepEdges a l, e ∈ N)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost ε))
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e)
    {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + 2 * √(ε s(u, u + x)) ≤ K) :
    eventProb w (fun Φ => P.L *ᵥ (F2.indicator Φ +
        dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      ∑ e ∈ N, linkRate G.lab q e +
        ∑ a ∈ S, κ ^ 2 * (K * (ρ ^ (max (D a) 3 - 1) / (1 - ρ))) := by
  classical
  -- a short walk with a fault, or a long walk
  have hcase : ∀ Φ, P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0 →
      ∃ i ∈ N.disjSum S, Sum.elim (fun e Φ => ∃ μ ∈ Φ, G.lab μ = some e)
        (fun a Φ => ∃ k ∈ Icc (max (D a) 3) (Fintype.card ι),
          ∃ l ∈ NBWord.words (negStep hneg) k, G.BiasedWalk ε 0 a (l.map Subtype.val) Φ) i Φ := by
    intro Φ hΦ
    have hb : P.IsBiased (G.linkCost ε) 0 (F2.indicator Φ)
        (dec.decode (P.H *ᵥ F2.indicator Φ)) :=
      { syndrome := hdec.1 _
        wrong := hΦ
        cost_le := fun s hs _ => by
          rw [add_zero]
          exact hdec.2 _ _ (by rw [mulVec_add, hs, add_zero, hdec.1]) }
    obtain ⟨a, ha, ⟨μ, e, hμ, hae⟩, l, hl, hend, -, hl0, hlN, hlk, hnd, hT, C, hCE, hCΦ, hC⟩ :=
      G.exists_biased_path_end hsteps hAB hb
    have haS := hS a ha μ e hμ hae
    by_cases h2 : l.length ≤ 2
    · have hCne : C.Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty.1 hne, sum_empty, mul_zero, add_zero] at hC
        have hneE : (stepEdges a l).toFinset.Nonempty := by
          rw [List.toFinset_nonempty_iff, ne_eq, ← List.length_eq_zero_iff, length_stepEdges]
          omega
        refine absurd hC (not_le.2 (sum_neg (fun e he => ?_) hneE))
        obtain ⟨μ, hμ⟩ := hlk e (List.mem_toFinset.1 he)
        exact Real.log_neg (hε0 μ e hμ) (hε1 μ e hμ)
      obtain ⟨e', he'⟩ := hCne
      exact ⟨.inl e', inl_mem_disjSum.2 (hN a haS ha l hl hend hlk h2 e'
        (List.mem_toFinset.1 (hCE he'))), hCΦ e' he'⟩
    · have hDl := hD a haS l hl hend
      lift l to List steps using hl
      rw [List.length_map] at h2 hDl hlN
      refine ⟨.inr a, inr_mem_disjSum.2 haS, l.length, mem_Icc.2 ⟨by omega, hlN⟩, l,
        NBWord.mem_words.2 ⟨rfl, ?_⟩, ⟨hlk, hnd, hT⟩, C, hCE, hCΦ, hC⟩
      have h1 := isChain_ne_neg_of_nodup hnd
      rw [List.isChain_map] at h1
      exact h1.imp fun x y hxy h => hxy (congrArg Subtype.val h)
  refine (eventProb_le_sum hw.nonneg _ _ hcase (b := Sum.elim (linkRate G.lab q)
    fun a => κ ^ 2 * (K * (ρ ^ (max (D a) 3 - 1) / (1 - ρ)))) fun i hi => ?_).trans_eq
    (sum_disjSum _ _ _)
  rcases i with e | a
  · have h := hw.sum_forall_mem_label_le G.lab {e}
    rw [prod_singleton, sum_filter_eq_eventProb] at h
    simpa using h
  · have hstep : ∀ n ∈ Icc (max (D a) 3) (Fintype.card ι),
        eventProb w (fun Φ => ∃ l ∈ NBWord.words (negStep hneg) n,
          G.BiasedWalk ε 0 a (l.map Subtype.val) Φ) ≤ κ ^ 2 * (K * ρ ^ (n - 1)) := by
      intro n hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (mem_Icc.1 hn).1; omega⟩
      have h := G.prob_exists_biased_word_le (δ := 0) hneg hε0 hw hκ hrate hρ0 hsum hK0 hK a n
      rwa [zero_div, Real.exp_zero, one_mul] at h
    refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) hstep).trans ?_
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) (by positivity)
    calc ∑ n ∈ Icc (max (D a) 3) (Fintype.card ι), ρ ^ (n - 1)
        = ∑ n ∈ Ico (max (D a) 3 - 1) (Fintype.card ι), ρ ^ n := by
          refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
            (intro n hn; simp only [mem_Icc, mem_Ico] at *; omega)
      _ ≤ ρ ^ (max (D a) 3 - 1) / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0.le hρ1

/-- **A walk that fails the decoder**: a walk from `A` to `B` along links, without repetition and
without boundary vertices on the way, on which the links with a fault in `Φ` have at least half of
the cost. -/
structure IsFailingWalk (ε : Sym2 V → ℝ) (Φ : Finset ι) (a : V) (l : List V) : Prop where
  /-- The walk starts on the boundary `A`. -/
  start : a ∈ G.A
  /-- The walk ends on the boundary `B`. -/
  finish : a + l.sum ∈ G.B
  /-- There is no other boundary vertex on the walk. -/
  interior : ∀ e ∈ stepEdges a l, ∀ v ∈ e, v ∈ G.A ∪ G.B → v = a ∨ v = a + l.sum
  /-- The walk has at least one step. -/
  pos : 0 < l.length
  /-- The walk runs along links. -/
  link : ∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e
  /-- No link is repeated. -/
  nodup : (stepEdges a l).Nodup
  /-- The links with a fault have at least half of the cost. -/
  half : ∃ C ⊆ (stepEdges a l).toFinset, (∀ e ∈ C, ∃ μ ∈ Φ, G.lab μ = some e) ∧
    2 * ∑ e ∈ C, Real.log (ε e) ≤ ∑ e ∈ (stepEdges a l).toFinset, Real.log (ε e)

/-- **The threshold bound with a separate treatment of short walks.** Let `Acc` be an event, for
example the acceptance of a run, and let every failing walk with less than `M` steps of a fault set
in `Acc` imply the event `Bad`. The probability that `Acc` holds and the decoder fails is at most
the probability of `Bad` plus the contributions of the walks with at least `M` steps. -/
theorem prob_and_logicalFail_le {steps : Finset V} (hneg : ∀ x ∈ steps, -x ∈ steps)
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e) (hAB : ∀ v ∈ G.A, v ∉ G.B)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S) {D : V → ℕ}
    (hD : ∀ a ∈ S, ∀ l : List V, (∀ x ∈ l, x ∈ steps) → a + l.sum ∈ G.B → D a ≤ l.length)
    {M : ℕ} (hM : 1 ≤ M) {Acc Bad : Finset ι → Prop}
    (hBad : ∀ Φ, Acc Φ → ∀ a ∈ S, ∀ l : List V, (∀ x ∈ l, x ∈ steps) → l.length < M →
      G.IsFailingWalk ε Φ a l → Bad Φ)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost ε))
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e)
    {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + 2 * √(ε s(u, u + x)) ≤ K) :
    eventProb w (fun Φ => Acc Φ ∧ P.L *ᵥ (F2.indicator Φ +
        dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      eventProb w Bad + ∑ a ∈ S, κ ^ 2 * (K * (ρ ^ (max (D a) M - 1) / (1 - ρ))) := by
  classical
  have hcase : ∀ Φ, (Acc Φ ∧ P.L *ᵥ (F2.indicator Φ +
      dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) →
      ∃ i ∈ insertNone S, (fun (i : Option V) Φ => match i with
        | none => Bad Φ
        | some a => ∃ k ∈ Icc (max (D a) M) (Fintype.card ι),
          ∃ l ∈ NBWord.words (negStep hneg) k, G.BiasedWalk ε 0 a (l.map Subtype.val) Φ) i Φ := by
    rintro Φ ⟨hacc, hΦ⟩
    have hb : P.IsBiased (G.linkCost ε) 0 (F2.indicator Φ)
        (dec.decode (P.H *ᵥ F2.indicator Φ)) :=
      { syndrome := hdec.1 _
        wrong := hΦ
        cost_le := fun s hs _ => by
          rw [add_zero]
          exact hdec.2 _ _ (by rw [mulVec_add, hs, add_zero, hdec.1]) }
    obtain ⟨a, ha, ⟨μ, e, hμ, hae⟩, l, hl, hend, hint, hl0, hlN, hlk, hnd, hT, C, hCE, hCΦ, hC⟩ :=
      G.exists_biased_path_end hsteps hAB hb
    have haS := hS a ha μ e hμ hae
    by_cases h2 : l.length < M
    · exact ⟨none, none_mem_insertNone, hBad Φ hacc a haS l hl h2
        ⟨ha, hend, hint, hl0, hlk, hnd, C, hCE, hCΦ, by simpa using hC⟩⟩
    · have hDl := hD a haS l hl hend
      lift l to List steps using hl
      rw [List.length_map] at h2 hDl hlN
      refine ⟨some a, some_mem_insertNone.2 haS, l.length, mem_Icc.2 ⟨by omega, hlN⟩, l,
        NBWord.mem_words.2 ⟨rfl, ?_⟩, ⟨hlk, hnd, hT⟩, C, hCE, hCΦ, hC⟩
      have h1 := isChain_ne_neg_of_nodup hnd
      rw [List.isChain_map] at h1
      exact h1.imp fun x y hxy h => hxy (congrArg Subtype.val h)
  refine (eventProb_le_sum hw.nonneg _ _ hcase (b := fun i => i.elim (eventProb w Bad)
    fun a => κ ^ 2 * (K * (ρ ^ (max (D a) M - 1) / (1 - ρ)))) fun i hi => ?_).trans_eq
    (sum_insertNone _ _)
  rcases i with _ | a
  · exact le_rfl
  · have hstep : ∀ n ∈ Icc (max (D a) M) (Fintype.card ι),
        eventProb w (fun Φ => ∃ l ∈ NBWord.words (negStep hneg) n,
          G.BiasedWalk ε 0 a (l.map Subtype.val) Φ) ≤ κ ^ 2 * (K * ρ ^ (n - 1)) := by
      intro n hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (mem_Icc.1 hn).1; omega⟩
      have h := G.prob_exists_biased_word_le (δ := 0) hneg hε0 hw hκ hrate hρ0 hsum hK0 hK a n
      rwa [zero_div, Real.exp_zero, one_mul] at h
    refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) hstep).trans ?_
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) (by positivity)
    calc ∑ n ∈ Icc (max (D a) M) (Fintype.card ι), ρ ^ (n - 1)
        = ∑ n ∈ Ico (max (D a) M - 1) (Fintype.card ι), ρ ^ n := by
          refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
            (intro n hn; simp only [mem_Icc, mem_Ico] at *; omega)
      _ ≤ ρ ^ (max (D a) M - 1) / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0.le hρ1

end MatchingGraph
