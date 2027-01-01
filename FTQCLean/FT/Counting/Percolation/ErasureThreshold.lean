/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.DKLP
import FTQCLean.FT.Counting.Toric.SpacetimeDKLP

/-!
# Erasure thresholds of the toric code from certified cycle counts

An erasure of the toric code can be decoded correctly unless the erased edges carry a closed chain
that is not a stabilizer: a correction inside the erasure with the right syndrome differs from the
error by a closed chain inside the erasure (Stace, Barrett and Doherty, arXiv:0904.3556, relate the
threshold to bond percolation, where it is exactly `1/2`). Such a chain contains a nontrivial
simple cycle (`Toric.exists_nontrivial_cycle`), and the cycles of length `s` number at most
`4096 L² λ ^ s`, `λ = 2.7757`. So for erasures with local stochastic rate `p` the probability of a
closed nontrivial erased chain is at most `4096 L² (λ p) ^ L / (1 - λ p)`: the threshold is at least
`1/λ = 0.3602...` (`Toric.prob_erasedCycle_le`). With erased data and readout faults over `T`
rounds it is at least `1/λ₃ = 0.2055...`, `λ₃ = 4.8646`
(`Toric.Spacetime.prob_erasedWitness_le`).

These are lower bounds. The exact value `1/2` for perfect syndromes needs the percolation theorems
of Harris and Kesten, which are not proved here.

## Main statements

* `Toric.residual_mem_of_noCycle`: without a nontrivial erased closed chain, every correction inside
  the erasure with the right syndrome succeeds.
* `Toric.prob_erasedCycle_le`, `Toric.prob_erasedCycle_le_of_le` (`p ≤ 0.36`).
* `Toric.Spacetime.prob_erasedWitness_le`, `Toric.Spacetime.prob_erasedWitness_le_of_le`
  (`p ≤ 0.2055`).
-/

open Finset

namespace Toric

variable {L : ℕ}

/-- The erasure `ε` carries a closed chain that is not a `Z` stabilizer. -/
def ErasedCycle (hL : 2 ≤ L) (ε : Finset (Edge L)) : Prop :=
  ∃ z : Edge L → F2, (∀ e, z e ≠ 0 → e ∈ ε) ∧ boundary z = 0 ∧ z ∉ (toricCode L hL).C_Z

/-- **Erasure decoding succeeds unless the erasure carries a nontrivial closed chain**: if the error
`z` and the correction `c` lie in the erasure and have the same syndrome, their sum is a
stabilizer. -/
theorem residual_mem_of_noCycle (hL : 2 ≤ L) {ε : Finset (Edge L)} (h : ¬ ErasedCycle hL ε)
    {z c : Edge L → F2} (hz : ∀ e, z e ≠ 0 → e ∈ ε) (hc : ∀ e, c e ≠ 0 → e ∈ ε)
    (hsyn : boundary c = boundary z) : z + c ∈ (toricCode L hL).C_Z := by
  by_contra hno
  refine h ⟨z + c, fun e he => ?_, by rw [map_add, hsyn]; exact F2.vec_add_self _, hno⟩
  by_contra hne
  have h1 : z e = 0 := by by_contra h1; exact hne (hz e h1)
  have h2 : c e = 0 := by by_contra h2; exact hne (hc e h2)
  simp [h1, h2] at he

theorem exists_cycle_of_erasedCycle (hL : 2 ≤ L) {ε : Finset (Edge L)} (h : ErasedCycle hL ε) :
    ∃ C ∈ cycleFamily hL, C ⊆ ε := by
  obtain ⟨z, hz, hb, hnt⟩ := h
  obtain ⟨x, c, hC, hv⟩ := exists_nontrivial_cycle hL hb hnt
  refine ⟨_, mem_cycleFamily_of hL
    ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun e _ => mem_univ e⟩ hv,
    fun e he => hz e (F2.mem_support.1
      (hC.2.2.2.2 e (List.mem_toFinset.1 he)))⟩

open Classical in
/-- **Erasure threshold of the toric code with a certified growth constant.** For erasures with
local stochastic rate `p` and `λ p < 1`, `λ = 2.7757`, the erasure carries a closed chain that
is not a `Z` stabilizer with probability at most `4096 L² (λ p) ^ L / (1 - λ p)`. -/
theorem prob_erasedCycle_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hr : lam * p < 1) :
    ∑ ε with ErasedCycle hL ε, w ε ≤ 4096 * L ^ 2 * (lam * p) ^ L / (1 - lam * p) := by
  calc _ ≤ ∑ ε with ∃ C ∈ cycleFamily hL, C ⊆ ε, w ε :=
        sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ε _ hε =>
          exists_cycle_of_erasedCycle hL hε) fun ε _ _ => h.nonneg ε
    _ ≤ ∑ C ∈ cycleFamily hL, ∑ ε with C ⊆ ε, w ε := sum_filter_exists_le _ _ w h.nonneg
    _ ≤ _ := BadFamily.sum_cluster_le_geom _ hp0 (by positivity) (by unfold lam; norm_num) hr
        (fun C _ => (h.sum_superset_le C).trans_eq (by simp))
        (fun s _ => card_cycleFamily_le hL s) fun C hC => le_card_of_mem_cycleFamily hL hC

open Classical in
/-- **The erasure threshold `p ≤ 0.36`.** -/
theorem prob_erasedCycle_le_of_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hp : p ≤ 36 / 100) :
    ∑ ε with ErasedCycle hL ε, w ε ≤ 4096 * L ^ 2 * (lam * p) ^ L / (1 - lam * p) :=
  prob_erasedCycle_le hL h hp0 (by unfold lam; nlinarith)

end Toric

namespace Toric.Spacetime

variable {L T : ℕ}

/-- A closed fault set with nonzero winding contains the fault set of a witness cycle. -/
theorem exists_witness_sub (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L) {S : Finset (Location L T)}
    (closed : chainBoundary (ofSet S) = 0) (logical : winding cut (project (ofSet S)) ≠ 0) :
    ∃ x w, IsWitness hL hT cut x w ∧ cycSet hL hT x w ⊆ S := by
  have hz : StepGraph.bd (G3 hL hT) (F2.indicator (S.map embE)) = 0 :=
    (bd_eq_zero_iff hL hT S).2 closed
  have hK : F2.indicator (S.map embE) ∉ LinearMap.ker (windZ (T := T) cut) := by
    rw [LinearMap.mem_ker, windZ_indicator]
    exact logical
  obtain ⟨x, w, hC, hvK⟩ := StepGraph.exists_nontrivial_cycle hz hK
  change (G3 hL hT).IsCycleIn (F2.support (F2.indicator (S.map embE))) x w at hC
  rw [F2.support_indicator] at hC
  have hreal : ∀ e ∈ (G3 hL hT).edges x w, ∃ i, emb i = e := fun e he => by
    obtain ⟨i, -, hi⟩ := mem_map.1 (hC.2.2.2.2 e he)
    exact ⟨i, hi⟩
  have hC' : (G3 hL hT).IsCycleIn univ x w :=
    ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun e _ => mem_univ e⟩
  have hsub : cycSet hL hT x w ⊆ S := fun i hi => by
    simp only [cycSet, mem_filter, mem_univ, true_and] at hi
    obtain ⟨j, hj, hji⟩ := mem_map.1 (hC.2.2.2.2 _ hi)
    rwa [← emb_injective hji]
  have hvec := vec_eq_cycSet hL hT hC' hreal
  have hclosed : chainBoundary (ofSet (cycSet hL hT x w)) = 0 := by
    rw [← bd_eq_zero_iff hL hT, ← hvec]
    exact StepGraph.bd_vec_edges hC.2.1
  have hwind : winding cut (project (ofSet (cycSet hL hT x w))) ≠ 0 := by
    rw [← windZ_indicator, ← hvec]
    exact hvK
  exact ⟨x, w, ⟨hC', hreal, hclosed, hwind⟩, hsub⟩

/-- The erased locations carry a closed fault set that flips the logical operator at the cut. -/
def ErasedWitness (cut : Site L) (ε : Finset (Location L T)) : Prop :=
  ∃ S ⊆ ε, chainBoundary (ofSet S) = 0 ∧ winding cut (project (ofSet S)) ≠ 0

open Classical in
/-- **Erasure threshold with noisy syndromes and a certified growth constant.** For erasures of
data and readout locations with local stochastic rate `p` and `λ₃ p < 1`, `λ₃ = 4.8646`, the erasure
carries a closed fault set with nonzero winding with probability at most
`1128 (T + 1) L² (λ₃ p) ^ L / (1 - λ₃ p)`. -/
theorem prob_erasedWitness_le (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L)
    {w : Finset (Location L T) → ℝ} {p : ℝ} (h : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p)
    (hr : lam3 * p < 1) :
    ∑ ε with ErasedWitness cut ε, w ε ≤
      1128 * (T + 1) * L ^ 2 * (lam3 * p) ^ L / (1 - lam3 * p) := by
  calc _ ≤ ∑ ε with ∃ C ∈ witnessFamily hL hT cut, C ⊆ ε, w ε := by
        refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ε _ hε => ?_)
          fun ε _ _ => h.nonneg ε
        obtain ⟨S, hS, closed, logical⟩ := hε
        obtain ⟨x, c, hW, hsub⟩ := exists_witness_sub hL hT cut closed logical
        exact ⟨_, mem_witnessFamily hL hT cut hW, hsub.trans hS⟩
    _ ≤ ∑ C ∈ witnessFamily hL hT cut, ∑ ε with C ⊆ ε, w ε :=
        sum_filter_exists_le _ _ w h.nonneg
    _ ≤ _ := BadFamily.sum_cluster_le_geom _ hp0 (by positivity) (by unfold lam3; norm_num) hr
        (fun C _ => (h.sum_superset_le C).trans_eq (by simp))
        (fun s _ => card_witnessFamily_le hL hT cut s)
        fun C hC => le_card_of_mem_witnessFamily hL hT cut hC

open Classical in
/-- **The erasure threshold `p ≤ 0.2055` with noisy syndromes.** -/
theorem prob_erasedWitness_le_of_le (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L)
    {w : Finset (Location L T) → ℝ} {p : ℝ} (h : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p)
    (hp : p ≤ 2055 / 10000) :
    ∑ ε with ErasedWitness cut ε, w ε ≤
      1128 * (T + 1) * L ^ 2 * (lam3 * p) ^ L / (1 - lam3 * p) :=
  prob_erasedWitness_le hL hT cut h hp0 (by unfold lam3; nlinarith)

end Toric.Spacetime
