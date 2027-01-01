/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.SharpCircuit
import FTQCLean.FT.Decoding.UnionFind.SharpToric

/-!
# Postselection by the cluster gap for the union-find decoder

After the growth of the clusters, the *cluster gap* of the union-find decoder is the least number of
edges outside the grown erasure on a relative cycle that is not a stabilizer. It is the length of a
shortest path across the lattice in which the grown edges are free, so it costs one search for a
shortest path and no matching. A run is rejected if the cluster gap is at most `γ`.

For local stochastic faults of rate `p ≤ y² Q`, on a graph with one of the constants of
`FT/Decoding/UnionFind/SharpTail.lean`, a run

* is accepted and fails with probability at most `C |E| y ^ (d + ⌊γ / 2⌋)`
  (`UnionFind.prob_acceptedFails_le`);
* is rejected with probability at most `C |E| a ^ (-γ) y ^ (d - 1 - γ)`
  (`UnionFind.prob_rejects_le`), where `a` is a constant of the graph.

So for `γ = g d` the exponent of an accepted failure in `p` is at least `(1 + g / 2) d / 2`, for the
threshold of the decoder without postselection. The probability of a rejection still vanishes
exponentially in `d` if `y ^ (1 - g) < a ^ g`.

## The argument

If the decoder fails and the run is accepted, the failing cycle consists of grown edges and of
errors, and more than `γ` of its errors are not grown. Such an error has lost at most one of its
halves to the growth. This improves the count of `FT/Decoding/UnionFind/SharpWitness.lean` by half
an edge for each of them. If a run is rejected, the at most `γ` edges of a cycle outside the grown
erasure are added to the witness.

## Instances

* `Toric.toric_unionFind_postselected_le`: the toric code, `p ≤ 1/2100`.
* `Toric.Spacetime.noisy_unionFind_postselected_le`: noisy syndromes, `p ≤ 1/12500`.
* `FowlerCircuit.depolarizing_unionFind_postselected_le`: the circuit of Fowler, `1206.0800v2`, with
  depolarizing noise on every operation, `p ≤ 1/430000`.

## Comparison

For matching the exponent of an accepted failure is `(1 + g) d / 2`
(`FT/Postselection/Gap/LDPC.lean`). The soft output of
`FT/Postselection/Gap/SoftOutput.lean`, which counts half-edges, reaches it. Whether the cluster gap
in whole edges does is not decided here.

The cluster gap is a coarse form of the soft output of Meister, Pattison and Preskill,
arXiv:2405.07433, Definition 9: here an edge that is grown by one half counts as a full edge. They
prove the two bounds for postselection for the repetition code and independent bit flips
(Theorem 14), and give numerical results for the surface code. Here the graph is general and the
noise is local stochastic, but the constants are far from the observed ones.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O]

/-- **The cluster gap of the grown erasure `U` is at most `γ`**: some relative cycle that is not a
stabilizer has at most `γ` edges outside `U`. -/
def SmallClusterGap (S : Submodule F2 (E → F2)) (γ : ℕ) (U : Finset E) : Prop :=
  ∃ w, relBd ends O w = 0 ∧ w ∉ S ∧ #(univ.filter (w · ≠ 0) \ U) ≤ γ

/-- A run with faults in `Φ` can be **rejected**: for some error `z` and erasure `ε` with faults in
`Φ`, the cluster gap of the grown erasure is at most `γ`. -/
def Rejects (S : Submodule F2 (E → F2)) (γ : ℕ) (Φ : Finset E) : Prop :=
  ∃ z ε, faults z ε ⊆ Φ ∧ SmallClusterGap ends O S γ (ufErasure ends O (relBd ends O z) ε)

/-- A run with faults in `Φ` can be **accepted and fail**: for some error `z` and erasure `ε` with
faults in `Φ`, the cluster gap of the grown erasure is more than `γ`, and for some spanning forest
and some run of the peeling loop the residual error is not a stabilizer. -/
def AcceptedFails (S : Submodule F2 (E → F2)) (γ : ℕ) (Φ : Finset E) : Prop :=
  ∃ z ε, faults z ε ⊆ Φ ∧ ¬ SmallClusterGap ends O S γ (ufErasure ends O (relBd ends O z) ε) ∧
    ∃ F₀ σ' C₀, IsForest ends O F₀ ∧ Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀ ∧
      Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀) ∧ z + C₀ ∉ S

variable {ends O} {S : Submodule F2 (E → F2)} {d γ : ℕ}

/-- The witness of an accepted failure. -/
theorem acceptedFails_sharp_witness
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S) (Φ : Finset E)
    (h : AcceptedFails ends O S γ Φ) :
    ∃ T A, (edgeGraph ends O).IsConnectedFinset T ∧ A ⊆ T ∧ A ⊆ Φ ∧ d + γ / 2 ≤ 2 * #A ∧
      #(T \ A) ≤ 2 * #A + 1 + 0 := by
  classical
  obtain ⟨z, ε, hsub, hgap, F₀, σ', C₀, hF₀, hs₀, hrun, hfail⟩ := h
  obtain ⟨w, hw, hw0, hwS⟩ : ∃ w ∈ supp (ufErasure ends O (relBd ends O z) ε ∪
      univ.filter (z · ≠ 0)), relBd ends O w = 0 ∧ w ∉ S := by
    by_contra hno
    push Not at hno
    exact hfail (uf_corrects_of hF₀ hs₀ hno hrun)
  obtain ⟨T, hconn, h1, h2⟩ := exists_sharp_witness_of_cycle (β := γ + 1) (X := ∅) hd hopen
    (by rwa [union_empty]) hw0 hwS fun w' h0 hS => by
      by_contra hlt
      rw [sdiff_empty] at hlt
      exact hgap ⟨w', h0, hS, by omega⟩
  simp only [card_empty] at h1 h2
  have h3 := card_inter_faults (z := z) (ε := ε) T
  have h4 := card_sdiff_faults_le (z := z) (ε := ε) T
  exact ⟨T, T ∩ faults z ε, hconn, inter_subset_left, inter_subset_right.trans hsub, by omega,
    by omega⟩

/-- The witness of a rejected run. -/
theorem rejects_sharp_witness
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S) (Φ : Finset E)
    (h : Rejects ends O S γ Φ) :
    ∃ T A, (edgeGraph ends O).IsConnectedFinset T ∧ A ⊆ T ∧ A ⊆ Φ ∧ d - 1 - γ ≤ 2 * #A ∧
      #(T \ A) ≤ 2 * #A + 1 + γ := by
  classical
  obtain ⟨z, ε, hsub, w, hw0, hwS, hγ⟩ := h
  obtain ⟨T, hconn, h1, h2⟩ := exists_sharp_witness_of_cycle (z := z) (ε := ε) (β := 0)
    (X := univ.filter (w · ≠ 0) \ ufErasure ends O (relBd ends O z) ε) hd hopen
    (fun e he => by
      by_contra hwe
      refine he ?_
      by_cases heU : e ∈ ufErasure ends O (relBd ends O z) ε
      · exact mem_union_left _ (mem_union_left _ heU)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hwe⟩, heU⟩))
    hw0 hwS fun _ _ _ => Nat.zero_le _
  have h3 := card_inter_faults (z := z) (ε := ε) T
  have h4 := card_sdiff_faults_le (z := z) (ε := ε) T
  exact ⟨T, T ∩ faults z ε, hconn, inter_subset_left, inter_subset_right.trans hsub, by omega,
    by omega⟩

open Classical in
/-- **Accepted runs of the union-find decoder fail with a larger exponent.** Let at most `D ≥ 1`
edges end at every vertex that is not open, and let the faults (erasures and errors together) be
local stochastic with rate `p ≤ y² Q`. If `(1 + (a + Q / a²) τ) ^ (D - 1) ≤ τ` for some
`0 < a ≤ 1 ≤ τ`, the cluster gap is more than `γ` and the decoder fails with probability at most
`|E| (a + Q / a²) τ² / a · y ^ (d + ⌊γ / 2⌋)`. -/
theorem prob_acceptedFails_le {D : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S)
    (hD : ∀ v, ¬ O v → #(univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v) ≤ D)
    {w : Finset E → ℝ} {p Q : ℝ} (h : IsLocalStochastic w (fun _ => p)) {y a τ : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hQ : 0 ≤ Q) (hp : p ≤ y ^ 2 * Q) (ha0 : 0 < a) (ha1 : a ≤ 1) (hτ1 : 1 ≤ τ)
    (hτ : (1 + (a + Q / a ^ 2) * τ) ^ (D - 1) ≤ τ) :
    eventProb w (AcceptedFails ends O S γ) ≤
      (Fintype.card E : ℝ) * ((a + Q / a ^ 2) * τ ^ 2 / a) * y ^ (d + γ / 2) := by
  have h' := prob_le_of_sharp_witness_of_degree (j := 0)
    (acceptedFails_sharp_witness (γ := γ) hd hopen) hD
    h hy0 hy1 hQ hp ha0 ha1 hτ1 hτ
  simpa using h'

open Classical in
/-- **Few runs of the union-find decoder are rejected**: under the hypotheses of
`prob_acceptedFails_le`, the cluster gap is at most `γ` with probability at most
`|E| (a + Q / a²) τ² / a ^ (γ + 1) · y ^ (d - 1 - γ)`. -/
theorem prob_rejects_le {D : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S)
    (hD : ∀ v, ¬ O v → #(univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v) ≤ D)
    {w : Finset E → ℝ} {p Q : ℝ} (h : IsLocalStochastic w (fun _ => p)) {y a τ : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hQ : 0 ≤ Q) (hp : p ≤ y ^ 2 * Q) (ha0 : 0 < a) (ha1 : a ≤ 1) (hτ1 : 1 ≤ τ)
    (hτ : (1 + (a + Q / a ^ 2) * τ) ^ (D - 1) ≤ τ) :
    eventProb w (Rejects ends O S γ) ≤
      (Fintype.card E : ℝ) * ((a + Q / a ^ 2) * τ ^ 2 / a ^ (γ + 1)) * y ^ (d - 1 - γ) :=
  prob_le_of_sharp_witness_of_degree (rejects_sharp_witness hd hopen) hD h hy0 hy1 hQ hp ha0 ha1
    hτ1 hτ

end UnionFind

/-! ### The toric code -/

namespace Toric

open UnionFind

variable {L : ℕ}

/-- **Postselected union-find on the toric code**, for local stochastic `Z` errors and erasures of
rate `p ≤ 1/2100` and perfect syndromes, with `y = √(2100 p)`. The cluster gap is more than `γ` and
the residual error is not a stabilizer with probability at most `35 L² y ^ (L + ⌊γ / 2⌋)`. The
cluster gap is at most `γ` with probability at most `35 L² 10 ^ γ y ^ (L - 1 - γ)`. -/
theorem toric_unionFind_postselected_le (hL : 2 ≤ L) (γ : ℕ) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2100) :
    eventProb w (AcceptedFails toricEnds (fun _ => False) (toricCode L hL).C_Z γ) ≤
        35 * (L : ℝ) ^ 2 * √(p * 2100) ^ (L + γ / 2) ∧
      eventProb w (Rejects toricEnds (fun _ => False) (toricCode L hL).C_Z γ) ≤
        35 * (L : ℝ) ^ 2 * 10 ^ γ * √(p * 2100) ^ (L - 1 - γ) := by
  have hy1 : √(p * 2100) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsq : √(p * 2100) ^ 2 = p * 2100 := Real.sq_sqrt (by positivity)
  have h : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  constructor
  · refine (prob_acceptedFails_le (O := fun _ => False)
      (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (Or.inl fun _ h => h)
      (fun v _ => card_filter_toricEnds_le v) hw (Real.sqrt_nonneg _) hy1 (Q := 1 / 2100)
      (by norm_num) (by rw [hsq]; linarith) (a := 1 / 10) (by norm_num) (by norm_num)
      (τ := 336 / 100) (by norm_num) (by norm_num)).trans ?_
    rw [card_edge]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    norm_num
    linarith
  · refine (prob_rejects_le (O := fun _ => False)
      (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (Or.inl fun _ h => h)
      (fun v _ => card_filter_toricEnds_le v) hw (Real.sqrt_nonneg _) hy1 (Q := 1 / 2100)
      (by norm_num) (by rw [hsq]; linarith) (a := 1 / 10) (by norm_num) (by norm_num)
      (τ := 336 / 100) (by norm_num) (by norm_num)).trans ?_
    rw [card_edge]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h10 : (1 / 10 : ℝ) ^ (γ + 1) = (10 * 10 ^ γ)⁻¹ := by
      rw [← pow_succ', one_div, inv_pow]
    rw [h10, div_inv_eq_mul]
    have h3 : (0 : ℝ) ≤ 10 ^ γ := by positivity
    have h4 := mul_nonneg h h3
    push_cast
    norm_num
    nlinarith

namespace Spacetime

variable {T : ℕ}

/-- **Postselected union-find with noisy syndromes**: `T` rounds of the toric code with local
stochastic data and readout errors of rate `p ≤ 1/12500`, with `y = √(12500 p)`. The cluster gap is
more than `γ` and the accumulated error is not a `Z` stabilizer with probability at most
`42 T L² y ^ (L + ⌊γ / 2⌋)`. The cluster gap is at most `γ` with probability at most
`42 T L² 19 ^ γ y ^ (L - 1 - γ)`. -/
theorem noisy_unionFind_postselected_le (hL : 2 ≤ L) (γ : ℕ) {w : Finset (Location L T) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 12500) :
    eventProb w (AcceptedFails locEnds (fun _ => False) (trivialHistories hL T) γ) ≤
        42 * T * (L : ℝ) ^ 2 * √(p * 12500) ^ (L + γ / 2) ∧
      eventProb w (Rejects locEnds (fun _ => False) (trivialHistories hL T) γ) ≤
        42 * T * (L : ℝ) ^ 2 * 19 ^ γ * √(p * 12500) ^ (L - 1 - γ) := by
  have hy1 : √(p * 12500) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsq : √(p * 12500) ^ 2 = p * 12500 := Real.sq_sqrt (by positivity)
  have hc : Fintype.card (Location L T) = 3 * T * L ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have h : (0 : ℝ) ≤ T * (L : ℝ) ^ 2 := by positivity
  constructor
  · refine (prob_acceptedFails_le (O := fun _ => False)
      (fun x hx h => dataSum_mem_C_Z hL x hx h) (Or.inl fun _ h => h)
      (fun v _ => card_filter_locEnds_le v) hw (Real.sqrt_nonneg _) hy1 (Q := 1 / 12500)
      (by norm_num) (by rw [hsq]; linarith) (a := 55 / 1000) (by norm_num) (by norm_num)
      (τ := 304 / 100) (by norm_num) (by norm_num)).trans ?_
    rw [hc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    norm_num
    linarith
  · refine (prob_rejects_le (O := fun _ => False)
      (fun x hx h => dataSum_mem_C_Z hL x hx h) (Or.inl fun _ h => h)
      (fun v _ => card_filter_locEnds_le v) hw (Real.sqrt_nonneg _) hy1 (Q := 1 / 12500)
      (by norm_num) (by rw [hsq]; linarith) (a := 55 / 1000) (by norm_num) (by norm_num)
      (τ := 304 / 100) (by norm_num) (by norm_num)).trans ?_
    rw [hc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : ((55 / 1000 : ℝ) ^ (γ + 1))⁻¹ ≤ 1000 / 55 * 19 ^ γ := by
      rw [← inv_pow, pow_succ', inv_div]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) γ)
        (by norm_num)
    have h3 : (0 : ℝ) ≤ 19 ^ γ := by positivity
    have h4 := mul_nonneg h h3
    rw [div_eq_mul_inv _ ((55 / 1000 : ℝ) ^ (γ + 1))]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num))
      (Nat.cast_nonneg _)).trans ?_
    push_cast
    norm_num
    nlinarith

end Spacetime

end Toric

/-! ### Circuit-level noise -/

namespace FowlerCircuit

open Matrix QuantumCircuit UnionFind

variable {m T : ℕ} {b : CheckBasis}

/-- **The cluster gap of a run** with the syndrome `σ` and the heralded faults `ε` is at most `γ`:
some set of links that flips the logical operator and no detector has at most `γ` links outside the
erasure that the union-find decoder has grown. -/
def SmallRunGap (b : CheckBasis) (m T γ : ℕ) (ε : Finset (circuit b m T).Mech)
    (σ : Det m T → F2) : Prop :=
  SmallClusterGap (matchingGraph b m T).ends (matchingGraph b m T).IsOpen
    (matchingGraph b m T).trivialSpace γ (ufErasure (matchingGraph b m T).ends
      (matchingGraph b m T).IsOpen ((matchingGraph b m T).vertexSyndrome σ)
      ((matchingGraph b m T).heralded ε))

/-- **Postselected union-find under circuit-level depolarizing noise.** Every preparation, waiting
qubit, gate and measurement of the printed circuit fails with probability `p ≤ 1/430000` (with
probability `h ≤ p` in the steps with Hadamard gates). Let `d = m + 1` and `y = √(430000 p)`.

* The probability that the fault set contains an error `f` and heralded faults `ε` for which the
  cluster gap is more than `γ` and the union-find decoder flips the logical operator is at most
  `200 (T + 2) d² y ^ (d + ⌊γ / 2⌋)`.
* The probability that it contains an error `f` and heralded faults `ε` for which the cluster gap is
  at most `γ` is at most `200 (T + 2) d² 43 ^ γ y ^ (d - 1 - γ)`. -/
theorem depolarizing_unionFind_postselected_le (hm : 1 ≤ m) (γ : ℕ)
    {dec : ErasureDecoder (problem b m T)}
    (hdec : ∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec.decode ε⟩) {p h : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 430000) (hh : 0 ≤ h) (hhp : h ≤ p) :
    eventProb ((circuit b m T).depolWeight (strength p h))
        (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
          ¬ SmallRunGap b m T γ ε ((problem b m T).H *ᵥ f) ∧
          (problem b m T).L *ᵥ (f + dec.decode ε ((problem b m T).H *ᵥ f)) ≠ 0) ≤
        200 * (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 * √(p * 430000) ^ (m + 1 + γ / 2) ∧
      eventProb ((circuit b m T).depolWeight (strength p h))
        (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
          SmallRunGap b m T γ ε ((problem b m T).H *ᵥ f)) ≤
        200 * (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 * 43 ^ γ * √(p * 430000) ^ (m - γ) := by
  classical
  set G := matchingGraph b m T
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp0 hh) fun n => by
    unfold strength; split_ifs <;> linarith
  have hopen : (∀ v, ¬ G.IsOpen v) ∨ ∀ w, relBd G.ends G.IsOpen w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc G.ends e v → ¬ G.IsOpen v) → w ∈ G.trivialSpace :=
    Or.inr fun x _ hx => MatchingGraph.mem_trivialSpace_of_avoids hx
  constructor
  · have h1 := depolarizing_witness_le (b := b) (T := T) hm
      (acceptedFails_sharp_witness (γ := γ) (d := m + 1) mem_trivialSpace hopen) hp0 hp hh hhp
    rw [pow_zero, mul_one] at h1
    refine le_trans ?_ h1
    rw [← sum_filter_eq_eventProb (pushWeight G.edgeLab _), sum_pushWeight,
      sum_filter_eq_eventProb]
    refine eventProb_mono hw.nonneg fun Φ ⟨f, hf, ε, hε, hgap, hfail⟩ => ?_
    obtain ⟨F, σ', hF, hs, hrun⟩ := hdec ε f
    unfold SmallRunGap at hgap
    rw [← G.relBd_linkVec] at hs hrun hgap
    exact ⟨G.linkVec f, G.heralded ε, MatchingGraph.faults_linkVec_subset hf hε, hgap, F, σ', _,
      hF, hs, hrun, fun hmem => hfail (G.mulVec_L_eq_zero (G.linkVec_add _ _ ▸ hmem))⟩
  · have h1 := depolarizing_witness_le (b := b) (T := T) hm
      (rejects_sharp_witness (γ := γ) (d := m + 1) mem_trivialSpace hopen) hp0 hp hh hhp
    refine le_trans ?_ h1
    rw [← sum_filter_eq_eventProb (pushWeight G.edgeLab _), sum_pushWeight,
      sum_filter_eq_eventProb]
    refine eventProb_mono hw.nonneg fun Φ ⟨f, hf, ε, hε, hgap⟩ => ?_
    unfold SmallRunGap at hgap
    rw [← G.relBd_linkVec] at hgap
    exact ⟨G.linkVec f, G.heralded ε, MatchingGraph.faults_linkVec_subset hf hε, hgap⟩

end FowlerCircuit
