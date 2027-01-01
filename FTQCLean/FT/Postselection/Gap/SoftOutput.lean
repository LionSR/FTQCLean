/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.Gap.UnionFind

/-!
# Postselection by the soft output of the union-find decoder

The *soft output* is the length of a shortest relative cycle that is not a stabilizer, where only
the halves of edges count that are not grown. It corresponds to the soft output of Meister, Pattison
and Preskill, arXiv:2405.07433, Definition 9, for equal weights and growth by half-edges. It costs
one search for a shortest path. A run is rejected if the soft output is at most `γ` edges.

For local stochastic faults of rate `p ≤ y² Q`, a run is accepted and fails with probability at most
`C |E| y ^ (d + γ)` (`UnionFind.prob_softAcceptedFails_le`), and it is rejected with probability at
most `C |E| a ^ (-γ) y ^ (d - 1 - γ)` (`UnionFind.prob_softRejects_le`). For `γ = g d` the exponents
in `p` are `(1 + g) d / 2` and `(1 - g) d / 2`, as for minimum-weight matching: **only the constants
are lost.** The cluster gap in whole edges of `FT/Postselection/Gap/UnionFind.lean` gives the
smaller gain `1 + g / 2`.

## The argument

Every edge of the growth forest collects one unit of activity for each of its halves that is grown,
and an error collects no more than that. So in the count of
`FT/Decoding/UnionFind/SharpWitness.lean` every half of an error on the failing cycle that is not
grown saves half an edge, and every half of a further edge that is not grown costs half an edge.

## Instances

* `Toric.toric_softUnionFind_le`: the toric code, `p ≤ 1/2100`.
* `Toric.Spacetime.noisy_softUnionFind_le`: noisy syndromes, `p ≤ 1/12500`.
* `FowlerCircuit.depolarizing_softUnionFind_le`: the circuit of Fowler, `1206.0800v2`, with
  depolarizing noise on every operation, `p ≤ 1/430000`.

Meister, Pattison and Preskill prove such bounds for the repetition code (Theorem 14) and give
numerical results for the surface code.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O]

/-- **The soft output is at most `Γ` half-edges**: some relative cycle that is not a stabilizer has
at most `Γ` halves that are not grown when the growth for the syndrome `σ` and the erasure `ε`
stops. -/
def SmallSoftOutput (S : Submodule F2 (E → F2)) (Γ : ℕ) (σ : V → F2) (ε : Finset E) : Prop :=
  ∃ w, relBd ends O w = 0 ∧ w ∉ S ∧
    ∑ e ∈ univ.filter (w · ≠ 0), ungrownHalves ends O σ ε e ≤ Γ

/-- A run with faults in `Φ` can be **rejected**: for some error `z` and erasure `ε` with faults in
`Φ`, the soft output is at most `γ` edges, that is `2 γ` half-edges. -/
def SoftRejects (S : Submodule F2 (E → F2)) (γ : ℕ) (Φ : Finset E) : Prop :=
  ∃ z ε, faults z ε ⊆ Φ ∧ SmallSoftOutput ends O S (2 * γ) (relBd ends O z) ε

/-- A run with faults in `Φ` can be **accepted and fail**: for some error `z` and erasure `ε` with
faults in `Φ`, the soft output is more than `γ` edges, and for some spanning forest and some run of
the peeling loop the residual error is not a stabilizer. -/
def SoftAcceptedFails (S : Submodule F2 (E → F2)) (γ : ℕ) (Φ : Finset E) : Prop :=
  ∃ z ε, faults z ε ⊆ Φ ∧ ¬ SmallSoftOutput ends O S (2 * γ) (relBd ends O z) ε ∧
    ∃ F₀ σ' C₀, IsForest ends O F₀ ∧ Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀ ∧
      Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀) ∧ z + C₀ ∉ S

variable {ends O} {S : Submodule F2 (E → F2)} {d γ : ℕ}

omit [DecidableEq V] [DecidablePred O] in
/-- Only the edges outside the grown erasure have halves that are not grown. -/
theorem sum_ungrownHalves_sdiff (σ : V → F2) (ε A : Finset E) :
    ∑ e ∈ A \ ufErasure ends O σ ε, ungrownHalves ends O σ ε e =
      ∑ e ∈ A, ungrownHalves ends O σ ε e :=
  sum_subset sdiff_subset fun e he he' => ungrownHalves_eq_zero_iff.2 (by
    by_contra h
    exact he' (mem_sdiff.2 ⟨he, h⟩))

/-- The witness of an accepted failure. -/
theorem softAcceptedFails_witness
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S) (Φ : Finset E)
    (h : SoftAcceptedFails ends O S γ Φ) :
    ∃ T A, (edgeGraph ends O).IsConnectedFinset T ∧ A ⊆ T ∧ A ⊆ Φ ∧ d + γ ≤ 2 * #A ∧
      #(T \ A) ≤ 2 * #A + 1 + 0 := by
  classical
  obtain ⟨z, ε, hsub, hgap, F₀, σ', C₀, hF₀, hs₀, hrun, hfail⟩ := h
  obtain ⟨w, hw, hw0, hwS⟩ : ∃ w ∈ supp (ufErasure ends O (relBd ends O z) ε ∪
      univ.filter (z · ≠ 0)), relBd ends O w = 0 ∧ w ∉ S := by
    by_contra hno
    push Not at hno
    exact hfail (uf_corrects_of hF₀ hs₀ hno hrun)
  obtain ⟨T, hconn, h1, h2⟩ := exists_half_witness_of_cycle (β := 2 * γ + 1) (X := ∅) hd hopen
    (by rwa [union_empty]) hw0 hwS fun w' h0 hS => by
      by_contra hlt
      rw [sdiff_empty, sum_ungrownHalves_sdiff] at hlt
      exact hgap ⟨w', h0, hS, by omega⟩
  rw [sum_empty] at h1 h2
  have h3 := card_inter_faults (z := z) (ε := ε) T
  have h4 := card_sdiff_faults_le (z := z) (ε := ε) T
  exact ⟨T, T ∩ faults z ε, hconn, inter_subset_left, inter_subset_right.trans hsub, by omega,
    by omega⟩

/-- The witness of a rejected run. -/
theorem softRejects_witness
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S) (Φ : Finset E)
    (h : SoftRejects ends O S γ Φ) :
    ∃ T A, (edgeGraph ends O).IsConnectedFinset T ∧ A ⊆ T ∧ A ⊆ Φ ∧ d - 1 - γ ≤ 2 * #A ∧
      #(T \ A) ≤ 2 * #A + 1 + γ := by
  classical
  obtain ⟨z, ε, hsub, w, hw0, hwS, hγ⟩ := h
  obtain ⟨T, hconn, h1, h2⟩ := exists_half_witness_of_cycle (z := z) (ε := ε) (β := 0)
    (X := univ.filter (w · ≠ 0) \ ufErasure ends O (relBd ends O z) ε) hd hopen
    (fun e he => by
      by_contra hwe
      refine he ?_
      by_cases heU : e ∈ ufErasure ends O (relBd ends O z) ε
      · exact mem_union_left _ (mem_union_left _ heU)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hwe⟩, heU⟩))
    hw0 hwS fun _ _ _ => Nat.zero_le _
  rw [sum_ungrownHalves_sdiff] at h1 h2
  have h3 := card_inter_faults (z := z) (ε := ε) T
  have h4 := card_sdiff_faults_le (z := z) (ε := ε) T
  exact ⟨T, T ∩ faults z ε, hconn, inter_subset_left, inter_subset_right.trans hsub, by omega,
    by omega⟩

open Classical in
/-- **Accepted runs of the union-find decoder fail with a larger exponent.** Let at most `D ≥ 1`
edges end at every vertex that is not open, and let the faults (erasures and errors together) be
local stochastic with rate `p ≤ y² Q`. If `(1 + (a + Q / a²) τ) ^ (D - 1) ≤ τ` for some
`0 < a ≤ 1 ≤ τ`, the soft output is more than `γ` and the decoder fails with probability at most
`|E| (a + Q / a²) τ² / a · y ^ (d + γ)`. -/
theorem prob_softAcceptedFails_le {D : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S)
    (hD : ∀ v, ¬ O v → #(univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v) ≤ D)
    {w : Finset E → ℝ} {p Q : ℝ} (h : IsLocalStochastic w (fun _ => p)) {y a τ : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hQ : 0 ≤ Q) (hp : p ≤ y ^ 2 * Q) (ha0 : 0 < a) (ha1 : a ≤ 1) (hτ1 : 1 ≤ τ)
    (hτ : (1 + (a + Q / a ^ 2) * τ) ^ (D - 1) ≤ τ) :
    eventProb w (SoftAcceptedFails ends O S γ) ≤
      (Fintype.card E : ℝ) * ((a + Q / a ^ 2) * τ ^ 2 / a) * y ^ (d + γ) := by
  have h' := prob_le_of_sharp_witness_of_degree (j := 0)
    (softAcceptedFails_witness (γ := γ) hd hopen) hD
    h hy0 hy1 hQ hp ha0 ha1 hτ1 hτ
  simpa using h'

open Classical in
/-- **Few runs of the union-find decoder are rejected**: under the hypotheses of
`prob_softAcceptedFails_le`, the soft output is at most `γ` with probability at most
`|E| (a + Q / a²) τ² / a ^ (γ + 1) · y ^ (d - 1 - γ)`. -/
theorem prob_softRejects_le {D : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S)
    (hD : ∀ v, ¬ O v → #(univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v) ≤ D)
    {w : Finset E → ℝ} {p Q : ℝ} (h : IsLocalStochastic w (fun _ => p)) {y a τ : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hQ : 0 ≤ Q) (hp : p ≤ y ^ 2 * Q) (ha0 : 0 < a) (ha1 : a ≤ 1) (hτ1 : 1 ≤ τ)
    (hτ : (1 + (a + Q / a ^ 2) * τ) ^ (D - 1) ≤ τ) :
    eventProb w (SoftRejects ends O S γ) ≤
      (Fintype.card E : ℝ) * ((a + Q / a ^ 2) * τ ^ 2 / a ^ (γ + 1)) * y ^ (d - 1 - γ) :=
  prob_le_of_sharp_witness_of_degree (softRejects_witness hd hopen) hD h hy0 hy1 hQ hp ha0 ha1
    hτ1 hτ

end UnionFind

/-! ### The toric code -/

namespace Toric

open UnionFind

variable {L : ℕ}

/-- **Postselected union-find on the toric code**, for local stochastic `Z` errors and erasures of
rate `p ≤ 1/2100` and perfect syndromes, with `y = √(2100 p)`. The soft output is more than `γ` and
the residual error is not a stabilizer with probability at most `35 L² y ^ (L + γ)`. The
soft output is at most `γ` with probability at most `35 L² 10 ^ γ y ^ (L - 1 - γ)`. -/
theorem toric_softUnionFind_le (hL : 2 ≤ L) (γ : ℕ) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2100) :
    eventProb w (SoftAcceptedFails toricEnds (fun _ => False) (toricCode L hL).C_Z γ) ≤
        35 * (L : ℝ) ^ 2 * √(p * 2100) ^ (L + γ) ∧
      eventProb w (SoftRejects toricEnds (fun _ => False) (toricCode L hL).C_Z γ) ≤
        35 * (L : ℝ) ^ 2 * 10 ^ γ * √(p * 2100) ^ (L - 1 - γ) := by
  have hy1 : √(p * 2100) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsq : √(p * 2100) ^ 2 = p * 2100 := Real.sq_sqrt (by positivity)
  have h : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  constructor
  · refine (prob_softAcceptedFails_le (O := fun _ => False)
      (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (Or.inl fun _ h => h)
      (fun v _ => card_filter_toricEnds_le v) hw (Real.sqrt_nonneg _) hy1 (Q := 1 / 2100)
      (by norm_num) (by rw [hsq]; linarith) (a := 1 / 10) (by norm_num) (by norm_num)
      (τ := 336 / 100) (by norm_num) (by norm_num)).trans ?_
    rw [card_edge]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    norm_num
    linarith
  · refine (prob_softRejects_le (O := fun _ => False)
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
stochastic data and readout errors of rate `p ≤ 1/12500`, with `y = √(12500 p)`. The soft output is
more than `γ` and the accumulated error is not a `Z` stabilizer with probability at most
`42 T L² y ^ (L + γ)`. The soft output is at most `γ` with probability at most
`42 T L² 19 ^ γ y ^ (L - 1 - γ)`. -/
theorem noisy_softUnionFind_le (hL : 2 ≤ L) (γ : ℕ) {w : Finset (Location L T) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 12500) :
    eventProb w (SoftAcceptedFails locEnds (fun _ => False) (trivialHistories hL T) γ) ≤
        42 * T * (L : ℝ) ^ 2 * √(p * 12500) ^ (L + γ) ∧
      eventProb w (SoftRejects locEnds (fun _ => False) (trivialHistories hL T) γ) ≤
        42 * T * (L : ℝ) ^ 2 * 19 ^ γ * √(p * 12500) ^ (L - 1 - γ) := by
  have hy1 : √(p * 12500) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsq : √(p * 12500) ^ 2 = p * 12500 := Real.sq_sqrt (by positivity)
  have hc : Fintype.card (Location L T) = 3 * T * L ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have h : (0 : ℝ) ≤ T * (L : ℝ) ^ 2 := by positivity
  constructor
  · refine (prob_softAcceptedFails_le (O := fun _ => False)
      (fun x hx h => dataSum_mem_C_Z hL x hx h) (Or.inl fun _ h => h)
      (fun v _ => card_filter_locEnds_le v) hw (Real.sqrt_nonneg _) hy1 (Q := 1 / 12500)
      (by norm_num) (by rw [hsq]; linarith) (a := 55 / 1000) (by norm_num) (by norm_num)
      (τ := 304 / 100) (by norm_num) (by norm_num)).trans ?_
    rw [hc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    norm_num
    linarith
  · refine (prob_softRejects_le (O := fun _ => False)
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

/-- **The soft output of a run** with the syndrome `σ` and the heralded faults `ε` is at most `γ`
links: some set of links that flips the logical operator and no detector has at most `2 γ` halves
that the union-find decoder has not grown. -/
def SmallRunSoftOutput (b : CheckBasis) (m T γ : ℕ) (ε : Finset (circuit b m T).Mech)
    (σ : Det m T → F2) : Prop :=
  SmallSoftOutput (matchingGraph b m T).ends (matchingGraph b m T).IsOpen
    (matchingGraph b m T).trivialSpace (2 * γ) ((matchingGraph b m T).vertexSyndrome σ)
    ((matchingGraph b m T).heralded ε)

/-- **Postselected union-find under circuit-level depolarizing noise.** Every preparation, waiting
qubit, gate and measurement of the printed circuit fails with probability `p ≤ 1/430000` (with
probability `h ≤ p` in the steps with Hadamard gates). Let `d = m + 1` and `y = √(430000 p)`.

* The probability that the fault set contains an error `f` and heralded faults `ε` for which the
  soft output is more than `γ` and the union-find decoder flips the logical operator is at most
  `200 (T + 2) d² y ^ (d + γ)`.
* The probability that it contains an error `f` and heralded faults `ε` for which the soft output is
  at most `γ` is at most `200 (T + 2) d² 43 ^ γ y ^ (d - 1 - γ)`. -/
theorem depolarizing_softUnionFind_le (hm : 1 ≤ m) (γ : ℕ)
    {dec : ErasureDecoder (problem b m T)}
    (hdec : ∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec.decode ε⟩) {p h : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 430000) (hh : 0 ≤ h) (hhp : h ≤ p) :
    eventProb ((circuit b m T).depolWeight (strength p h))
        (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
          ¬ SmallRunSoftOutput b m T γ ε ((problem b m T).H *ᵥ f) ∧
          (problem b m T).L *ᵥ (f + dec.decode ε ((problem b m T).H *ᵥ f)) ≠ 0) ≤
        200 * (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 * √(p * 430000) ^ (m + 1 + γ) ∧
      eventProb ((circuit b m T).depolWeight (strength p h))
        (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
          SmallRunSoftOutput b m T γ ε ((problem b m T).H *ᵥ f)) ≤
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
      (softAcceptedFails_witness (γ := γ) (d := m + 1) mem_trivialSpace hopen) hp0 hp hh hhp
    rw [pow_zero, mul_one] at h1
    refine le_trans ?_ h1
    rw [← sum_filter_eq_eventProb (pushWeight G.edgeLab _), sum_pushWeight,
      sum_filter_eq_eventProb]
    refine eventProb_mono hw.nonneg fun Φ ⟨f, hf, ε, hε, hgap, hfail⟩ => ?_
    obtain ⟨F, σ', hF, hs, hrun⟩ := hdec ε f
    unfold SmallRunSoftOutput at hgap
    rw [← G.relBd_linkVec] at hs hrun hgap
    exact ⟨G.linkVec f, G.heralded ε, MatchingGraph.faults_linkVec_subset hf hε, hgap, F, σ', _,
      hF, hs, hrun, fun hmem => hfail (G.mulVec_L_eq_zero (G.linkVec_add _ _ ▸ hmem))⟩
  · have h1 := depolarizing_witness_le (b := b) (T := T) hm
      (softRejects_witness (γ := γ) (d := m + 1) mem_trivialSpace hopen) hp0 hp hh hhp
    refine le_trans ?_ h1
    rw [← sum_filter_eq_eventProb (pushWeight G.edgeLab _), sum_pushWeight,
      sum_filter_eq_eventProb]
    refine eventProb_mono hw.nonneg fun Φ ⟨f, hf, ε, hε, hgap⟩ => ?_
    unfold SmallRunSoftOutput at hgap
    rw [← G.relBd_linkVec] at hgap
    exact ⟨G.linkVec f, G.heralded ε, MatchingGraph.faults_linkVec_subset hf hε, hgap⟩

end FowlerCircuit
