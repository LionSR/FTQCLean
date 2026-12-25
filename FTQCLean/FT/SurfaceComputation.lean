/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SurfaceSeamThreshold
import FTQCLean.FT.Counting.ToricCircuitThreshold

/-!
# Surface-code gadgets in one fault model

§17.3.5 asserts that "the family of surface codes has a threshold error rate below which
arbitrarily long quantum computations are possible, just as in theorem 10.4". This file sets up
the common fault model in which a whole surface-code computation is analysed, and certifies the
individual gadgets in it. `FTQCLean.FT.SurfaceFactory` builds the magic-state factories and
proves the threshold theorem.

## The fault model

A run of the computation is an outcome `ω` of a finite sample space `Ω` with probability weight
`μ`; `path ω : Finset Loc` is the set of faulty physical locations of the run, `Loc` being the
spacetime locations of the *whole* computation (all patches, all rounds, all factories). The only
assumption on the noise is that the law of `path` (`pathLaw path μ`) is local stochastic with rates
`ρ` (`IsLocalStochastic`, Gottesman Definition 14.1): faults may be correlated in any way that
keeps `Prob(S ⊆ path) ≤ ∏ l ∈ S, ρ l`. Pauli labels, measurement flips and everything else about a
run may be arbitrary functions of `ω`.

## Witnessed events

An event `E : Ω → Prop` is *witnessed in the region `R` with weight `b`*
(`SurfaceComputation.Witnessed`) if there is a family `F` of sets of locations inside `R` (a bad
family, `BadFamily`) such that every run in `E` has some member of `F` entirely faulty, and the
weight enumerator `∑ f ∈ F, ∏ l ∈ f, ρ l` is at most `b`. Then `Prob(E) ≤ b`
(`Witnessed.prob_le`). Witnessed events form a calculus:

* `Witnessed.or`, `Witnessed.biUnion`: unions add weights (no disjointness needed);
* `Witnessed.and`, `Witnessed.biInter`: intersections of events witnessed in *disjoint* regions
  multiply weights;
* `Witnessed.atLeast`: "at least `k` of `n` events witnessed in disjoint regions with weight `b`"
  has weight `n.choose k * b ^ k`.

These are the only probabilistic facts the threshold proof uses; the product rule is what makes
the doubly exponential suppression of magic-state distillation survive correlated noise.

## Certified gadgets

A gadget is certified when its failure event is witnessed in its own region. The certificates:

* **Imported from the library** (the failure event is the one of an existing threshold theorem,
  and the cluster witness is the library's):
  - `witnessed_aftModel`, `witnessed_surfaceMemory`: idle memory rounds of a planar surface-code
    patch (`AFT.surfaceCodeAFTModel`, phenomenological, `Δ = 52`, distance `m + 1`), and any
    spacetime decoding problem packaged as an `AFT.AFTModel`, decoded by any cluster-halving
    (e.g. minimum-weight) decoder;
  - `witnessed_mergeZZ`: the `Z̄ Z̄` lattice-surgery merge with `T + 1` noisy rounds
    (`mergeZZFails`, i.e. `LatticeSurgery.Seam.Time.Detector.Bad`, `Δ = 10`, distance
    `min (m + 1) (T + 1)`);
  - `witnessed_toricMemory`: circuit-level toric-code memory with the reference minimum-cost
    estimate (`Toric.Extraction.CircuitLogicalFailure`, `Δ = 115200`, distance `L`).
* **Unconditional**: `Witnessed.ofAnyFault`, a gadget (such as the non-fault-tolerant encoding of
  a small magic patch) that fails only if one of its locations is faulty, with weight
  `∑ l ∈ R, ρ l`.
* **Assumed cluster witness**: `Witnessed.ofCluster` certifies any gadget whose failure is known
  to force a connected half-faulty cluster of size at least `d` in a graph of degree `≤ Δ` on its
  locations; `ofCluster` takes this as an explicit hypothesis. This file proves it for the three
  gadgets above. Later files prove it for the `X̄ X̄` (rough) merge
  (`SurfaceComputation.witnessed_mergeXX` in `FTQCLean.FT.SurfaceRoughWitness`) and, as statements
  about decoding problems, for the `Z` frame of a smooth split and the stages of the patch
  rotation of Fig. 17.24 (`witnessed_split`, `witnessed_xStage`, `witnessed_zStage` in
  `FTQCLean.FT.SurfaceSplitWitness`).

All certificates have the form `clusterBound V Δ d p = V / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
`clusterBound_le_uniform` bounds all of them, for patches of distance `d`, by one uniform function
`uniformBound c Δ p d = c d³ / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`
(`witnessed_mergeZZ_uniform`, `witnessed_surfaceMemory_uniform` for distance-`d` merges and idle
rounds; `Witnessed.composite` for gadgets made of several sub-gadgets), and
`exists_distance_le_log` chooses `d = O(log (1 / η))` with `uniformBound ≤ η`. Since
`(2 e Δ √p)^d ≤ ((2 e Δ)² p)^⌊d/2⌋` (`rate_pow_le`) these are the bounds `C (c p)^{d/2}` of the
text.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.5 ("Threshold with Surface Codes"), with §17.2.3, §17.3.3 and Definition 14.1.
-/

open Finset

namespace SurfaceComputation

/-! ### The law of the fault path -/

section Law

variable {Loc : Type*} [DecidableEq Loc] {Ω : Type*} [Fintype Ω]

/-- The law of the faulty-location set of a run: the probability that the fault path is exactly
`S`. -/
noncomputable def pathLaw (path : Ω → Finset Loc) (μ : Ω → ℝ) (S : Finset Loc) : ℝ :=
  ∑ ω with path ω = S, μ ω

theorem sum_pathLaw_filter [Fintype Loc] (path : Ω → Finset Loc) (μ : Ω → ℝ)
    (P : Finset Loc → Prop) [DecidablePred P] :
    ∑ S with P S, pathLaw path μ S = ∑ ω with P (path ω), μ ω := by
  classical
  unfold pathLaw
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp

end Law

/-! ### Witnessed events -/

section Witness

variable {Loc : Type*} {Ω : Type*}

/-- **A witnessed event.** The event `E` is witnessed in the region `R` with weight `b` if some
bad family `F` of location sets inside `R` covers `E` (every run in `E` has a member of `F`
entirely faulty) and has weight enumerator `∑ f ∈ F, ∏ l ∈ f, ρ l ≤ b`. -/
def Witnessed (path : Ω → Finset Loc) (ρ : Loc → ℝ) (R : Finset Loc) (E : Ω → Prop) (b : ℝ) :
    Prop :=
  ∃ F : BadFamily Loc, (∀ f ∈ F, f ⊆ R) ∧ (∀ ω, E ω → ∃ f ∈ F, f ⊆ path ω) ∧
    F.enumerator ρ ≤ b

variable {path : Ω → Finset Loc} {ρ : Loc → ℝ}

namespace Witnessed

theorem mono {R R' : Finset Loc} {E E' : Ω → Prop} {b b' : ℝ} (h : Witnessed path ρ R E b)
    (hR : R ⊆ R') (hE : ∀ ω, E' ω → E ω) (hb : b ≤ b') : Witnessed path ρ R' E' b' := by
  obtain ⟨F, hF, hw, he⟩ := h
  exact ⟨F, fun f hf => (hF f hf).trans hR, fun ω hω => hw ω (hE ω hω), he.trans hb⟩

/-- Weights of witnessed events are nonnegative. -/
theorem nonneg (hρ : ∀ l, 0 ≤ ρ l) {R : Finset Loc} {E : Ω → Prop} {b : ℝ}
    (h : Witnessed path ρ R E b) : 0 ≤ b := by
  obtain ⟨F, -, -, he⟩ := h
  exact (BadFamily.enumerator_nonneg F hρ).trans he

/-- The impossible event has weight `0`. -/
theorem bot (R : Finset Loc) : Witnessed path ρ R (fun _ => False) 0 :=
  ⟨∅, by simp, by simp, by simp⟩

/-- The sure event has weight `1`, witnessed by the empty set of locations. -/
theorem top (R : Finset Loc) : Witnessed path ρ R (fun _ => True) 1 :=
  ⟨{∅}, by simp, fun ω _ => ⟨∅, mem_singleton_self _, empty_subset _⟩, by
    simp [BadFamily.enumerator]⟩

/-- **Union rule.** Weights of a union add; the regions need not be disjoint. -/
theorem or [DecidableEq Loc] (hρ : ∀ l, 0 ≤ ρ l) {R₁ R₂ : Finset Loc} {E₁ E₂ : Ω → Prop} {b₁ b₂ : ℝ}
    (h₁ : Witnessed path ρ R₁ E₁ b₁) (h₂ : Witnessed path ρ R₂ E₂ b₂) :
    Witnessed path ρ (R₁ ∪ R₂) (fun ω => E₁ ω ∨ E₂ ω) (b₁ + b₂) := by
  obtain ⟨F₁, hF₁, hw₁, he₁⟩ := h₁
  obtain ⟨F₂, hF₂, hw₂, he₂⟩ := h₂
  refine ⟨F₁ ∪ F₂, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · rcases mem_union.mp hf with hf | hf
    · exact (hF₁ f hf).trans subset_union_left
    · exact (hF₂ f hf).trans subset_union_right
  · rcases hω with hω | hω
    · obtain ⟨f, hf, hfp⟩ := hw₁ ω hω
      exact ⟨f, mem_union_left _ hf, hfp⟩
    · obtain ⟨f, hf, hfp⟩ := hw₂ ω hω
      exact ⟨f, mem_union_right _ hf, hfp⟩
  · have h := sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := fun f => ∏ l ∈ f, ρ l)
    have hi : 0 ≤ ∑ f ∈ F₁ ∩ F₂, ∏ l ∈ f, ρ l :=
      sum_nonneg fun f _ => prod_nonneg fun l _ => hρ l
    change ∑ f ∈ F₁ ∪ F₂, ∏ l ∈ f, ρ l ≤ b₁ + b₂
    have e₁ : ∑ f ∈ F₁, ∏ l ∈ f, ρ l ≤ b₁ := he₁
    have e₂ : ∑ f ∈ F₂, ∏ l ∈ f, ρ l ≤ b₂ := he₂
    linarith

/-- **Finite union rule.** -/
theorem biUnion [DecidableEq Loc] (hρ : ∀ l, 0 ≤ ρ l) {ι : Type*} (s : Finset ι)
    {R : ι → Finset Loc} {E : ι → Ω → Prop} {b : ι → ℝ}
    (h : ∀ i ∈ s, Witnessed path ρ (R i) (E i) (b i)) :
    Witnessed path ρ (s.biUnion R) (fun ω => ∃ i ∈ s, E i ω) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (bot ∅).mono (by simp) (by simp) (by simp)
  | insert a s ha ih =>
    have hs := ih fun i hi => h i (mem_insert_of_mem hi)
    refine ((h a (mem_insert_self a s)).or hρ hs).mono (by rw [biUnion_insert]) ?_
      (by rw [sum_insert ha])
    rintro ω ⟨i, hi, hE⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact Or.inl hE
    · exact Or.inr ⟨i, hi, hE⟩

/-- **Product rule.** Events witnessed in disjoint regions: the weight of the intersection is
the product of the weights. -/
theorem and [DecidableEq Loc] (hρ : ∀ l, 0 ≤ ρ l) {R₁ R₂ : Finset Loc} (hd : Disjoint R₁ R₂)
    {E₁ E₂ : Ω → Prop} {b₁ b₂ : ℝ} (h₁ : Witnessed path ρ R₁ E₁ b₁)
    (h₂ : Witnessed path ρ R₂ E₂ b₂) :
    Witnessed path ρ (R₁ ∪ R₂) (fun ω => E₁ ω ∧ E₂ ω) (b₁ * b₂) := by
  obtain ⟨F₁, hF₁, hw₁, he₁⟩ := h₁
  obtain ⟨F₂, hF₂, hw₂, he₂⟩ := h₂
  refine ⟨(F₁ ×ˢ F₂).image fun x => x.1 ∪ x.2, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
    exact union_subset_union (hF₁ _ hx₁) (hF₂ _ hx₂)
  · obtain ⟨f₁, hf₁, hp₁⟩ := hw₁ ω hω.1
    obtain ⟨f₂, hf₂, hp₂⟩ := hw₂ ω hω.2
    exact ⟨f₁ ∪ f₂, mem_image.mpr ⟨(f₁, f₂), mem_product.mpr ⟨hf₁, hf₂⟩, rfl⟩,
      union_subset hp₁ hp₂⟩
  · have hn₁ : 0 ≤ F₁.enumerator ρ := BadFamily.enumerator_nonneg F₁ hρ
    have hn₂ : 0 ≤ F₂.enumerator ρ := BadFamily.enumerator_nonneg F₂ hρ
    calc BadFamily.enumerator ((F₁ ×ˢ F₂).image fun x => x.1 ∪ x.2) ρ
        ≤ ∑ x ∈ F₁ ×ˢ F₂, ∏ l ∈ x.1 ∪ x.2, ρ l :=
          sum_image_le_of_nonneg fun _ _ => prod_nonneg fun l _ => hρ l
      _ = ∑ x ∈ F₁ ×ˢ F₂, (∏ l ∈ x.1, ρ l) * ∏ l ∈ x.2, ρ l := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
          exact prod_union (hd.mono (hF₁ _ hx₁) (hF₂ _ hx₂))
      _ = F₁.enumerator ρ * F₂.enumerator ρ := by
          rw [sum_product, BadFamily.enumerator, BadFamily.enumerator, sum_mul_sum]
      _ ≤ b₁ * b₂ := mul_le_mul he₁ he₂ hn₂ (hn₁.trans he₁)

/-- **Finite product rule.** Events witnessed in pairwise disjoint regions. -/
theorem biInter [DecidableEq Loc] (hρ : ∀ l, 0 ≤ ρ l) {ι : Type*} (s : Finset ι)
    {R : ι → Finset Loc} {E : ι → Ω → Prop} {b : ι → ℝ}
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j))
    (h : ∀ i ∈ s, Witnessed path ρ (R i) (E i) (b i)) :
    Witnessed path ρ (s.biUnion R) (fun ω => ∀ i ∈ s, E i ω) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (top ∅).mono (by simp) (by simp) (by simp)
  | insert a s ha ih =>
    have hs := ih (fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      fun i hi => h i (mem_insert_of_mem hi)
    have hdis : Disjoint (R a) (s.biUnion R) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd a (mem_insert_self a s) j (mem_insert_of_mem hj) fun e => ha (e ▸ hj)
    refine ((h a (mem_insert_self a s)).and hρ hdis hs).mono (by rw [biUnion_insert]) ?_
      (by rw [prod_insert ha])
    intro ω hω
    exact ⟨hω a (mem_insert_self a s), fun i hi => hω i (mem_insert_of_mem hi)⟩

/-- **At least `k` of `n`.** If `n` events are witnessed in pairwise disjoint regions with weight
`b` each, the event that at least `k` of them (some `k`-subset) occur has weight
`n.choose k * b ^ k`. -/
theorem atLeast [DecidableEq Loc] (hρ : ∀ l, 0 ≤ ρ l) {ι : Type*} [Fintype ι] (k : ℕ)
    {R : ι → Finset Loc} {E : ι → Ω → Prop} {b : ℝ}
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (h : ∀ i, Witnessed path ρ (R i) (E i) b) :
    Witnessed path ρ (univ.biUnion R)
      (fun ω => ∃ S ∈ (univ : Finset ι).powersetCard k, ∀ i ∈ S, E i ω)
      ((Fintype.card ι).choose k * b ^ k) := by
  classical
  have hS : ∀ S ∈ (univ : Finset ι).powersetCard k,
      Witnessed path ρ (S.biUnion R) (fun ω => ∀ i ∈ S, E i ω) (b ^ k) := by
    intro S hS
    have := biInter hρ S (fun i _ j _ hij => hd i j hij) fun i _ => h i
    rwa [prod_const, (mem_powersetCard.mp hS).2] at this
  refine (biUnion hρ _ hS).mono ?_ (fun ω hω => hω) ?_
  · intro l hl
    obtain ⟨S, -, hl⟩ := mem_biUnion.mp hl
    obtain ⟨i, -, hl⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨i, mem_univ _, hl⟩
  · rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

/-- **Probability of a witnessed event.** If the law of the fault path is local stochastic with
rates `ρ`, a witnessed event has probability at most its weight. -/
theorem prob_le [Fintype Loc] [DecidableEq Loc] [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (pathLaw path μ) ρ) {R : Finset Loc} {E : Ω → Prop}
    [DecidablePred E] {b : ℝ} (h : Witnessed path ρ R E b) : ∑ ω with E ω, μ ω ≤ b := by
  classical
  obtain ⟨F, -, hw, he⟩ := h
  calc ∑ ω with E ω, μ ω ≤ ∑ ω with ∃ f ∈ F, f ⊆ path ω, μ ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hμ ω
        exact mem_filter.mpr ⟨mem_univ _, hw ω (mem_filter.mp hω).2⟩
    _ = ∑ S with ∃ f ∈ F, f ⊆ S, pathLaw path μ S :=
        (sum_pathLaw_filter path μ (fun S => ∃ f ∈ F, f ⊆ S)).symm
    _ ≤ ∑ f ∈ F, ∏ l ∈ f, ρ l := noise.sum_le_sum_of_exists_subset _ F fun _ h => h
    _ ≤ b := he

/-- **A gadget that fails only if one of its locations is faulty** (for instance the
non-fault-tolerant encoding of a small magic patch) is witnessed with weight `∑ l ∈ R, ρ l`. -/
theorem ofAnyFault (R : Finset Loc) {E : Ω → Prop} (hE : ∀ ω, E ω → ∃ l ∈ R, l ∈ path ω) :
    Witnessed path ρ R E (∑ l ∈ R, ρ l) := by
  classical
  refine ⟨R.image fun l => {l}, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := mem_image.mp hf
    exact singleton_subset_iff.mpr hl
  · obtain ⟨l, hl, hlp⟩ := hE ω hω
    exact ⟨{l}, mem_image_of_mem _ hl, singleton_subset_iff.mpr hlp⟩
  · rw [BadFamily.enumerator, sum_image fun _ _ _ _ h => singleton_injective h]
    simp

end Witnessed

end Witness

/-! ### The cluster bound -/

section Cluster

/-- The Peierls bound `V / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)` on the failure probability of a
gadget with `V` locations, counting graph of degree `≤ Δ` and distance `d`. -/
noncomputable def clusterBound (V : ℝ) (Δ d : ℕ) (p : ℝ) : ℝ :=
  V / (Real.exp 1 * Δ) * (2 * Real.exp 1 * Δ * Real.sqrt p) ^ d /
    (1 - 2 * Real.exp 1 * Δ * Real.sqrt p)

theorem clusterBound_nonneg {V : ℝ} (hV : 0 ≤ V) {Δ d : ℕ} {p : ℝ}
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) : 0 ≤ clusterBound V Δ d p := by
  unfold clusterBound
  have : 0 < 1 - 2 * Real.exp 1 * Δ * Real.sqrt p := by linarith
  positivity

/-- The connected clusters of size exactly `s ≥ d` number at most `V / (e Δ) · (e Δ)^s`. -/
theorem card_clusters_le {S : Type*} [Fintype S] (G : SimpleGraph S)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d) (s : ℕ)
    (hs : d ≤ s) :
    (#((G.connectedClustersGE d).filter fun C => C.card = s) : ℝ) ≤
      (Fintype.card S : ℝ) / (Real.exp 1 * Δ) * (Real.exp 1 * Δ) ^ s := by
  classical
  have hfilt : ((G.connectedClustersGE d).filter fun C => C.card = s) =
      univ.filter fun C : Finset S => C.card = s ∧ G.IsConnectedFinset C := by
    ext C
    simp only [mem_filter, SimpleGraph.mem_connectedClustersGE, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hc⟩, hcard⟩
      exact ⟨hcard, hc⟩
    · rintro ⟨hcard, hc⟩
      exact ⟨⟨hcard ▸ hs, hc⟩, hcard⟩
  rw [hfilt]
  have hlam : 0 < Real.exp 1 * (Δ : ℝ) := by
    have : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
    positivity
  have hpow : (Fintype.card S : ℝ) / (Real.exp 1 * Δ) * (Real.exp 1 * Δ) ^ s =
      (Fintype.card S : ℝ) * (Real.exp 1 * Δ) ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (le_trans hd hs), pow_succ']
    field_simp
  rw [hpow]
  exact G.card_connectedFinset_le hΔ s

variable {Loc : Type*} {Ω : Type*} {path : Ω → Finset Loc}

/-- **Gadgets with a cluster witness.** Let a gadget occupy the locations `emb S` of the
computation, carry a graph of degree `≤ Δ` on `S`, and have local fault sets `loc ω` (contained in
the global fault path). If every failing run has a connected cluster of size `≥ d` at least half
of whose locations are faulty, the failure event is witnessed with weight
`clusterBound |S| Δ d p` under uniform rate `p`. -/
theorem Witnessed.ofCluster {S : Type*} [Fintype S] [DecidableEq S] (emb : S ↪ Loc)
    (G : SimpleGraph S) [DecidableRel G.Adj] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (loc : Ω → Finset S)
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) {E : Ω → Prop}
    (hE : ∀ ω, E ω → ∃ C : Finset S, d ≤ C.card ∧ G.IsConnectedFinset C ∧
      C.card ≤ 2 * (C ∩ loc ω).card) :
    Witnessed path (fun _ => p) (univ.map emb) E (clusterBound (Fintype.card S) Δ d p) := by
  classical
  have hp1 : p ≤ 1 := by
    have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
    have h1 : 1 ≤ Real.exp 1 * Δ := one_le_mul_of_one_le_of_one_le hexp hΔ'
    have h2 : 2 * Real.sqrt p ≤ 2 * Real.exp 1 * Δ * Real.sqrt p := by
      have := Real.sqrt_nonneg p
      nlinarith
    have hs : Real.sqrt p ≤ 1 := by linarith
    have := Real.sq_sqrt hp
    nlinarith [Real.sqrt_nonneg p]
  let H : BadFamily S := BadFamily.halfBad (G.connectedClustersGE d)
  refine ⟨H.image fun f => f.map emb, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · obtain ⟨g, -, rfl⟩ := mem_image.mp hf
    exact map_subset_map.mpr (subset_univ g)
  · obtain ⟨C, hdC, hC, hhalf⟩ := hE ω hω
    have hna : ¬ H.Avoiding (loc ω) :=
      (BadFamily.not_avoiding_halfBad_iff _ _).mpr
        ⟨C, SimpleGraph.mem_connectedClustersGE.mpr ⟨hdC, hC⟩, hhalf⟩
    obtain ⟨g, hg, hgl⟩ := (BadFamily.not_avoiding_iff H _).mp hna
    exact ⟨g.map emb, mem_image_of_mem _ hg, (map_subset_map.mpr hgl).trans (hloc ω)⟩
  · have hlam : 0 ≤ Real.exp 1 * (Δ : ℝ) := by positivity
    have hr' : 2 * (Real.exp 1 * Δ) * Real.sqrt p < 1 := by linarith
    have hA : 0 ≤ (Fintype.card S : ℝ) / (Real.exp 1 * Δ) := by positivity
    calc BadFamily.enumerator (H.image fun f => f.map emb) (fun _ => p)
        ≤ ∑ f ∈ H, ∏ _l ∈ f.map emb, p :=
          sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => hp
      _ = H.enumerator (fun _ => p) := by
          refine sum_congr rfl fun f _ => ?_
          rw [prod_map]
      _ ≤ (Fintype.card S : ℝ) / (Real.exp 1 * Δ) * (2 * (Real.exp 1 * Δ) * Real.sqrt p) ^ d /
            (1 - 2 * (Real.exp 1 * Δ) * Real.sqrt p) :=
          BadFamily.enumerator_halfBad_le _ hp hp1 hA hlam hr'
            (card_clusters_le G hΔ hΔ1 hd) fun C hC =>
              (SimpleGraph.mem_connectedClustersGE.mp hC).1
      _ = clusterBound (Fintype.card S) Δ d p := by
          unfold clusterBound
          ring_nf

/-! ### Certificates imported from the library -/

open Matrix in
/-- **Decoded spacetime memory (imported).** Any spacetime decoding problem packaged as an
`AFT.AFTModel`, decoded by a cluster-halving decoder (every minimum-weight decoder is one,
`Decoder.IsMinWeight.isClusterHalving`): the logical failure on the local fault set is witnessed
with weight `clusterBound |ι| Δ d_eff p`. The cluster witness is
`AFT.AFTModel.exists_halfFaulty_cluster_of_fail`. -/
theorem witnessed_aftModel {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    [DecidableEq ι] (M : AFT.AFTModel Con Obs ι) {dec : Decoder M.problem}
    (hdec : dec.IsClusterHalving) (emb : ι ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * M.Δ * Real.sqrt p < 1) (loc : Ω → Finset ι)
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => M.problem.L *ᵥ (F2.indicator (loc ω) +
        dec.decode (M.problem.H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (clusterBound (Fintype.card ι) M.Δ M.effDist p) := by
  classical
  exact Witnessed.ofCluster emb M.problem.adjGraph M.degree_le M.hΔ_pos M.effDist_pos hp hr loc hloc
    fun ω hω => by
      obtain ⟨C, hdC, -, hC, hhalf⟩ := M.exists_halfFaulty_cluster_of_fail hdec hω
      exact ⟨C, hdC, hC, by rwa [F2.support_indicator] at hhalf⟩

open Matrix in
/-- **Idle rounds of a planar surface-code patch (imported).** `T` noisy rounds of syndrome
extraction on `surfaceCode m` (the phenomenological detector error model
`AFT.surfaceCodeAFTDem m T`), decoded by a cluster-halving decoder, fail with weight
`clusterBound V 52 (m + 1) p`, `V ≤ (T + 1) (4 ((m + 1)² + m²) - 1)` the number of fault
mechanisms (`AFT.surfaceCode_aft_threshold`). -/
theorem witnessed_surfaceMemory (m T : ℕ) {dec : Decoder (AFT.surfaceCodeAFTDem m T)}
    (hdec : dec.IsClusterHalving) (emb : (AFT.surfaceCodePhenomFaultModel m T).Mech ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 52 * Real.sqrt p < 1)
    (loc : Ω → Finset (AFT.surfaceCodePhenomFaultModel m T).Mech)
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => (AFT.surfaceCodeAFTDem m T).L *ᵥ (F2.indicator (loc ω) +
        dec.decode ((AFT.surfaceCodeAFTDem m T).H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (clusterBound (Fintype.card (AFT.surfaceCodePhenomFaultModel m T).Mech) 52 (m + 1) p) := by
  have h := witnessed_aftModel (AFT.surfaceCodeAFTModel m T) (dec := dec) hdec emb hp
    (by simpa [AFT.surfaceCodeAFTModel] using hr) loc hloc
  rw [AFT.surfaceCodeAFTModel_effDist] at h
  exact h

open LatticeSurgery.Seam.Time.Detector in
open scoped Classical in
/-- The failure event of a `Z̄ Z̄` merge whose local fault set on run `ω` is `loc ω`: some
attainable seam word is decoded with the wrong incoming parity
(`LatticeSurgery.Seam.Time.Detector.Bad`). -/
def mergeZZFails (alg : Selection) {m T : ℕ} (loc : Ω → Finset (Slot m T)) (ω : Ω) : Prop :=
  Bad alg (history (F2.indicator (loc ω)))

open LatticeSurgery.Seam.Time.Detector in
/-- **The `Z̄ Z̄` lattice-surgery merge (imported).** With `T + 1` noisy rounds and either exact
selector, the event that some attainable seam word is decoded with the wrong incoming parity
(`LatticeSurgery.Seam.Time.Detector.Bad`, the event bounded by
`LatticeSurgery.Seam.Time.Detector.failureMass_le`) is witnessed with weight
`clusterBound |Slot m T| 10 (min (m + 1) (T + 1)) p`. The cluster witnesses are
`LatticeSurgery.Seam.Time.Detector.witness` and `local_witness`. -/
theorem witnessed_mergeZZ (alg : Selection) (m T : ℕ) (emb : Slot m T ↪ Loc) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1) (loc : Ω → Finset (Slot m T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (mergeZZFails alg loc)
      (clusterBound (Fintype.card (Slot m T)) 10 (LatticeSurgery.Seam.Time.distance m T) p) := by
  classical
  refine Witnessed.ofCluster (Δ := 10) emb (problem m T).adjGraph degree_le (by decide)
    (by simp [LatticeSurgery.Seam.Time.distance]) hp (by exact_mod_cast hr) loc hloc ?_
  intro ω hω
  obtain ⟨s, wrong⟩ := hω
  have wit : ∃ C : Finset (Slot m T), LatticeSurgery.Seam.Time.distance m T ≤ C.card ∧
      (problem m T).adjGraph.IsConnectedFinset C ∧
      C.card ≤ 2 * (C ∩ F2.support (pack
        (history (F2.indicator (loc ω))))).card := by
    cases alg with
    | raw =>
      obtain ⟨C, e⟩ := witness _ s wrong
      exact ⟨C, e.size, e.connected, e.half⟩
    | detector =>
      obtain ⟨C, e⟩ := local_witness _ s wrong
      exact ⟨C, e.size, e.connected, e.half⟩
  obtain ⟨C, size, conn, half⟩ := wit
  rw [pack_history, F2.support_indicator] at half
  exact ⟨C, size, conn, half⟩

open Toric.Extraction in
/-- **Circuit-level toric memory (imported).** For a labelled fault assignment `A ω` of the
toric extraction circuit whose occupied charged locations are faulty in the global path, the event
that the reference minimum-cost estimate leaves a logical error
(`Toric.Extraction.CircuitLogicalFailure`, bounded by
`Toric.Extraction.circuitFailureMass_le`) is witnessed with weight
`clusterBound |ChargedLocation L T| 115200 L p`. The cluster witness is
`Toric.Extraction.exists_connected_circuit_witness`. -/
theorem witnessed_toricMemory {L : ℕ} (hL : 2 ≤ L) (T : ℕ) (emb : ChargedLocation L T ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 115200 * Real.sqrt p < 1)
    (A : Ω → FaultAssignment L T) (hA : ∀ ω, (occupiedSites (A ω)).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => CircuitLogicalFailure hL (A ω)
        (referenceEstimate hL T (records hL (assignedRounds (A ω)) 1)))
      (clusterBound (Fintype.card (ChargedLocation L T)) 115200 L p) := by
  classical
  refine Witnessed.ofCluster (Δ := 115200) emb (detectorOverlap hL T)
    (detectorOverlap_degree_le hL) (by decide) (by omega) hp (by exact_mod_cast hr)
    (fun ω => occupiedSites (A ω)) hA fun ω fail => ?_
  obtain ⟨fit, minimum⟩ := referenceEstimate_spec hL (A ω)
  obtain ⟨C, conn, _, _, _, large, half⟩ := exists_connected_circuit_witness hL _ _ fit.symm
    (fun F eq => minimum F (eq.trans fit)) fail
  exact ⟨C, large, conn, by simpa only [occupied_inter] using half⟩

end Cluster

/-! ### One uniform bound for distance-`d` gadgets -/

section Uniform

/-- The uniform gadget bound `c d³ / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)` for gadgets on
patches of distance `d` with at most `c d³` locations. -/
noncomputable def uniformBound (c : ℝ) (Δ : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  clusterBound (c * (d : ℝ) ^ 3) Δ d p

theorem clusterBound_eq {V : ℝ} {Δ d : ℕ} (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (p : ℝ) :
    clusterBound V Δ d p = V * (2 * Real.sqrt p) * (2 * Real.exp 1 * Δ * Real.sqrt p) ^ (d - 1) /
      (1 - 2 * Real.exp 1 * Δ * Real.sqrt p) := by
  unfold clusterBound
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  field_simp

/-- **Monotonicity of the cluster bound.** More locations, a larger degree bound and a smaller
distance give a larger bound. Hence the bounds of the individual gadgets (`Δ = 10, 52, 115200`)
are all dominated by one uniform bound. -/
theorem clusterBound_mono {V V' : ℝ} {Δ Δ' d d' : ℕ} {p : ℝ} (hV0 : 0 ≤ V)
    (hV : V ≤ V') (hΔ1 : 1 ≤ Δ) (hΔ : Δ ≤ Δ') (hd1 : 1 ≤ d') (hd : d' ≤ d)
    (hr : 2 * Real.exp 1 * Δ' * Real.sqrt p < 1) :
    clusterBound V Δ d p ≤ clusterBound V' Δ' d' p := by
  rw [clusterBound_eq hΔ1 (hd1.trans hd), clusterBound_eq (hΔ1.trans hΔ) hd1]
  have hΔR : (Δ : ℝ) ≤ Δ' := by exact_mod_cast hΔ
  have hr0 : 0 ≤ 2 * Real.exp 1 * Δ * Real.sqrt p := by positivity
  have hrr : 2 * Real.exp 1 * Δ * Real.sqrt p ≤ 2 * Real.exp 1 * Δ' * Real.sqrt p := by
    gcongr
  have hr1 : 2 * Real.exp 1 * Δ * Real.sqrt p < 1 := lt_of_le_of_lt hrr hr
  have hden : 0 < 1 - 2 * Real.exp 1 * Δ * Real.sqrt p := by linarith
  have hden' : 0 < 1 - 2 * Real.exp 1 * Δ' * Real.sqrt p := by linarith
  have hpow : (2 * Real.exp 1 * Δ * Real.sqrt p) ^ (d - 1) ≤
      (2 * Real.exp 1 * Δ' * Real.sqrt p) ^ (d' - 1) :=
    (pow_le_pow_of_le_one hr0 hr1.le (by omega)).trans (pow_le_pow_left₀ hr0 hrr _)
  have hs : 0 ≤ 2 * Real.sqrt p := by positivity
  calc V * (2 * Real.sqrt p) * (2 * Real.exp 1 * Δ * Real.sqrt p) ^ (d - 1) /
        (1 - 2 * Real.exp 1 * Δ * Real.sqrt p)
      ≤ V' * (2 * Real.sqrt p) * (2 * Real.exp 1 * Δ' * Real.sqrt p) ^ (d' - 1) /
          (1 - 2 * Real.exp 1 * Δ * Real.sqrt p) := by
        have : 0 ≤ V' := hV0.trans hV
        gcongr
    _ ≤ V' * (2 * Real.sqrt p) * (2 * Real.exp 1 * Δ' * Real.sqrt p) ^ (d' - 1) /
          (1 - 2 * Real.exp 1 * Δ' * Real.sqrt p) := by
        have : 0 ≤ V' * (2 * Real.sqrt p) * (2 * Real.exp 1 * Δ' * Real.sqrt p) ^ (d' - 1) := by
          have : 0 ≤ V' := hV0.trans hV
          positivity
        exact div_le_div_of_nonneg_left this hden' (by linarith)

/-- A gadget with at most `c d³` locations, degree bound `Δ ≤ Δ'` and distance `d ≥ 1` has
cluster bound at most `uniformBound c Δ' p d`. -/
theorem clusterBound_le_uniform {V c : ℝ} {Δ Δ' d : ℕ} {p : ℝ} (hV0 : 0 ≤ V)
    (hV : V ≤ c * (d : ℝ) ^ 3) (hΔ1 : 1 ≤ Δ) (hΔ : Δ ≤ Δ') (hd : 1 ≤ d)
    (hr : 2 * Real.exp 1 * Δ' * Real.sqrt p < 1) :
    clusterBound V Δ d p ≤ uniformBound c Δ' p d :=
  clusterBound_mono hV0 hV hΔ1 hΔ hd le_rfl hr

/-- The `Z̄ Z̄` merge of two distance-`d` patches with `d` noisy rounds (`m = T = d - 1`) has
distance `d` and at most `12 d³` locations. -/
theorem mergeZZ_card_le (d : ℕ) (hd : 1 ≤ d) :
    LatticeSurgery.Seam.Time.distance (d - 1) (d - 1) = d ∧
      (Fintype.card (LatticeSurgery.Seam.Time.Detector.Slot (d - 1) (d - 1)) : ℝ) ≤
        12 * (d : ℝ) ^ 3 := by
  refine ⟨by simp [LatticeSurgery.Seam.Time.distance]; omega, ?_⟩
  have h := LatticeSurgery.Seam.Time.Detector.card_slots_le (d - 1) (d - 1)
  have e : d - 1 + 1 = d := Nat.sub_add_cancel hd
  calc (Fintype.card (LatticeSurgery.Seam.Time.Detector.Slot (d - 1) (d - 1)) : ℝ)
      ≤ ((12 * (d - 1 + 1) * (d - 1 + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ = 12 * (d : ℝ) ^ 3 := by rw [e]; push_cast; ring

/-- `d` idle rounds of a distance-`d` planar patch (`m = T = d - 1`) have at most `8 d³` fault
mechanisms. -/
theorem surfaceMemory_card_le (d : ℕ) (hd : 1 ≤ d) :
    (Fintype.card (AFT.surfaceCodePhenomFaultModel (d - 1) (d - 1)).Mech : ℝ) ≤
      8 * (d : ℝ) ^ 3 := by
  have h := AFT.card_surfaceCodePhenomFaultModel_le (d - 1) (d - 1)
  have e : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [e] at h
  have h2 : 4 * (d ^ 2 + (d - 1) ^ 2) - 1 ≤ 8 * d ^ 2 := by
    have : (d - 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.sub_le d 1) 2
    omega
  have h3 : d * (4 * (d ^ 2 + (d - 1) ^ 2) - 1) ≤ 8 * d ^ 3 := by
    calc d * (4 * (d ^ 2 + (d - 1) ^ 2) - 1) ≤ d * (8 * d ^ 2) := Nat.mul_le_mul_left d h2
      _ = 8 * d ^ 3 := by ring
  exact_mod_cast h.trans h3

section Instances

variable {Loc : Type*} {Ω : Type*} {path : Ω → Finset Loc}

theorem rate_le_of_le {Δ Δ' : ℕ} (hΔ : Δ ≤ Δ') {p : ℝ}
    (hr : 2 * Real.exp 1 * Δ' * Real.sqrt p < 1) : 2 * Real.exp 1 * Δ * Real.sqrt p < 1 := by
  have : (Δ : ℝ) ≤ Δ' := by exact_mod_cast hΔ
  have h : 2 * Real.exp 1 * Δ * Real.sqrt p ≤ 2 * Real.exp 1 * Δ' * Real.sqrt p := by gcongr
  linarith

open LatticeSurgery.Seam.Time.Detector in
/-- **The `Z̄ Z̄` merge at distance `d` has the uniform bound.** Two distance-`d` patches merged
over `d` noisy rounds (`m = T = d - 1`): the imported certificate `witnessed_mergeZZ` is at most
`uniformBound c Δ p d` for every `Δ ≥ 10` and `c ≥ 12`. -/
theorem witnessed_mergeZZ_uniform (alg : Selection) {d : ℕ} (hd : 1 ≤ d)
    (emb : Slot (d - 1) (d - 1) ↪ Loc) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 12 ≤ c) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (loc : Ω → Finset (Slot (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (mergeZZFails alg loc) (uniformBound c Δ p d) := by
  obtain ⟨hdist, hcard⟩ := mergeZZ_card_le d hd
  have h := witnessed_mergeZZ (path := path) alg (d - 1) (d - 1) emb hp
    (by exact_mod_cast rate_le_of_le hΔ hr) loc hloc
  rw [hdist] at h
  refine h.mono subset_rfl (fun _ h => h) (clusterBound_le_uniform (by positivity)
    (hcard.trans (by gcongr)) (by norm_num) hΔ hd hr)

open Matrix in
/-- **`d` idle rounds of a distance-`d` patch have the uniform bound.** The imported certificate
`witnessed_surfaceMemory` with `m = T = d - 1` is at most `uniformBound c Δ p d` for every
`Δ ≥ 52` and `c ≥ 8`. -/
theorem witnessed_surfaceMemory_uniform {d : ℕ} (hd : 1 ≤ d)
    {dec : Decoder (AFT.surfaceCodeAFTDem (d - 1) (d - 1))} (hdec : dec.IsClusterHalving)
    (emb : (AFT.surfaceCodePhenomFaultModel (d - 1) (d - 1)).Mech ↪ Loc) {Δ : ℕ} (hΔ : 52 ≤ Δ)
    {c : ℝ} (hc : 8 ≤ c) {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (loc : Ω → Finset (AFT.surfaceCodePhenomFaultModel (d - 1) (d - 1)).Mech)
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => (AFT.surfaceCodeAFTDem (d - 1) (d - 1)).L *ᵥ (F2.indicator (loc ω) +
        dec.decode ((AFT.surfaceCodeAFTDem (d - 1) (d - 1)).H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (uniformBound c Δ p d) := by
  have h := witnessed_surfaceMemory (path := path) (d - 1) (d - 1) hdec emb hp
    (by exact_mod_cast rate_le_of_le hΔ hr) loc hloc
  have hb : clusterBound (Fintype.card (AFT.surfaceCodePhenomFaultModel (d - 1) (d - 1)).Mech)
      52 (d - 1 + 1) p ≤ uniformBound c Δ p d := by
    rw [Nat.sub_add_cancel hd]
    exact clusterBound_le_uniform (by positivity)
      ((surfaceMemory_card_le d hd).trans (by gcongr)) (by norm_num) hΔ hd hr
  exact h.mono subset_rfl (fun _ h => h) hb

/-- **Composite gadgets.** A gadget made of `n` sub-gadgets (a lattice-surgery `CNOT`: a
`Z̄ Z̄` merge, an `X̄ X̄` merge, the splits and idle rounds; a patch rotation: four merges and
splits, Fig. 17.24; a distillation round: the `CNOT`s of the 15-qubit encoder), each witnessed
with weight `β`, fails with weight `n β`. -/
theorem Witnessed.composite [DecidableEq Loc] {ρ : Loc → ℝ} (hρ : ∀ l, 0 ≤ ρ l) {n : ℕ}
    {R : Fin n → Finset Loc} {E : Fin n → Ω → Prop} {β : ℝ}
    (h : ∀ i, Witnessed path ρ (R i) (E i) β) :
    Witnessed path ρ (univ.biUnion R) (fun ω => ∃ i, E i ω) (n * β) := by
  have h' := Witnessed.biUnion hρ univ fun i _ => h i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  exact h'.mono subset_rfl (fun ω ⟨i, hi⟩ => ⟨i, mem_univ _, hi⟩) le_rfl

end Instances

/-- `(2 e Δ √p)^d ≤ ((2 e Δ)² p)^⌊d / 2⌋`: the gadget bounds are `C (c p)^{d/2}` with
`c = (2 e Δ)²`. -/
theorem rate_pow_le {Δ d : ℕ} {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p ≤ 1) :
    (2 * Real.exp 1 * Δ * Real.sqrt p) ^ d ≤ ((2 * Real.exp 1 * Δ) ^ 2 * p) ^ (d / 2) := by
  have h0 : 0 ≤ 2 * Real.exp 1 * Δ * Real.sqrt p := by positivity
  calc (2 * Real.exp 1 * Δ * Real.sqrt p) ^ d
      ≤ (2 * Real.exp 1 * Δ * Real.sqrt p) ^ (2 * (d / 2)) :=
        pow_le_pow_of_le_one h0 hr (Nat.mul_div_le d 2)
    _ = ((2 * Real.exp 1 * Δ) ^ 2 * p) ^ (d / 2) := by
        rw [pow_mul, mul_pow, Real.sq_sqrt hp]

/-- **Choosing the distance: `d = O(log (1 / η))`.** For `0 ≤ c`, `0 < ρ < 1` and `η > 0` there
is, for every `m`, a distance `d ≥ m` with `c d³ ρ^d ≤ η` and
`d ≤ max m ((2 / s) log (48 c / (s³ η)) + 1)`,
where `s = log (1 / ρ)`. -/
theorem exists_distance_ge_le_log {c ρ η : ℝ} (hc : 0 ≤ c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (m : ℕ) :
    ∃ d : ℕ, m ≤ d ∧ c * (d : ℝ) ^ 3 * ρ ^ d ≤ η ∧
      (d : ℝ) ≤ max (m : ℝ)
        (2 / Real.log ρ⁻¹ * Real.log (48 * c / (Real.log ρ⁻¹ ^ 3 * η)) + 1) := by
  set s := Real.log ρ⁻¹ with hs
  have hs0 : 0 < s := Real.log_pos ((one_lt_inv₀ hρ0).mpr hρ1)
  set K := 48 * c / (s ^ 3 * η) with hK
  set x := 2 / s * Real.log K with hx
  refine ⟨max m ⌈x⌉₊, le_max_left _ _, ?_, ?_⟩
  · set d := max m ⌈x⌉₊
    have hd : x ≤ d := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right _ _)
    -- `d³ ≤ 48 / s³ · exp (s d / 2)` from `y³ / 3! ≤ exp y`
    have hcube : (d : ℝ) ^ 3 ≤ 48 / s ^ 3 * Real.exp (s * d / 2) := by
      have h := Real.pow_div_factorial_le_exp (x := s * d / 2) (by positivity) 3
      have hf : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf, div_le_iff₀ (by norm_num)] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [h]
    have hρd : ρ ^ d = Real.exp (-(s * d)) := by
      have hsl : s = -Real.log ρ := by rw [hs, Real.log_inv]
      rw [hsl, show -(-Real.log ρ * d) = d * Real.log ρ by ring, Real.exp_natCast_mul,
        Real.exp_log hρ0]
    have hexp : Real.exp (s * d / 2) * Real.exp (-(s * d)) = Real.exp (-(s * d / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hmain : c * (d : ℝ) ^ 3 * ρ ^ d ≤ c * (48 / s ^ 3) * Real.exp (-(s * d / 2)) := by
      rw [hρd, ← hexp]
      have := mul_le_mul_of_nonneg_left hcube hc
      have h2 : 0 ≤ Real.exp (-(s * d)) := (Real.exp_pos _).le
      calc c * (d : ℝ) ^ 3 * Real.exp (-(s * d))
          ≤ c * (48 / s ^ 3 * Real.exp (s * d / 2)) * Real.exp (-(s * d)) :=
            mul_le_mul_of_nonneg_right this h2
        _ = _ := by ring
    refine hmain.trans ?_
    rcases hc.eq_or_lt with hc0 | hc0
    · rw [← hc0]; simp [hη.le]
    · have hK0 : 0 < K := by positivity
      have hKe : c * (48 / s ^ 3) = K * η := by
        rw [hK]; field_simp
      rw [hKe]
      have hlog : Real.log K ≤ s * d / 2 := by
        have : Real.log K = s * x / 2 := by rw [hx]; field_simp
        rw [this]
        have := mul_le_mul_of_nonneg_left hd hs0.le
        linarith
      have : K * Real.exp (-(s * d / 2)) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
          _ ≤ Real.exp (s * d / 2) := Real.exp_le_exp.mpr hlog
          _ = 1 * Real.exp (s * d / 2) := (one_mul _).symm
      calc K * η * Real.exp (-(s * ↑d / 2)) = η * (K * Real.exp (-(s * d / 2))) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left this hη.le
        _ = η := mul_one η
  · push_cast
    refine max_le (le_max_left _ _) ?_
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Nat.ceil_eq_zero.mpr hx0]
      simp
    · exact le_max_of_le_right (Nat.ceil_lt_add_one hx0.le).le

/-- `exists_distance_ge_le_log` with `d ≥ 1`. -/
theorem exists_distance_le_log {c ρ η : ℝ} (hc : 0 ≤ c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) :
    ∃ d : ℕ, 1 ≤ d ∧ c * (d : ℝ) ^ 3 * ρ ^ d ≤ η ∧
      (d : ℝ) ≤ max 1 (2 / Real.log ρ⁻¹ * Real.log (48 * c / (Real.log ρ⁻¹ ^ 3 * η)) + 1) := by
  exact_mod_cast exists_distance_ge_le_log hc hρ0 hρ1 hη 1

end Uniform

end SurfaceComputation
