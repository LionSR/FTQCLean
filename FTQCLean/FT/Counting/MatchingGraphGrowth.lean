/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.MatchingGrowthState
import FTQCLean.FT.Counting.WeightedMatching

/-!
# The growth time of matching on the matching graph of a circuit

`MatchingGrowth.sum_exp_growthTime_le` bounds the growth time of minimum-weight matching on a finite
graph with one fault per edge. Here it is applied to a `MatchingGraph` of a detector error model:
the edges are the links that some fault of the circuit has, the open vertices are the boundary
vertices, and the length of a link `e` is `-log (ε e)`, the cost used by the matching decoder of
`FTQCLean/FT/Counting/WeightedMatching.lean`. The noise acts on the faults of the circuit.

## Main results

* `MatchingGraph.relBd_faultChain`: the chain of the links that occur an odd number of times has as
  boundary the detectors that the faults flip, so the syndrome of the graph is that of the circuit.
* `MatchingGraph.sum_exp_growth_le`, `MatchingGraph.mean_growth_le`: under the condition of
  `MatchingGraph.prob_logicalFail_le`, the growth time `T` satisfies
  `E exp (T / 2) ≤ 1 + 3 κ n / (1 - ρ)` and has mean at most `2 log (1 + 3 κ n / (1 - ρ))`.
-/

open Finset Matrix MatchingGrowth

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} (G : MatchingGraph P V)

/-- The links that some fault has. -/
abbrev Link : Type _ := {e : Sym2 V // ∃ μ, G.lab μ = some e}

instance : Finite G.Link :=
  Finite.of_injective (fun e => e.property.choose) fun e e' h => Subtype.ext <|
    Option.some_injective _ (e.property.choose_spec.symm.trans
      ((congrArg G.lab h).trans e'.property.choose_spec))

noncomputable instance : Fintype G.Link := Fintype.ofFinite _

/-- The ends of the links. -/
abbrev Vert : Type _ := {v : V // ∃ e : G.Link, v ∈ e.val}

instance : Finite G.Vert := by
  classical
  refine Set.Finite.to_subtype (s := {v : V | ∃ e : G.Link, v ∈ e.val}) ?_
  refine (finite_toSet (univ.biUnion fun e : G.Link => e.val.toFinset)).subset fun v ⟨e, he⟩ => ?_
  exact mem_coe.2 (mem_biUnion.2 ⟨e, mem_univ _, Sym2.mem_toFinset.2 he⟩)

noncomputable instance : Fintype G.Vert := Fintype.ofFinite _

/-- The two ends of a link. -/
noncomputable def linkEnds (e : G.Link) : G.Vert × G.Vert :=
  (⟨e.val.out.1, e, Sym2.out_fst_mem e.val⟩, ⟨e.val.out.2, e, Sym2.out_snd_mem e.val⟩)

/-- The open vertices are the boundary vertices. -/
def IsOpen (v : G.Vert) : Prop := v.val ∈ G.A ∪ G.B

noncomputable instance : DecidablePred G.IsOpen := Classical.decPred _

/-- The link of a fault. -/
def linkLab (μ : ι) : Option G.Link :=
  (G.lab μ).pmap (fun e h => ⟨e, h⟩) fun _ h => ⟨μ, h⟩

theorem linkLab_eq_some {μ : ι} {e : G.Link} : G.linkLab μ = some e ↔ G.lab μ = some e.val := by
  unfold linkLab
  rw [Option.pmap_eq_some_iff]
  constructor
  · rintro ⟨a, h, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨e.val, e.property, h, rfl⟩

theorem mk_linkEnds (e : G.Link) : s((G.linkEnds e).1.val, (G.linkEnds e).2.val) = e.val :=
  Quot.out_eq e.val

/-- The length of a link. -/
noncomputable def linkLength (ε : Sym2 V → ℝ) (e : G.Link) : ℝ := -Real.log (ε e.val)

open Classical in
/-- The links that occur an odd number of times in `Φ`. -/
noncomputable def faultChain (Φ : Finset ι) (e : G.Link) : F2 :=
  ∑ μ ∈ Φ, if G.lab μ = some e.val then 1 else 0

open Classical in
theorem mem_labelSet_of_faultChain_ne {Φ : Finset ι} {e : G.Link} (h : G.faultChain Φ e ≠ 0) :
    e ∈ labelSet G.linkLab Φ := by
  obtain ⟨μ, hμ, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact mem_labelSet.2 ⟨μ, hμ, G.linkLab_eq_some.2 (by by_contra h'; simp [h'] at hne)⟩

open Classical in
/-- **The syndrome of the graph is the syndrome of the circuit.** -/
theorem relBd_faultChain (Φ : Finset ι) (d : Con) (hd : ∃ e : G.Link, G.pos d ∈ e.val) :
    Peeling.relBd G.linkEnds G.IsOpen (G.faultChain Φ) ⟨G.pos d, hd⟩ =
      (P.H *ᵥ F2.indicator Φ) d := by
  have hO : ¬ G.IsOpen ⟨G.pos d, hd⟩ := G.pos_notMem d
  have hmark : ∀ e : G.Link, EndpointPairing.mark (G.linkEnds e).1 (G.linkEnds e).2
      (⟨G.pos d, hd⟩ : G.Vert) = e.val.incidence {G.pos d} := by
    intro e
    conv_rhs => rw [← G.mk_linkEnds e]
    rw [Sym2.incidence_mk]
    simp only [EndpointPairing.mark, Pi.add_apply, Pi.single_apply, Set.mem_singleton_iff,
      Subtype.ext_iff, eq_comm]
  rw [Peeling.relBd_apply, ite_eq_right hO]
  simp only [faultChain, hmark, sum_mul, mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one,
    mul_zero, sum_ite_mem, univ_inter]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  rw [G.H_eq]
  cases hμ : G.lab μ with
  | none => simp
  | some e =>
    rw [sum_eq_single_of_mem (⟨e, μ, hμ⟩ : G.Link) (mem_univ _) fun e' _ hne => ?_]
    · simp
    · have : e ≠ e'.val := fun h => hne (Subtype.ext h.symm)
      simp [this]

section Probability

variable [DecidableEq ι]

open Classical in
/-- The **growth time** of minimum-weight matching on the matching graph for the faults `Φ`. -/
noncomputable def growth (ε : Sym2 V → ℝ) (Φ : Finset ι) : ℝ :=
  growthTime G.linkEnds G.IsOpen (G.linkLength ε) (labelSet G.linkLab Φ)

omit [DecidableEq ι] in
private theorem sum_pushWeight_mul {E : Type*} [Fintype E] [DecidableEq E] (f : ι → Option E)
    (w : Finset ι → ℝ) (g : Finset E → ℝ) : ∑ Ψ, pushWeight f w Ψ * g Ψ =
      ∑ Φ, w Φ * g (labelSet f Φ) := by
  unfold pushWeight
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := labelSet f) fun _ _ => mem_univ _]
  refine sum_congr rfl fun Ψ _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun Φ hΦ => by rw [(mem_filter.1 hΦ).2]

variable [AddCommGroup V] [DecidableEq V] {steps : Finset V} {ε : Sym2 V → ℝ}
  {w : Finset ι → ℝ} {q : ι → ℝ} {κ ρ : ℝ}

open Classical in
omit [DecidableEq ι] in
private theorem sum_links_le (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    {g : Sym2 V → ℝ} (hg : ∀ e, 0 ≤ g e) (v : G.Vert) :
    ∑ e with (G.linkEnds e).1 = v ∨ (G.linkEnds e).2 = v, g e.val ≤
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
    obtain ⟨μ, hμ⟩ := e.property
    refine mem_image.2 ⟨u - v.val, hsteps μ _ _ (hu ▸ hμ), ?_⟩
    simp only [add_sub_cancel]
    exact hu.symm
  rcases (mem_filter.1 he').2 with rfl | rfl
  · exact hmem _ (G.mk_linkEnds e).symm
  · exact hmem _ ((G.mk_linkEnds e).symm.trans Sym2.eq_swap)

/-- **Exponential moment of the growth time on a matching graph.** Under the condition of
`prob_logicalFail_le` (the usual threshold condition of matching, for unequal rates),
`E exp (T / 2) ≤ 1 + 3 κ n / (1 - ρ)`, where `n` is the number of vertices of links. -/
theorem sum_exp_growth_le (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε1 : ∀ μ e, G.lab μ = some e → ε e ≤ 1) (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    (hw : IsLocalStochastic w q) (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1) :
    ∑ Φ, w Φ * Real.exp (G.growth ε Φ / 2) ≤ 1 + 3 * κ * Fintype.card G.Vert / (1 - ρ) := by
  classical
  have hq := hw.rate_nonneg
  have hpos : ∀ e : G.Link, 0 < ε e.val := fun ⟨e, μ, h⟩ => hε0 μ e h
  have hsqrt : ∀ e : G.Link, Real.exp (-(1 * G.linkLength ε e / 2)) = √(ε e.val) := fun e => by
    rw [linkLength, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hpos e)]
    congr 1
    ring
  have h := sum_exp_growthTime_le (ends := G.linkEnds) (O := G.IsOpen) (ℓ := G.linkLength ε)
    (θ := 1) (ρ := ρ) (hw.pushWeight G.linkLab) (fun e => linkRate_nonneg hq e)
    (fun ⟨e, μ, h⟩ => neg_nonneg.2 (Real.log_nonpos (hε0 μ e h).le (hε1 μ e h))) one_pos hκ
    (fun e => ?_) hρ0 hρ1 fun v _ => ?_
  · rw [sum_pushWeight_mul G.linkLab w fun Ψ =>
      Real.exp (1 / 2 * growthTime G.linkEnds G.IsOpen (G.linkLength ε) Ψ)] at h
    refine le_trans (le_of_eq (sum_congr rfl fun Φ _ => ?_)) h
    rw [growth, div_eq_inv_mul, one_div]
    congr!
  · have h1 : linkRate G.linkLab q e = linkRate G.lab q e.val :=
      sum_congr (filter_congr fun μ _ => G.linkLab_eq_some) fun _ _ => rfl
    have h2 : openFactor G.linkEnds G.IsOpen κ e = G.boundaryFactor κ e.val := by
      unfold openFactor boundaryFactor
      refine if_congr ?_ rfl rfl
      rw [← G.mk_linkEnds e]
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
    {n : ℕ} (hn : Fintype.card G.Vert ≤ n) :
    ∑ Φ, w Φ * G.growth ε Φ ≤ 2 * Real.log (1 + 3 * κ * n / (1 - ρ)) := by
  have hn' : (Fintype.card G.Vert : ℝ) ≤ n := by exact_mod_cast hn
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
