/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UnionFind.CircuitLevel
import FTQCLean.FT.UnionFind.SharpTail

/-!
# A usable circuit-level threshold for the union-find decoder

The memory experiment on the printed syndrome-extraction circuit (`FTQCLean/FT/FowlerCircuit`),
decoded by union-find on the detector graph of the circuit, with the sharp count of
`FTQCLean/FT/UnionFind/SharpTail.lean`. The rates of the twelve directions of the links enter
separately.

* `depolarizing_unionFind_sharp_le`, `tvDist_memoryLaw_unionFind_sharp_le`: for depolarizing noise
  of strength `p < 1/430000 ≈ 2.3 · 10⁻⁶` the logical error is at most
  `200 (T + 2) d² √(430000 p) ^ (d - 1)`.
* `localStochastic_unionFind_sharp_le`, `tvDist_unionFind_sharp_le`: for local stochastic noise of
  rate `p < 1/5700000 ≈ 1.8 · 10⁻⁷` on the operations it is at most
  `150 (T + 2) d² √(5700000 p) ^ (d - 1)`.

Both bases, every distance `d = m + 1 ≥ 2` and every number `T + 1` of rounds are covered. The first
statement of each pair allows heralded erasures.

## Comparison

For minimum-weight matching the library proves the threshold `1/980 ≈ 1.0 · 10⁻³` for the same
circuit and noise (`FowlerCircuit.eightStep_logicalFail_le`), with the exponent `d` of the same base
`√(p / p_th)`. The value here is smaller by a factor of about `440`. A failure of matching has a
path in which half of the cost lies on faults. For union-find the witness is a connected set with
branches, and only a third of its links need to be faults. This ratio cannot be improved for the
witness used here: in numerical tests on small lattices it is attained. A threshold closer to that
of matching needs a different witness. Yoshida, Lake and Yamasaki (arXiv:2602.20238, Remark in the
supplement) estimate the threshold of their Theorem 1 from below by `6.6 · 10⁻²⁶`, for the rotated
code and local stochastic noise. All these values are far below the thresholds found by simulation.
-/

open Finset Matrix QuantumCircuit ComposableFT

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq V]
  {P : DistProblem Con Obs ι} {G : MatchingGraph P V}

/-- A cycle that avoids the boundary vertices flips no observable. -/
theorem mem_trivialSpace_of_avoids {w : G.Edge → F2}
    (h : ∀ e, w e ≠ 0 → ∀ v, UnionFind.Inc G.ends e v → ¬ G.IsOpen v) : w ∈ G.trivialSpace := by
  refine sum_eq_zero fun e _ => ?_
  by_cases hw : w e = 0
  · rw [hw, mul_zero]
  · rw [Sym2.incidence_eq_zero_of_forall_notMem, zero_mul]
    intro v hv hA
    exact h e hw ⟨v, mem_vertices_of_mem e.property hv⟩ ((G.mem_iff_ends e _).1 hv) (Or.inl hA)

/-- The event that a union-find decoder leaves a logical error, as an event for the links. -/
theorem eventProb_unionFind_le {dec : ErasureDecoder P}
    (hdec : ∀ ε, G.IsUnionFind ε ⟨dec.decode ε⟩) {w : Finset ι → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) :
    eventProb w (fun Φ => ∃ f : ι → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        P.L *ᵥ (f + dec.decode ε (P.H *ᵥ f)) ≠ 0) ≤
      eventProb (pushWeight G.edgeLab w) (UnionFind.Fails G.ends G.IsOpen G.trivialSpace) := by
  classical
  rw [← sum_filter_eq_eventProb (pushWeight G.edgeLab w), sum_pushWeight, sum_filter_eq_eventProb]
  exact eventProb_mono hw0 fun Φ ⟨f, hf, ε, hε, hfail⟩ => (hdec ε).fails hf hε hfail

/-- A link in terms of one of its ends. -/
theorem eq_mk_otherEnd (e : G.Edge) {v : G.Vertex} (hv : UnionFind.Inc G.ends e v) :
    e.val = s(v.val, (UnionFind.otherEnd G.ends e v).val) := by
  rw [← G.mk_ends e]
  unfold UnionFind.otherEnd
  split_ifs with h
  · rw [h]
  · rw [hv.resolve_left h, Sym2.eq_swap]

end MatchingGraph

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-! ### Local stochastic noise -/

/-- **A usable threshold for union-find under circuit-level local stochastic noise.** Let the
operations of the printed circuit fail with local stochastic noise of rate `p ≤ 1/5700000`. The
probability that the fault set contains an error `f` and heralded faults `ε` for which the
union-find decoder flips the logical operator is at most `150 (T + 2) d² √(5700000 p) ^ (d - 1)`,
with `d = m + 1`. -/
theorem localStochastic_unionFind_sharp_le (hm : 1 ≤ m) {dec : ErasureDecoder (problem b m T)}
    (hdec : ∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec.decode ε⟩)
    {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ} (hw : IsLocationStochastic location w p)
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 5700000) :
    eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        (problem b m T).L *ᵥ (f + dec.decode ε ((problem b m T).H *ᵥ f)) ≠ 0) ≤
      150 * (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 * √(p * 5700000) ^ m := by
  have hy1 : √(p * 5700000) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsq : √(p * 5700000) ^ 2 = p * 5700000 := Real.sq_sqrt (by positivity)
  have h1 := UnionFind.prob_uf_fail_sharp_le_of_degree (ends := (matchingGraph b m T).ends)
    (O := (matchingGraph b m T).IsOpen) (S := (matchingGraph b m T).trivialSpace) (d := m + 1)
    (D := 12) mem_trivialSpace
    (Or.inr fun x _ hx => MatchingGraph.mem_trivialSpace_of_avoids hx)
    (fun v _ => (MatchingGraph.card_filter_ends_le (fun _ _ _ h => sub_mem_directions h) v).trans_eq
      (card_directions b))
    (isLocalStochastic_pushWeight_of_isLocationStochastic hm hw hp0) (Real.sqrt_nonneg _) hy1
    (Q := 36 / 5700000) (by norm_num) (by rw [hsq]; linarith) (a := 234 / 10000) (by norm_num)
    (by norm_num) (τ := 284 / 100) (by norm_num) (by norm_num)
  refine (MatchingGraph.eventProb_unionFind_le hdec hw.nonneg).trans (h1.trans ?_)
  rw [Fintype.card_coe, Nat.add_sub_cancel]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 := card_links_div_le (b := b) (T := T) hm
  have h3 : (0 : ℝ) ≤ (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  norm_num at h2 h3 ⊢
  linarith

/-- The output law of the noisy circuit under local stochastic noise, decoded by union-find. -/
theorem tvDist_unionFind_sharp_le (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec)
    {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ} (hw : IsLocationStochastic location w p)
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 5700000) :
    tvDist (mixedDecodedOutLaw (circuit b m T).flat (detectors b m T) (circuit b m T).faultModel
        dec 0 (inputState b m T) w) (delta (some 0)) ≤
      150 * (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 * √(p * 5700000) ^ m :=
  (tvDist_mixedDecodedOutLaw_le_of_det _ _ _ hdec.isConsistent _ 0 0 cleanDetObsProb_eq hw.nonneg
    hw.sum_eq_one).trans (failProb_le_of_forall hdec hw.nonneg fun _ h =>
      localStochastic_unionFind_sharp_le hm h hw hp0 hp)

/-! ### Depolarizing noise: the rates of the directions -/

/-- The bound for the rate of a link in units of `p`, as a function of its direction in the basis
`Z`. -/
noncomputable def dirWeight (x : ℤ × ℤ × ℤ) : ℝ :=
  if x = (0, 1, 0) ∨ x = -(0, 1, 0) ∨ x = (1, 0, 0) ∨ x = -(1, 0, 0) then 72 / 15
  else if x = (0, 0, 1) ∨ x = -(0, 0, 1) then 48 / 15
  else if x = (1, 0, 1) ∨ x = -(1, 0, 1) then 22 / 15
  else 8 / 15

theorem dirWeight_mem (x : ℤ × ℤ × ℤ) : 8 / 15 ≤ dirWeight x ∧ dirWeight x ≤ 72 / 15 := by
  unfold dirWeight
  split_ifs <;> norm_num

theorem dirRate_le_dirWeight {p : ℝ} (hp : 0 ≤ p) (x : ℤ × ℤ × ℤ) :
    dirRate p p x ≤ dirWeight x * p := by
  unfold dirRate dirWeight
  split_ifs <;> linarith

theorem lineRate_add_le {p : ℝ} (hp : 0 ≤ p) (u x : ℤ × ℤ × ℤ) :
    lineRate b m p p s(u, u + x) ≤ dirWeight (orient b x) * p := by
  rw [lineRate_mk, add_sub_cancel_left, sub_add_cancel_left]
  split_ifs with h1 h2
  · obtain ⟨rfl, -, h⟩ := h1
    have h3 : dirWeight (orient .X x) = 22 / 15 := by
      rcases h with rfl | h
      · unfold dirWeight; norm_num [orient]
      · obtain rfl : x = -(1, 1, 0) := by rw [← h, neg_neg]
        unfold dirWeight; norm_num [orient]
    rw [h3]
    linarith
  · exact dirRate_le_dirWeight hp _
  · exact mul_nonneg (by linarith [(dirWeight_mem (orient b x)).1]) hp

/-- The rates of the lines scale with the strength of the noise. -/
theorem lineRate_le_mul {p h P c : ℝ} (hP : 0 ≤ P) (hc : 0 ≤ c) (hh : h ≤ p) (hp : p = c * P)
    (e : Sym2 (ℤ × ℤ × ℤ)) : lineRate b m p h e ≤ c * lineRate b m P P e := by
  induction e with
  | _ u v =>
    have hcP : 0 ≤ c * P := mul_nonneg hc hP
    rw [lineRate_mk, lineRate_mk]
    split_ifs
    · subst hp; linarith
    · unfold dirRate
      split_ifs <;> subst hp <;> linarith
    · simp

/-- Products over the directions. -/
theorem prod_directions (f : ℤ × ℤ × ℤ → ℝ) :
    ∏ x ∈ directions b, f x =
      (f (orient b (0, 1, 0)) * f (orient b (-(0, 1, 0)))) *
      (f (orient b (1, 0, 0)) * f (orient b (-(1, 0, 0)))) *
      (f (orient b (0, 0, 1)) * f (orient b (-(0, 0, 1)))) *
      (f (orient b (1, 0, 1)) * f (orient b (-(1, 0, 1)))) *
      (f (orient b (1, -1, 1)) * f (orient b (-(1, -1, 1)))) *
      (f (orient b (1, 1, 0)) * f (orient b (-(1, 1, 0)))) := by
  have hinj : Function.Injective (orient b) := Function.LeftInverse.injective (orient_orient b)
  rw [directions, prod_image fun x _ y _ h => hinj h, prod_union (by decide),
    prod_image fun x _ y _ h => neg_injective h]
  simp only [positiveDirections]
  repeat rw [prod_insert (by decide)]
  rw [prod_singleton, prod_singleton]
  ring

/-- The weight of a link of direction `x` at the threshold, times the value of `τ`. -/
noncomputable def stepWeight (b : CheckBasis) (x : ℤ × ℤ × ℤ) : ℝ :=
  (234 / 10000 + dirWeight (orient b x) * (1 / 430000) / (234 / 10000) ^ 2) * (284 / 100)

theorem stepWeight_nonneg (x : ℤ × ℤ × ℤ) : 0 ≤ stepWeight b x := by
  have := (dirWeight_mem (orient b x)).1
  unfold stepWeight
  positivity

/-- **The criterion of the branching process** at a vertex with all twelve links. -/
theorem prod_erase_stepWeight_le {x₀ : ℤ × ℤ × ℤ} (hx₀ : x₀ ∈ directions b) :
    ∏ x ∈ (directions b).erase x₀, (1 + stepWeight b x) ≤ 284 / 100 := by
  have h1 : 1 + stepWeight b x₀ ≥
      1 + (234 / 10000 + 8 / 15 * (1 / 430000) / (234 / 10000) ^ 2) * (284 / 100) := by
    have := (dirWeight_mem (orient b x₀)).1
    unfold stepWeight
    gcongr
  have h2 : ∏ x ∈ directions b, (1 + stepWeight b x) ≤ 284 / 100 *
      (1 + (234 / 10000 + 8 / 15 * (1 / 430000) / (234 / 10000) ^ 2) * (284 / 100)) := by
    rw [prod_directions]
    simp only [stepWeight, orient_orient]
    simp only [dirWeight]
    norm_num
  rw [← mul_prod_erase _ _ hx₀] at h2
  have h3 : 0 ≤ ∏ x ∈ (directions b).erase x₀, (1 + stepWeight b x) :=
    prod_nonneg fun x _ => add_nonneg zero_le_one (stepWeight_nonneg x)
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  have h5 : (0 : ℝ) < 1 + (234 / 10000 + 8 / 15 * (1 / 430000) / (234 / 10000) ^ 2) *
      (284 / 100) := by norm_num
  nlinarith

/-! ### Depolarizing noise: the threshold -/

/-- The rate of a link at the threshold `P = 1/430000`. -/
noncomputable def sharpRate (b : CheckBasis) (m T : ℕ) (e : (matchingGraph b m T).Edge) : ℝ :=
  (matchingGraph b m T).boundaryFactor 2 e.val * lineRate b m (1 / 430000) (1 / 430000) e.val

theorem boundaryFactor_mem (e : Sym2 (ℤ × ℤ × ℤ)) :
    1 ≤ (matchingGraph b m T).boundaryFactor 2 e ∧
      (matchingGraph b m T).boundaryFactor 2 e ≤ 2 := by
  unfold MatchingGraph.boundaryFactor
  split_ifs <;> norm_num

theorem sharpRate_nonneg (e : (matchingGraph b m T).Edge) : 0 ≤ sharpRate b m T e :=
  mul_nonneg (zero_le_one.trans (boundaryFactor_mem _).1)
    (lineRate_nonneg (by norm_num) (by norm_num) _)

open Classical in
/-- The value of `τ`: `1` at the open vertices and `2.84` at the detectors. -/
noncomputable def sharpTau (b : CheckBasis) (m T : ℕ) (v : (matchingGraph b m T).Vertex) : ℝ :=
  if (matchingGraph b m T).IsOpen v then 1 else 284 / 100

theorem sharpTau_mem (v : (matchingGraph b m T).Vertex) :
    1 ≤ sharpTau b m T v ∧ sharpTau b m T v ≤ 284 / 100 := by
  unfold sharpTau
  split_ifs <;> norm_num

/-- The direction of a link seen from `v`. -/
noncomputable def linkDir (v : (matchingGraph b m T).Vertex) (e : (matchingGraph b m T).Edge) :
    ℤ × ℤ × ℤ := (UnionFind.otherEnd (matchingGraph b m T).ends e v).val - v.val

theorem linkDir_mem {v : (matchingGraph b m T).Vertex} {e : (matchingGraph b m T).Edge}
    (he : UnionFind.Inc (matchingGraph b m T).ends e v) : linkDir v e ∈ directions b := by
  obtain ⟨μ, hμ⟩ := MatchingGraph.mem_links.1 e.property
  rw [MatchingGraph.eq_mk_otherEnd e he] at hμ
  exact sub_mem_directions hμ

theorem eq_mk_linkDir {v : (matchingGraph b m T).Vertex} {e : (matchingGraph b m T).Edge}
    (he : UnionFind.Inc (matchingGraph b m T).ends e v) :
    e.val = s(v.val, v.val + linkDir v e) := by
  rw [MatchingGraph.eq_mk_otherEnd e he, linkDir, add_sub_cancel]

/-- The weight of a link at a detector is at most that of its direction. A link to an open vertex
may have twice the rate, but nothing is attached to an open vertex. -/
theorem weight_le_stepWeight {v : (matchingGraph b m T).Vertex}
    (hv : ¬ (matchingGraph b m T).IsOpen v) {e : (matchingGraph b m T).Edge}
    (he : UnionFind.Inc (matchingGraph b m T).ends e v) :
    (234 / 10000 + sharpRate b m T e / (234 / 10000) ^ 2) *
      sharpTau b m T (UnionFind.otherEnd (matchingGraph b m T).ends e v) ≤
      stepWeight b (linkDir v e) := by
  have hL : lineRate b m (1 / 430000) (1 / 430000) e.val ≤
      dirWeight (orient b (linkDir v e)) * (1 / 430000) := by
    rw [eq_mk_linkDir he]
    exact lineRate_add_le (by norm_num) _ _
  have hL0 : 0 ≤ lineRate b m (1 / 430000) (1 / 430000) e.val :=
    lineRate_nonneg (by norm_num) (by norm_num) _
  have hbf := (boundaryFactor_mem (b := b) (m := m) (T := T) e.val).2
  unfold sharpRate stepWeight sharpTau
  set L := lineRate b m (1 / 430000) (1 / 430000) e.val
  split_ifs with hu
  · have h1 := mul_le_mul_of_nonneg_right hbf hL0
    rw [div_eq_mul_inv, div_eq_mul_inv (dirWeight _ * _)]
    norm_num at h1 hL hL0 ⊢
    linarith
  · have h1 : (matchingGraph b m T).boundaryFactor 2 e.val = 1 := by
      unfold MatchingGraph.boundaryFactor
      refine ite_eq_right ?_
      rintro ⟨x, hx, hxO⟩
      rw [MatchingGraph.eq_mk_otherEnd e he, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hv hxO
      · exact hu hxO
    rw [h1, one_mul]
    gcongr

open Classical in
/-- **The criterion of the branching process on the detector graph.** -/
theorem sharp_criterion (v : (matchingGraph b m T).Vertex)
    (hv : ¬ (matchingGraph b m T).IsOpen v) (e₀ : (matchingGraph b m T).Edge)
    (he₀ : UnionFind.Inc (matchingGraph b m T).ends e₀ v) :
    ∏ e with UnionFind.Inc (matchingGraph b m T).ends e v ∧ e ≠ e₀,
      (1 + (234 / 10000 + sharpRate b m T e / (234 / 10000) ^ 2) *
        sharpTau b m T (UnionFind.otherEnd (matchingGraph b m T).ends e v)) ≤
      sharpTau b m T v := by
  have hτ : sharpTau b m T v = 284 / 100 := ite_eq_right hv
  rw [hτ]
  have hinj : ∀ e e' : (matchingGraph b m T).Edge,
      UnionFind.Inc (matchingGraph b m T).ends e v →
      UnionFind.Inc (matchingGraph b m T).ends e' v → linkDir v e = linkDir v e' → e = e' :=
    fun e e' h h' heq => Subtype.ext (by rw [eq_mk_linkDir h, eq_mk_linkDir h', heq])
  have h0 : ∀ x, 0 ≤ 1 + stepWeight b x := fun x => add_nonneg zero_le_one (stepWeight_nonneg x)
  calc _ ≤ ∏ e with UnionFind.Inc (matchingGraph b m T).ends e v ∧ e ≠ e₀,
          (1 + stepWeight b (linkDir v e)) := by
        refine prod_le_prod₀ (fun e _ => add_nonneg zero_le_one (mul_nonneg (add_nonneg
          (by norm_num) (div_nonneg (sharpRate_nonneg e) (by norm_num)))
          (zero_le_one.trans (sharpTau_mem _).1))) fun e he => ?_
        exact add_le_add le_rfl (weight_le_stepWeight hv (mem_filter.1 he).2.1)
    _ = ∏ x ∈ (univ.filter fun e => UnionFind.Inc (matchingGraph b m T).ends e v ∧ e ≠ e₀).image
          (linkDir v), (1 + stepWeight b x) := by
        rw [prod_image]
        exact fun e he e' he' h =>
          hinj e e' (mem_filter.1 he).2.1 (mem_filter.1 he').2.1 h
    _ ≤ ∏ x ∈ (directions b).erase (linkDir v e₀), (1 + stepWeight b x) := by
        refine prod_le_prod_of_subset_of_one_le₀ (fun x hx => ?_) (fun x _ => h0 x)
          fun x _ _ => le_add_of_nonneg_right (stepWeight_nonneg x)
        obtain ⟨e, he, rfl⟩ := mem_image.1 hx
        obtain ⟨-, h1, h2⟩ := mem_filter.1 he
        exact mem_erase.2 ⟨fun h => h2 (hinj e e₀ h1 he₀ h), linkDir_mem h1⟩
    _ ≤ _ := prod_erase_stepWeight_le (linkDir_mem he₀)

open UnionFind in
/-- **The count of the witnesses under circuit-level depolarizing noise.** Every operation of the
printed circuit fails with probability `p ≤ 1/430000` (with probability `h ≤ p` in the steps with
Hadamard gates). Let `R` be an event for the links such that every set of links in `R` contains a
set `A` with `k ≤ 2 |A|` that lies in a connected set with at most `2 |A| + 1 + j` further links.
Then `R` has probability at most `200 (T + 2) d² 43 ^ j √(430000 p) ^ k`, with `d = m + 1`. -/
theorem depolarizing_witness_le (hm : 1 ≤ m) {R : Finset (matchingGraph b m T).Edge → Prop}
    {k j : ℕ}
    (hR : ∀ Φ, R Φ → ∃ W A, (edgeGraph (matchingGraph b m T).ends
      (matchingGraph b m T).IsOpen).IsConnectedFinset W ∧ A ⊆ W ∧ A ⊆ Φ ∧
      k ≤ 2 * #A ∧ #(W \ A) ≤ 2 * #A + 1 + j)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 430000) (hh : 0 ≤ h) (hhp : h ≤ p) :
    eventProb (pushWeight (matchingGraph b m T).edgeLab
        ((circuit b m T).depolWeight (strength p h))) R ≤
      200 * (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 * 43 ^ j * √(p * 430000) ^ k := by
  classical
  have hy1 : √(p * 430000) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsq : √(p * 430000) ^ 2 = p * 430000 := Real.sq_sqrt (by positivity)
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp0 hh) fun n => by
    unfold strength; split_ifs <;> linarith
  have h1 := prob_le_of_sharp_witness (ends := (matchingGraph b m T).ends)
    (O := (matchingGraph b m T).IsOpen) hR
    (hw.pushWeight (matchingGraph b m T).edgeLab) (Real.sqrt_nonneg (p * 430000)) hy1
    (Q := sharpRate b m T) sharpRate_nonneg (fun e => ?_) (a := 234 / 10000) (by norm_num)
    (by norm_num) (τ := sharpTau b m T) (fun v => (sharpTau_mem v).1) sharp_criterion
  swap
  · rw [MatchingGraph.linkRate_edgeLab, hsq, sharpRate, mul_left_comm]
    exact (rate_le hp0 hh hm e.val).trans (mul_le_mul_of_nonneg_left
      (lineRate_le_mul (by norm_num) (by positivity) hhp (by ring) _)
      (zero_le_one.trans (boundaryFactor_mem _).1))
  refine h1.trans ?_
  -- the weight of one link
  have h2 : ∀ e : (matchingGraph b m T).Edge,
      (234 / 10000 + sharpRate b m T e / (234 / 10000) ^ 2) *
        (sharpTau b m T ((matchingGraph b m T).ends e).1 *
          sharpTau b m T ((matchingGraph b m T).ends e).2) ≤ 518 / 1000 := by
    intro e
    have h3 : sharpRate b m T e ≤ 2 * (72 / 15 * (1 / 430000)) := by
      refine mul_le_mul (boundaryFactor_mem _).2 ?_ (lineRate_nonneg (by norm_num) (by norm_num) _)
        zero_le_two
      have he : UnionFind.Inc (matchingGraph b m T).ends e ((matchingGraph b m T).ends e).1 :=
        Or.inl rfl
      rw [eq_mk_linkDir he]
      exact (lineRate_add_le (by norm_num) _ _).trans
        (mul_le_mul_of_nonneg_right (dirWeight_mem _).2 (by norm_num))
    obtain ⟨h4, h5⟩ := sharpTau_mem (b := b) (m := m) (T := T) ((matchingGraph b m T).ends e).1
    obtain ⟨h6, h7⟩ := sharpTau_mem (b := b) (m := m) (T := T) ((matchingGraph b m T).ends e).2
    have h8 := sharpRate_nonneg e
    calc _ ≤ ((234 : ℝ) / 10000 + 2 * (72 / 15 * (1 / 430000)) / (234 / 10000) ^ 2) *
          (284 / 100 * (284 / 100)) := by gcongr
      _ ≤ 518 / 1000 := by norm_num
  have h3 := sum_le_card_nsmul univ _ _ fun e (_ : e ∈ univ) => h2 e
  rw [card_univ, Fintype.card_coe, nsmul_eq_mul] at h3
  have h4 := card_links_div_le (b := b) (T := T) hm
  have h5 : (0 : ℝ) ≤ (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have h6 : 0 ≤ √(p * 430000) ^ k := by positivity
  have h7 : ((234 / 10000 : ℝ) ^ (j + 1))⁻¹ ≤ 10000 / 234 * 43 ^ j := by
    rw [← inv_pow, pow_succ', inv_div]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
      (by norm_num)
  have h8 : (0 : ℝ) ≤ 43 ^ j := by positivity
  have h9 : (#(matchingGraph b m T).links : ℝ) * (518 / 1000) / (234 / 10000) ≤
      200 * (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    norm_num at h4 h5 ⊢
    linarith
  calc _ ≤ √(p * 430000) ^ k / (234 / 10000) ^ (j + 1) *
        ((#(matchingGraph b m T).links : ℝ) * (518 / 1000)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (#(matchingGraph b m T).links : ℝ) * (518 / 1000) * ((234 / 10000 : ℝ) ^ (j + 1))⁻¹ *
        √(p * 430000) ^ k := by ring
    _ ≤ (#(matchingGraph b m T).links : ℝ) * (518 / 1000) * (10000 / 234 * 43 ^ j) *
        √(p * 430000) ^ k := by gcongr
    _ = (#(matchingGraph b m T).links : ℝ) * (518 / 1000) / (234 / 10000) * 43 ^ j *
        √(p * 430000) ^ k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 h8) h6

/-- **A usable threshold for union-find under circuit-level depolarizing noise.** Every preparation,
waiting qubit, gate and measurement of the printed circuit fails with probability
`p ≤ 1/430000 ≈ 2.3 · 10⁻⁶` (with probability `h ≤ p` in the steps with Hadamard gates). The
probability that the fault set contains an error `f` and heralded faults `ε` for which the
union-find decoder flips the logical operator is at most `200 (T + 2) d² √(430000 p) ^ (d - 1)`,
with `d = m + 1`. -/
theorem depolarizing_unionFind_sharp_le (hm : 1 ≤ m) {dec : ErasureDecoder (problem b m T)}
    (hdec : ∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec.decode ε⟩) {p h : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 430000) (hh : 0 ≤ h) (hhp : h ≤ p) :
    eventProb ((circuit b m T).depolWeight (strength p h))
        (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        (problem b m T).L *ᵥ (f + dec.decode ε ((problem b m T).H *ᵥ f)) ≠ 0) ≤
      200 * (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 * √(p * 430000) ^ m := by
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp0 hh) fun n => by
    unfold strength; split_ifs <;> linarith
  refine (MatchingGraph.eventProb_unionFind_le hdec hw.nonneg).trans ?_
  have h1 := depolarizing_witness_le (b := b) (T := T) hm (UnionFind.fails_sharp_witness
    (d := m + 1) mem_trivialSpace
    (Or.inr fun x _ hx => MatchingGraph.mem_trivialSpace_of_avoids hx)) hp0 hp hh hhp
  simpa using h1

/-- **The output law of the noisy circuit under depolarizing noise**, decoded by union-find: the
corrected logical operator is within `200 (T + 2) d² √(430000 p) ^ (d - 1)` of its noiseless value.
-/ theorem tvDist_memoryLaw_unionFind_sharp_le (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec) {p h : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 430000) (hh : 0 ≤ h) (hhp : h ≤ p) :
    tvDist (memoryLaw p h dec) (delta (some 0)) ≤
      200 * (T + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 * √(p * 430000) ^ m := by
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  exact (tvDist_memoryLaw_le hp0 hp1 hh (hhp.trans hp1) hdec.isConsistent).trans
    (failProb_le_of_forall hdec
      (isLocationStochastic_depolWeight (b := b) (m := m) (T := T) hp0 hp1 hh hhp).nonneg
      fun _ h' => depolarizing_unionFind_sharp_le hm h' hp0 hp hh hhp)

end FowlerCircuit
