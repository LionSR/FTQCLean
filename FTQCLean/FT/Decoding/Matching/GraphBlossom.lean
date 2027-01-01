/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.DecoderReduction
import FTQCLean.FT.Decoding.Matching.WeightedMatching

/-!
# Minimum-weight and weighted matching via Edmonds' blossom algorithm on lattice matching graphs

`MatchingGraph P V` (`FTQCLean.FT.Decoding.Matching.WeightedMatching`) places the detectors of a
distance problem `P` at vertices `G.pos d` of `V` with boundary vertex sets `G.A` and `G.B`, and
assigns each fault `μ` a link `G.lab μ : Option (Sym2 V)`. When `G.pos` is injective and every fault
with a link carries a positive integer weight `wt μ > 0`, subdividing each link edge into a path of
`wt μ` unit edges turns `G` into a finite unweighted graph with open boundary vertices
(`G.A ∪ G.B`) whose internal subdivision vertices are closed (non-open).

Any chain on the subdivided graph whose relative boundary vanishes on all internal subdivision
vertices is constant along each subdivided edge, so chains on `G` matching a detector syndrome `σ`
correspond bijectively to chains on the subdivided graph matching the lifted syndrome, with Hamming
weight equal to the integer-weighted cost `∑_{μ : w μ ≠ 0} wt μ`. Running Edmonds' blossom
algorithm (`Blossom.algorithm_correct`) on the corrected boundary graph
(`Edmonds.boundaryGraph`, `MatchingDecoder.chainOf_blossom_minimum`) therefore yields:

* a concrete integer-weighted minimum-cost decoder (`MatchingGraph.weightedBlossomDecoder`,
  `MatchingGraph.isMinCost_weightedBlossomDecoder`);
* a minimum-cost decoder for logarithmic link costs `-log (α ^ wt μ)` for any base `0 < α < 1`
  (`MatchingGraph.isMinCost_linkCost_weightedBlossomDecoder`);
* as the special case `wt = 1`, a unit-weight minimum-cost decoder (`MatchingGraph.blossomDecoder`,
  `MatchingGraph.isMinCost_blossomDecoder`).

## Main definitions

* `MatchingGraph.natCost`, `MatchingGraph.unitCost`: positive-integer and unit link costs.
* `MatchingGraph.weightedBlossomDecoder`, `MatchingGraph.blossomDecoder`: concrete decoders built
  from terminal runs of Edmonds' blossom algorithm on the corrected boundary graph.

## Main statements

* `MatchingGraph.weightedBlossom_minimum`: every terminal run of Edmonds' blossom algorithm on the
  subdivided boundary graph returns a minimum-cost consistent correction.
* `MatchingGraph.isMinCost_weightedBlossomDecoder`: `G.weightedBlossomDecoder wt hwt` is a
  minimum-cost decoder for `G.natCost wt`.
* `MatchingGraph.isMinCost_linkCost_weightedBlossomDecoder`: `G.weightedBlossomDecoder wt hwt` is
  a minimum-cost decoder for `G.linkCost ε` whenever `ε e = α ^ wt μ` with `0 < α < 1`.
* `MatchingGraph.isMinCost_blossomDecoder`, `MatchingGraph.isMinCost_blossomDecoder_elim`:
  `G.blossomDecoder` is a minimum-cost decoder for unit link costs.

Source: A. G. Fowler, *Proof of finite surface code threshold for matching*, arXiv:1206.0800v2;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft, §17.2.1–§17.2.2;
E. Dennis, A. Kitaev, A. Landahl and J. Preskill, arXiv:quant-ph/0110143, §5.1.
-/

open Finset Matrix Edmonds Peeling MatchingDecoder

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} (G : MatchingGraph P V)

/-! ### Link costs -/

/-- Integer link cost: `wt μ` for faults that carry a link, `0` for faults without effect. -/
def natCost (wt : ι → ℕ) (μ : ι) : ℝ := if (G.lab μ).isSome then (wt μ : ℝ) else 0

/-- The unit link cost: `1` for faults that carry a link, `0` for faults without effect. -/
def unitCost (μ : ι) : ℝ := G.natCost (fun _ => 1) μ

theorem unitCost_eq_elim (μ : ι) : G.unitCost μ = (G.lab μ).elim 0 fun _ => 1 := by
  unfold unitCost natCost
  cases G.lab μ <;> simp

theorem linkCost_eq_mul_natCost {wt : ι → ℕ} {α : ℝ} {ε : Sym2 V → ℝ}
    (hε : ∀ μ e, G.lab μ = some e → ε e = α ^ wt μ) (μ : ι) :
    G.linkCost ε μ = (-Real.log α) * G.natCost wt μ := by
  unfold linkCost natCost
  cases hμ : G.lab μ with
  | none => simp
  | some e =>
    simp only [Option.elim_some, Option.isSome_some, ite_true, hε μ e hμ, Real.log_pow]
    ring

/-! ### Subdivided finite boundary graph -/

namespace BlossomBridge

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} (G : MatchingGraph P V)

open Classical in
/-- All vertices of `V` that are detector positions or endpoints of a link. -/
noncomputable def vertSet : Finset V :=
  univ.image G.pos ∪ univ.biUnion fun μ => (G.lab μ).toFinset.biUnion Sym2.toFinset

/-- The finite base vertex type of `G`. -/
abbrev BaseVert := {v : V // v ∈ vertSet G}

/-- The finite base edge type of `G`: faults carrying a link. -/
abbrev BaseEdge := {μ : ι // (G.lab μ).isSome}

/-- The open (boundary) base vertices of `G`. -/
def baseOpen (v : BaseVert G) : Prop := v.val ∈ G.A ∪ G.B

theorem pos_mem_vertSet (d : Con) : G.pos d ∈ vertSet G := by
  classical
  unfold vertSet
  exact mem_union_left _ (mem_image_of_mem G.pos (mem_univ d))

/-- A detector as a vertex of `BaseVert G`. -/
noncomputable def detVert (d : Con) : BaseVert G := ⟨G.pos d, pos_mem_vertSet G d⟩

theorem mem_vertSet_of_mem_lab {μ : ι} {e : Sym2 V} (h : G.lab μ = some e) {v : V} (hv : v ∈ e) :
    v ∈ vertSet G := by
  classical
  unfold vertSet
  refine mem_union_right _ (mem_biUnion.2 ⟨μ, mem_univ μ, mem_biUnion.2 ⟨e, ?_, ?_⟩⟩)
  · simp [h]
  · exact Sym2.mem_toFinset.2 hv

/-- The link of a base edge `e`. -/
def edgeLink (e : BaseEdge G) : Sym2 V := Option.get (G.lab e.val) e.property

theorem lab_eq_some_edgeLink (e : BaseEdge G) : G.lab e.val = some (edgeLink G e) :=
  (Option.some_get e.property).symm

/-- The endpoints of a base edge in `BaseVert G`. -/
noncomputable def baseEnds (e : BaseEdge G) : BaseVert G × BaseVert G :=
  let p := Quot.out (edgeLink G e)
  have hp : s(p.1, p.2) = edgeLink G e := Quot.out_eq (edgeLink G e)
  (⟨p.1, mem_vertSet_of_mem_lab G (lab_eq_some_edgeLink G e) (hp ▸ Sym2.mem_mk_left p.1 p.2)⟩,
   ⟨p.2, mem_vertSet_of_mem_lab G (lab_eq_some_edgeLink G e) (hp ▸ Sym2.mem_mk_right p.1 p.2)⟩)

theorem mark_baseEnds_eq_incidence [DecidableEq (BaseVert G)] (e : BaseEdge G) (v : BaseVert G) :
    EndpointPairing.mark (baseEnds G e).1 (baseEnds G e).2 v =
      (edgeLink G e).incidence {v.val} := by
  classical
  set p := Quot.out (edgeLink G e)
  have hp : s(p.1, p.2) = edgeLink G e := Quot.out_eq (edgeLink G e)
  have h1 : (baseEnds G e).1.val = p.1 := rfl
  have h2 : (baseEnds G e).2.val = p.2 := rfl
  rw [← hp, Sym2.incidence_mk]
  change (Pi.single (baseEnds G e).1 (1 : F2) : BaseVert G → F2) v +
    (Pi.single (baseEnds G e).2 (1 : F2) : BaseVert G → F2) v = _
  simp only [Pi.single_apply, Set.mem_singleton_iff, Subtype.ext_iff, h1, h2, eq_comm]

/-- Restrict a fault vector to the base edges of `G`. -/
def restrictEdge (w : ι → F2) : BaseEdge G → F2 := fun e => w e.val

/-- Extend a base-edge vector by `0` on faults without a link. -/
def extendEdge (w : BaseEdge G → F2) : ι → F2 :=
  fun μ => if h : (G.lab μ).isSome then w ⟨μ, h⟩ else 0

theorem restrictEdge_extendEdge (w : BaseEdge G → F2) :
    restrictEdge G (extendEdge G w) = w := by
  funext ⟨μ, h⟩
  simp [restrictEdge, extendEdge, h]

theorem sum_baseEdge {M : Type*} [AddCommMonoid M] (f : ι → M)
    (h0 : ∀ μ, G.lab μ = none → f μ = 0) :
    ∑ e : BaseEdge G, f e.val = ∑ μ : ι, f μ := by
  classical
  rw [← Finset.sum_subset (subset_univ (univ.filter fun μ : ι => (G.lab μ).isSome))]
  · refine Finset.sum_nbij Subtype.val (fun e _ => by simp [e.property])
      (fun _ _ _ _ h => Subtype.ext h) (fun μ hμ => ⟨⟨μ, by simpa using hμ⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  · intro μ _ hμ
    refine h0 μ ?_
    cases h : G.lab μ with
    | none => rfl
    | some _ => simp [h] at hμ

open Classical in
/-- Lift a detector syndrome `σ : Con → F2` to `BaseVert G → F2`, vanishing on open vertices. -/
noncomputable def liftBaseSyn (σ : Con → F2) : BaseVert G → F2 :=
  fun v => if h : ∃ d, G.pos d = v.val then σ h.choose else 0

theorem liftBaseSyn_detVert (hpos : Function.Injective G.pos) (σ : Con → F2) (d : Con) :
    liftBaseSyn G σ (detVert G d) = σ d := by
  have hex : ∃ d', G.pos d' = (detVert G d).val := ⟨d, rfl⟩
  simp only [liftBaseSyn, dite_eq_left hex]
  exact congrArg σ (hpos hex.choose_spec)

theorem exists_pos_of_not_baseOpen {v : BaseVert G} (hv : ¬ baseOpen G v) :
    ∃ d, G.pos d = v.val := by
  classical
  have hmem := v.property
  unfold vertSet at hmem
  rw [mem_union] at hmem
  rcases hmem with himg | hbi
  · obtain ⟨d, -, hd⟩ := mem_image.1 himg
    exact ⟨d, hd⟩
  · obtain ⟨μ, -, hμ⟩ := mem_biUnion.1 hbi
    obtain ⟨e, he, hve⟩ := mem_biUnion.1 hμ
    have hlab : G.lab μ = some e := by simpa using he
    have hA : v.val ∉ G.A := fun h => hv (Or.inl h)
    have hB : v.val ∉ G.B := fun h => hv (Or.inr h)
    exact G.interior μ e hlab v.val (Sym2.mem_toFinset.1 hve) hA hB

theorem not_exists_pos_of_baseOpen {v : BaseVert G} (hv : baseOpen G v) :
    ¬ ∃ d, G.pos d = v.val := by
  rintro ⟨d, hd⟩
  exact G.pos_notMem d (hd ▸ hv)

theorem relBd_restrictEdge [DecidableEq (BaseVert G)] [DecidablePred (baseOpen G)]
    (hpos : Function.Injective G.pos) (w : ι → F2) :
    relBd (baseEnds G) (baseOpen G) (restrictEdge G w) = liftBaseSyn G (P.H *ᵥ w) := by
  classical
  funext v
  rw [relBd_apply]
  by_cases ho : baseOpen G v
  · rw [ite_eq_left ho]
    simp only [liftBaseSyn, dite_eq_right (not_exists_pos_of_baseOpen G ho)]
  · rw [ite_eq_right ho]
    have hex := exists_pos_of_not_baseOpen G ho
    set d := hex.choose
    have hd : G.pos d = v.val := hex.choose_spec
    have hdet : detVert G d = v := Subtype.ext hd
    rw [← hdet, liftBaseSyn_detVert G hpos, hdet]
    rw [Matrix.mulVec, dotProduct, ← sum_baseEdge G (fun μ => P.H d μ * w μ)
      (fun μ h => by rw [G.H_eq d μ, h]; simp)]
    refine sum_congr rfl fun e _ => ?_
    rw [G.H_eq d e.val, hd, lab_eq_some_edgeLink G e, Option.elim_some,
      ← mark_baseEnds_eq_incidence G e v, mul_comm, restrictEdge]

/-! #### Edge subdivision for positive integer weights -/

/-- Vertices of the subdivided graph: base vertices plus `wt e - 1` internal vertices per edge. -/
abbrev SubVert (wt : ι → ℕ) := BaseVert G ⊕ Σ e : BaseEdge G, Fin (wt e.val - 1)

/-- Edges of the subdivided graph: `wt e` unit edges per base edge `e`. -/
abbrev SubEdge (wt : ι → ℕ) := Σ e : BaseEdge G, Fin (wt e.val)

/-- Open vertices of the subdivided graph: only the open base vertices; internal vertices are
closed. -/
def subOpen (wt : ι → ℕ) : SubVert G wt → Prop
  | .inl v => baseOpen G v
  | .inr _ => False

/-- The `j`-th vertex along the subdivided path of base edge `e` (`0 ≤ j ≤ wt e`). -/
noncomputable def node (wt : ι → ℕ) (e : BaseEdge G) (j : ℕ) : SubVert G wt :=
  if _h0 : j = 0 then Sum.inl (baseEnds G e).1
  else if _hj : j < wt e.val then Sum.inr ⟨e, ⟨j - 1, by omega⟩⟩
  else Sum.inl (baseEnds G e).2

/-- The endpoints of a subdivided edge. -/
noncomputable def subEnds (wt : ι → ℕ) (se : SubEdge G wt) : SubVert G wt × SubVert G wt :=
  (node G wt se.1 se.2.val, node G wt se.1 (se.2.val + 1))

theorem node_zero (wt : ι → ℕ) (e : BaseEdge G) :
    node G wt e 0 = Sum.inl (baseEnds G e).1 := by
  simp [node]

theorem node_top {wt : ι → ℕ} (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ) (e : BaseEdge G) :
    node G wt e (wt e.val) = Sum.inl (baseEnds G e).2 := by
  have hpos : 0 < wt e.val := hwt e.val e.property
  simp [node, hpos.ne']

/-- Telescoping of `EndpointPairing.mark` along a path of `n` consecutive steps in `F2`. -/
theorem sum_mark_chain {α : Type*} [DecidableEq α] (f : ℕ → α) (n : ℕ) (x : α) :
    ∑ i : Fin n, EndpointPairing.mark (f i.val) (f (i.val + 1)) x =
      EndpointPairing.mark (f 0) (f n) x := by
  induction n with
  | zero => simp [EndpointPairing.mark, CharTwo.add_self_eq_zero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [EndpointPairing.mark, Pi.add_apply]
    rw [add_assoc, ← add_assoc ((Pi.single (f k) (1 : F2) : α → F2) x),
      CharTwo.add_self_eq_zero, zero_add]

/-- Lift a base-edge chain to the subdivided graph by assigning `w e` to all `wt e` pieces. -/
def liftChain (wt : ι → ℕ) (w : BaseEdge G → F2) : SubEdge G wt → F2 := fun se => w se.1

/-- Project a subdivided chain back to base edges via its first piece on each base edge. -/
def projChain {wt : ι → ℕ} (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    (c : SubEdge G wt → F2) : BaseEdge G → F2 :=
  fun e => c ⟨e, ⟨0, hwt e.val e.property⟩⟩

/-- Lift a detector syndrome to the subdivided graph (zero on open and internal vertices). -/
noncomputable def liftSubSyn (wt : ι → ℕ) (σ : Con → F2) : SubVert G wt → F2
  | .inl v => liftBaseSyn G σ v
  | .inr _ => 0

theorem relBd_liftChain {wt : ι → ℕ} [DecidableEq (SubVert G wt)] [DecidablePred (subOpen G wt)]
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    (hpos : Function.Injective G.pos) (w : ι → F2) :
    relBd (subEnds G wt) (subOpen G wt) (liftChain G wt (restrictEdge G w)) =
      liftSubSyn G wt (P.H *ᵥ w) := by
  classical
  funext x
  rw [relBd_apply]
  have hbd :
      ∑ se : SubEdge G wt, liftChain G wt (restrictEdge G w) se *
          EndpointPairing.mark (subEnds G wt se).1 (subEnds G wt se).2 x =
      ∑ e : BaseEdge G, restrictEdge G w e *
        EndpointPairing.mark (Sum.inl (baseEnds G e).1 : SubVert G wt)
          (Sum.inl (baseEnds G e).2) x := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun e _ => ?_
    simp only [liftChain, subEnds, ← mul_sum, sum_mark_chain, node_zero, node_top G hwt]
  cases x with
  | inr y =>
    have hno : ¬ subOpen G wt (Sum.inr y) := id
    rw [ite_eq_right hno, hbd, liftSubSyn]
    refine sum_eq_zero fun e _ => ?_
    simp [EndpointPairing.mark]
  | inl v =>
    have hbase := congrFun (relBd_restrictEdge G hpos w) v
    rw [relBd_apply] at hbase
    rw [liftSubSyn, ← hbase]
    by_cases ho : baseOpen G v
    · rw [ite_eq_left (show subOpen G wt (Sum.inl v) from ho), ite_eq_left ho]
    · rw [ite_eq_right (show ¬ subOpen G wt (Sum.inl v) from ho), ite_eq_right ho, hbd]
      refine sum_congr rfl fun e _ => ?_
      congr 1
      simp [EndpointPairing.mark, Pi.single_apply]

theorem node_eq_inr_iff {wt : ι → ℕ} (e e' : BaseEdge G) (j : ℕ) (k : Fin (wt e.val - 1)) :
    node G wt e' j = Sum.inr ⟨e, k⟩ ↔ e' = e ∧ j = k.val + 1 := by
  unfold node
  split_ifs with h0 hj
  · simp only [false_iff, not_and]
    rintro rfl
    omega
  · simp only [Sum.inr.injEq, Sigma.mk.inj_iff]
    constructor
    · rintro ⟨rfl, hk⟩
      have hval : j - 1 = k.val := by
        simpa [Fin.ext_iff] using eq_of_heq hk
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, heq_of_eq (Fin.ext (by simp))⟩
  · simp only [false_iff, not_and]
    rintro rfl
    omega

/-- Any subdivided chain whose relative boundary vanishes on all internal vertices is constant along
every subdivided base edge, hence equals the lift of its projection. -/
theorem eq_liftChain_projChain {wt : ι → ℕ}
    [DecidableEq (SubVert G wt)] [DecidablePred (subOpen G wt)]
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    {c : SubEdge G wt → F2}
    (hc : ∀ e (k : Fin (wt e.val - 1)),
      relBd (subEnds G wt) (subOpen G wt) c (Sum.inr ⟨e, k⟩) = 0) :
    c = liftChain G wt (projChain G hwt c) := by
  classical
  have hstep : ∀ (e : BaseEdge G) (k : ℕ) (hk : k + 1 < wt e.val),
      c ⟨e, ⟨k + 1, hk⟩⟩ = c ⟨e, ⟨k, by omega⟩⟩ := by
    intro e k hk
    have h0 := hc e ⟨k, by omega⟩
    rw [relBd_apply, ite_eq_right (show ¬ subOpen G wt (Sum.inr ⟨e, ⟨k, by omega⟩⟩) from id),
      Fintype.sum_sigma] at h0
    have houter :
        ∑ e' : BaseEdge G, ∑ i : Fin (wt e'.val),
          c ⟨e', i⟩ * EndpointPairing.mark (subEnds G wt ⟨e', i⟩).1 (subEnds G wt ⟨e', i⟩).2
            (Sum.inr ⟨e, ⟨k, by omega⟩⟩) =
        ∑ i : Fin (wt e.val),
          c ⟨e, i⟩ * EndpointPairing.mark (node G wt e i.val) (node G wt e (i.val + 1))
            (Sum.inr ⟨e, ⟨k, by omega⟩⟩) := by
      refine sum_eq_single e (fun e' _ he' => sum_eq_zero fun i _ => ?_)
        (fun h => absurd (mem_univ e) h)
      have h1 : node G wt e' i.val ≠ Sum.inr ⟨e, ⟨k, by omega⟩⟩ := fun h =>
        he' ((node_eq_inr_iff G e e' i.val ⟨k, by omega⟩).1 h).1
      have h2 : node G wt e' (i.val + 1) ≠ Sum.inr ⟨e, ⟨k, by omega⟩⟩ := fun h =>
        he' ((node_eq_inr_iff G e e' (i.val + 1) ⟨k, by omega⟩).1 h).1
      simp [subEnds, EndpointPairing.mark, Ne.symm h1, Ne.symm h2]
    rw [houter] at h0
    have hsum :
        ∑ i : Fin (wt e.val),
          c ⟨e, i⟩ * EndpointPairing.mark (node G wt e i.val) (node G wt e (i.val + 1))
            (Sum.inr ⟨e, ⟨k, by omega⟩⟩) =
        c ⟨e, ⟨k + 1, hk⟩⟩ + c ⟨e, ⟨k, by omega⟩⟩ := by
      simp only [EndpointPairing.mark, Pi.add_apply, mul_add, sum_add_distrib]
      congr 1
      · rw [sum_eq_single ⟨k + 1, hk⟩]
        · have heq : node G wt e (k + 1) = Sum.inr ⟨e, ⟨k, by omega⟩⟩ :=
            (node_eq_inr_iff G e e (k + 1) ⟨k, by omega⟩).2 ⟨rfl, rfl⟩
          simp [heq]
        · intro i _ hi
          have hne : node G wt e i.val ≠ Sum.inr ⟨e, ⟨k, by omega⟩⟩ := fun h =>
            hi (Fin.ext ((node_eq_inr_iff G e e i.val ⟨k, by omega⟩).1 h).2)
          simp [Ne.symm hne]
        · simp
      · rw [sum_eq_single ⟨k, by omega⟩]
        · have heq : node G wt e (k + 1) = Sum.inr ⟨e, ⟨k, by omega⟩⟩ :=
            (node_eq_inr_iff G e e (k + 1) ⟨k, by omega⟩).2 ⟨rfl, rfl⟩
          simp [heq]
        · intro i _ hi
          have hne : node G wt e (i.val + 1) ≠ Sum.inr ⟨e, ⟨k, by omega⟩⟩ := fun h => by
            have := ((node_eq_inr_iff G e e (i.val + 1) ⟨k, by omega⟩).1 h).2
            exact hi (Fin.ext (by omega))
          simp [Ne.symm hne]
        · simp
    rw [hsum] at h0
    exact CharTwo.add_eq_zero.1 h0
  funext ⟨e, ⟨i, hi⟩⟩
  change c ⟨e, ⟨i, hi⟩⟩ = c ⟨e, ⟨0, hwt e.val e.property⟩⟩
  induction i with
  | zero => rfl
  | succ k ih => exact (hstep e k hi).trans (ih (by omega))

theorem hammingNorm_liftChain (wt : ι → ℕ) (w : BaseEdge G → F2) :
    (hammingNorm (liftChain G wt w) : ℝ) = F2.cost (G.natCost wt) (extendEdge G w) := by
  classical
  unfold hammingNorm F2.cost natCost liftChain
  rw [Finset.card_filter, Fintype.sum_sigma, Nat.cast_sum,
    ← sum_baseEdge G (fun μ => if extendEdge G w μ = 0 then (0 : ℝ) else
      if (G.lab μ).isSome then (wt μ : ℝ) else 0) (fun μ h => by simp [extendEdge, h])]
  refine sum_congr rfl fun e _ => ?_
  simp only [extendEdge, e.property, dite_true, ite_true]
  by_cases hw : w e = 0 <;> simp [hw]

theorem cost_natCost_eq_hammingNorm (wt : ι → ℕ) (w : ι → F2) :
    F2.cost (G.natCost wt) w = (hammingNorm (liftChain G wt (restrictEdge G w)) : ℝ) := by
  rw [hammingNorm_liftChain]
  unfold F2.cost natCost
  refine sum_congr rfl fun μ _ => ?_
  by_cases h : (G.lab μ).isSome
  · simp [extendEdge, restrictEdge, h]
  · simp [h]

theorem mulVec_extendEdge_of_relBd_sub {wt : ι → ℕ}
    [DecidableEq (SubVert G wt)] [DecidablePred (subOpen G wt)]
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    (hpos : Function.Injective G.pos) {σ : Con → F2} {c : SubEdge G wt → F2}
    (hc : relBd (subEnds G wt) (subOpen G wt) c = liftSubSyn G wt σ) :
    P.H *ᵥ extendEdge G (projChain G hwt c) = σ := by
  have heq : c = liftChain G wt (projChain G hwt c) :=
    eq_liftChain_projChain G hwt fun e k => by rw [hc]; rfl
  have hrel := relBd_liftChain G hwt hpos (extendEdge G (projChain G hwt c))
  rw [restrictEdge_extendEdge, ← heq, hc] at hrel
  funext d
  have h1 := congrFun hrel (Sum.inl (detVert G d))
  simp only [liftSubSyn, liftBaseSyn_detVert G hpos] at h1
  exact h1.symm

end BlossomBridge

open BlossomBridge

/-! ### Decoding by Edmonds' blossom algorithm -/

/-- **Edmonds' blossom algorithm solves positive-integer-weighted minimum-cost matching on any
matching graph with injective detector positions** (Fowler `1206.0800v2`; Gottesman
§17.2.1–§17.2.2; DKLP `quant-ph/0110143` §5.1). Every terminal run of Edmonds' blossom algorithm
on the corrected boundary graph of the edge-subdivided graph returns a fault vector matching `σ`
of minimum `G.natCost wt` among all fault vectors with syndrome `σ`. -/
theorem weightedBlossom_minimum {wt : ι → ℕ}
    [DecidableEq (SubVert G wt)] [DecidablePred (subOpen G wt)]
    (hpos : Function.Injective G.pos) (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    {σ : Con → F2} {w₀ : ι → F2} (hw₀ : P.H *ᵥ w₀ = σ)
    {C : ℚ}
    (hC : Fintype.card (Defect (liftSubSyn G wt σ)) * ((Fintype.card (SubEdge G wt) : ℚ) + 1) < C)
    (r : Defect (liftSubSyn G wt σ) ⊕ Defect (liftSubSyn G wt σ))
    {τ : Blossom.State (Defect (liftSubSyn G wt σ) ⊕ Defect (liftSubSyn G wt σ))}
    (hrun : Relation.ReflTransGen (Blossom.Step boundaryGraph
      (fun e => C - boundaryCost (defectDist (subEnds G wt) (liftSubSyn G wt σ))
        (defectBdist (subEnds G wt) (subOpen G wt) (liftSubSyn G wt σ)) e))
      (Blossom.init boundaryGraph
        (fun e => C - boundaryCost (defectDist (subEnds G wt) (liftSubSyn G wt σ))
          (defectBdist (subEnds G wt) (subOpen G wt) (liftSubSyn G wt σ)) e) r) τ)
    (hterm : ∀ ρ, ¬ Blossom.Step boundaryGraph
      (fun e => C - boundaryCost (defectDist (subEnds G wt) (liftSubSyn G wt σ))
        (defectBdist (subEnds G wt) (subOpen G wt) (liftSubSyn G wt σ)) e) τ ρ) :
    let c := chainOf (subEnds G wt) (subOpen G wt) (pullPairing τ.M)
    let f := extendEdge G (projChain G hwt c)
    P.H *ᵥ f = σ ∧
      ∀ w : ι → F2, P.H *ᵥ w = σ → F2.cost (G.natCost wt) f ≤ F2.cost (G.natCost wt) w := by
  classical
  have hrel₀ :
      relBd (subEnds G wt) (subOpen G wt) (liftChain G wt (restrictEdge G w₀)) =
        liftSubSyn G wt σ := by
    rw [relBd_liftChain G hwt hpos, hw₀]
  obtain ⟨hbd, hmin⟩ := chainOf_blossom_minimum hrel₀ hC r hrun hterm
  set c := chainOf (subEnds G wt) (subOpen G wt) (pullPairing τ.M)
  have heq : c = liftChain G wt (projChain G hwt c) :=
    eq_liftChain_projChain G hwt fun e k => by rw [hbd]; rfl
  refine ⟨mulVec_extendEdge_of_relBd_sub G hwt hpos hbd, fun w hw => ?_⟩
  rw [← hammingNorm_liftChain G wt (projChain G hwt c), ← heq, cost_natCost_eq_hammingNorm G wt w]
  have hrel :
      relBd (subEnds G wt) (subOpen G wt) (liftChain G wt (restrictEdge G w)) =
        liftSubSyn G wt σ := by
    rw [relBd_liftChain G hwt hpos, hw]
  exact_mod_cast hmin (liftChain G wt (restrictEdge G w)) hrel

section Concrete

open Classical in
/-- The rational weight function of the corrected boundary graph on the subdivided graph for
syndrome `σ`, with constant `C = m (|E_sub| + 1) + 1`. -/
noncomputable def weightedBlossomWeight (wt : ι → ℕ) (σ : Con → F2) :
    Sym2 (Defect (liftSubSyn G wt σ) ⊕ Defect (liftSubSyn G wt σ)) → ℚ :=
  let C : ℚ :=
    Fintype.card (Defect (liftSubSyn G wt σ)) * ((Fintype.card (SubEdge G wt) : ℚ) + 1) + 1
  fun e => C - boundaryCost (defectDist (subEnds G wt) (liftSubSyn G wt σ))
    (defectBdist (subEnds G wt) (subOpen G wt) (liftSubSyn G wt σ)) e

open Classical in
/-- The decode function built from Edmonds' blossom algorithm on the edge-subdivided graph:
returns `0` when there are no defects, and otherwise routes a terminal matching of
`Blossom.algorithm_correct` on `Edmonds.boundaryGraph` along shortest paths. -/
noncomputable def weightedBlossomDecode (wt : ι → ℕ) (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    (σ : Con → F2) : ι → F2 :=
  if hdef : Nonempty (Defect (liftSubSyn G wt σ)) then
    let r : Defect (liftSubSyn G wt σ) ⊕ Defect (liftSubSyn G wt σ) := Sum.inl hdef.some
    let τ :=
      (Blossom.algorithm_correct (w := G.weightedBlossomWeight wt σ)
        boundaryGraph_loopless r).2.1.choose
    extendEdge G (projChain G hwt (chainOf (subEnds G wt) (subOpen G wt) (pullPairing τ.M)))
  else 0

/-- **A concrete positive-integer-weighted decoder built from Edmonds' blossom algorithm.** -/
noncomputable def weightedBlossomDecoder (wt : ι → ℕ) (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ) :
    Decoder P where
  decode := G.weightedBlossomDecode wt hwt

open Classical in
theorem weightedBlossomDecode_spec (hpos : Function.Injective G.pos) {wt : ι → ℕ}
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ) (f : ι → F2) :
    P.H *ᵥ G.weightedBlossomDecode wt hwt (P.H *ᵥ f) = P.H *ᵥ f ∧
      ∀ e : ι → F2, P.H *ᵥ e = P.H *ᵥ f →
        F2.cost (G.natCost wt) (G.weightedBlossomDecode wt hwt (P.H *ᵥ f)) ≤
          F2.cost (G.natCost wt) e := by
  unfold weightedBlossomDecode
  by_cases hdef : Nonempty (Defect (liftSubSyn G wt (P.H *ᵥ f)))
  · rw [dite_eq_left hdef]
    set r : Defect (liftSubSyn G wt (P.H *ᵥ f)) ⊕ Defect (liftSubSyn G wt (P.H *ᵥ f)) :=
      Sum.inl hdef.some
    set C : ℚ :=
      Fintype.card (Defect (liftSubSyn G wt (P.H *ᵥ f))) *
        ((Fintype.card (SubEdge G wt) : ℚ) + 1) + 1
    have hC :
        Fintype.card (Defect (liftSubSyn G wt (P.H *ᵥ f))) *
          ((Fintype.card (SubEdge G wt) : ℚ) + 1) < C := by
      linarith
    have hspec :=
      (Blossom.algorithm_correct (w := G.weightedBlossomWeight wt (P.H *ᵥ f))
        boundaryGraph_loopless r).2.1.choose_spec
    have hrun : Relation.ReflTransGen
        (@Blossom.Step _ instDecidableEqSum boundaryGraph (G.weightedBlossomWeight wt (P.H *ᵥ f)))
        (@Blossom.init _ instDecidableEqSum boundaryGraph
          (G.weightedBlossomWeight wt (P.H *ᵥ f)) _ r)
        (Blossom.algorithm_correct (w := G.weightedBlossomWeight wt (P.H *ᵥ f))
          boundaryGraph_loopless r).2.1.choose := by
      convert hspec.1
    have hterm : ∀ ρ, ¬ @Blossom.Step _ instDecidableEqSum boundaryGraph
        (G.weightedBlossomWeight wt (P.H *ᵥ f))
        (Blossom.algorithm_correct (w := G.weightedBlossomWeight wt (P.H *ᵥ f))
          boundaryGraph_loopless r).2.1.choose ρ := by
      intro ρ
      convert hspec.2 ρ
    exact G.weightedBlossom_minimum hpos hwt rfl hC r hrun hterm
  · rw [dite_eq_right hdef]
    refine ⟨?_, fun e _ => ?_⟩
    · rw [Matrix.mulVec_zero]
      funext d
      by_contra hne
      have hdv : liftSubSyn G wt (P.H *ᵥ f) (Sum.inl (detVert G d)) ≠ 0 := by
        simp only [liftSubSyn, liftBaseSyn_detVert G hpos]
        exact Ne.symm hne
      exact hdef ⟨⟨Sum.inl (detVert G d), hdv⟩⟩
    · have h0 : F2.cost (G.natCost wt) (0 : ι → F2) = 0 := by simp [F2.cost]
      rw [h0, cost_natCost_eq_hammingNorm G wt e]
      exact Nat.cast_nonneg _

/-- **`G.weightedBlossomDecoder wt hwt` is a minimum-cost decoder for `G.natCost wt`**, whenever
`G.pos` is injective and every linked fault has positive weight. -/
theorem isMinCost_weightedBlossomDecoder (hpos : Function.Injective G.pos) {wt : ι → ℕ}
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ) :
    (G.weightedBlossomDecoder wt hwt).IsMinCost (G.natCost wt) :=
  ⟨fun f => (G.weightedBlossomDecode_spec hpos hwt f).1,
   fun f e he => (G.weightedBlossomDecode_spec hpos hwt f).2 e he⟩

/-- **`G.weightedBlossomDecoder wt hwt` is a minimum-cost decoder for logarithmic link costs
`G.linkCost ε`**, whenever `ε e = α ^ wt μ` on every linked fault for a common base `0 < α < 1`. -/
theorem isMinCost_linkCost_weightedBlossomDecoder (hpos : Function.Injective G.pos) {wt : ι → ℕ}
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : Sym2 V → ℝ} (hε : ∀ μ e, G.lab μ = some e → ε e = α ^ wt μ) :
    (G.weightedBlossomDecoder wt hwt).IsMinCost (G.linkCost ε) := by
  have hlog : 0 < -Real.log α := neg_pos.2 (Real.log_neg hα0 hα1)
  have hcost : ∀ x : ι → F2, F2.cost (G.linkCost ε) x = (-Real.log α) * F2.cost (G.natCost wt) x :=
    fun x => by
      simp only [F2.cost, mul_sum]
      refine sum_congr rfl fun μ _ => ?_
      split_ifs with hx
      · simp
      · exact G.linkCost_eq_mul_natCost hε μ
  obtain ⟨hcons, hmin⟩ := G.isMinCost_weightedBlossomDecoder hpos hwt
  refine ⟨hcons, fun f e he => ?_⟩
  rw [hcost, hcost]
  exact mul_le_mul_of_nonneg_left (hmin f e he) hlog.le

/-- **A concrete unit-weight decoder built from Edmonds' blossom algorithm.** -/
noncomputable def blossomDecoder : Decoder P :=
  G.weightedBlossomDecoder (fun _ => 1) (fun _ _ => Nat.one_pos)

/-- **`G.blossomDecoder` is a minimum-cost decoder for unit link costs**, whenever `G.pos` is
injective. -/
theorem isMinCost_blossomDecoder (hpos : Function.Injective G.pos) :
    G.blossomDecoder.IsMinCost G.unitCost :=
  G.isMinCost_weightedBlossomDecoder hpos (fun _ _ => Nat.one_pos)

/-- Equivalent form with the cost written as `(G.lab μ).elim 0 fun _ => 1`
(as in `FowlerCircuit.IsMinWeightMatching`). -/
theorem isMinCost_blossomDecoder_elim (hpos : Function.Injective G.pos) :
    G.blossomDecoder.IsMinCost fun μ => (G.lab μ).elim 0 fun _ => 1 := by
  have heq : (fun μ => (G.lab μ).elim (0 : ℝ) fun _ => 1) = G.unitCost :=
    funext fun μ => (G.unitCost_eq_elim μ).symm
  rw [heq]
  exact G.isMinCost_blossomDecoder hpos

end Concrete

end MatchingGraph
