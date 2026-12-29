/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromeTransfer

/-!
# Counting whole faulty locations

For multi-qubit channels, use a graph with two kinds of vertices. One is a qubit
in the reported correction, the other is a fault location. A location is a single
vertex even when it exposes many qubits. Join vertices when their footprints meet
or are adjacent in the check graph. Every union of marked components projects onto
a union of active components, so the original exchange inequalities still apply.
-/

open Finset SimpleGraph

namespace SyndromeTransfer

namespace Paths

variable {Ω L V : Type*} [DecidableEq L] [DecidableEq V] [Fintype V]
  (P : Paths Ω L V) (G : SimpleGraph V)

/-- The qubits exposed by an individual mark. -/
def footprint : V ⊕ L → Finset V
  | .inl v => {v}
  | .inr l => univ.filter fun v => l ∈ P.touch v

/-- Projection of a collection of marks to its qubits. -/
def project (K : Finset (V ⊕ L)) : Finset V := K.biUnion P.footprint

/-- Mark the report and every fault with a nonempty footprint. -/
def marks (ω : Ω) : Finset (V ⊕ L) :=
  (P.report ω).disjSum (P.faults ω ∩ P.seen univ)

/-- Intersection graph with check adjacency between the two footprints. -/
def overlap : SimpleGraph (V ⊕ L) where
  Adj x y := x ≠ y ∧ ∃ v ∈ P.footprint x, ∃ u ∈ P.footprint y, v = u ∨ G.Adj v u
  symm := by
    constructor
    rintro x y ⟨hne, v, hv, u, hu, h⟩
    exact ⟨hne.symm, u, hu, v, hv, h.imp Eq.symm (fun e => e.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {P G} {K J : Finset (V ⊕ L)} {ω ω' : Ω} {x y : V ⊕ L} {v u : V}

omit [DecidableEq V] in
theorem mark_nonempty (hx : x ∈ P.marks ω) : (P.footprint x).Nonempty := by
  cases x with
  | inl v => exact singleton_nonempty _
  | inr i =>
    obtain ⟨v, -, hv⟩ := mem_biUnion.mp (mem_inter.mp (inr_mem_disjSum.mp hx)).2
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩

theorem project_marks (P : Paths Ω L V) (ω : Ω) : P.project (P.marks ω) = P.active ω := by
  ext v
  rw [project, mem_biUnion, mem_active]
  constructor
  · rintro ⟨(u | l), hm, hv⟩
    · obtain rfl := mem_singleton.mp hv
      exact Or.inl (inl_mem_disjSum.mp hm)
    · exact Or.inr ⟨l, mem_inter.mpr ⟨(mem_filter.mp hv).2,
        (mem_inter.mp (inr_mem_disjSum.mp hm)).1⟩⟩
  · rintro (hv | ⟨l, hl⟩)
    · exact ⟨.inl v, inl_mem_disjSum.mpr hv, mem_singleton_self v⟩
    · obtain ⟨ht, hf⟩ := mem_inter.mp hl
      exact ⟨.inr l, inr_mem_disjSum.mpr (mem_inter.mpr ⟨hf,
        mem_biUnion.mpr ⟨v, mem_univ _, ht⟩⟩), mem_filter.mpr ⟨mem_univ _, ht⟩⟩

omit [DecidableEq V] in
theorem mem_of_contact (h : (P.overlap G).IsComponentUnion (P.marks ω) K) (hx : x ∈ K)
    (hy : y ∈ P.marks ω) (hv : v ∈ P.footprint x) (hu : u ∈ P.footprint y)
    (he : v = u ∨ G.Adj v u) : y ∈ K := by
  classical
  by_cases hxy : x = y
  · rwa [← hxy]
  · exact h.2 hx hy ⟨hxy, v, hv, u, hu, he⟩

/-- Projected marked components can be larger than a single active component. -/
theorem project_componentUnion (h : (P.overlap G).IsComponentUnion (P.marks ω) K) :
    G.IsComponentUnion (P.active ω) (P.project K) := by
  rw [← P.project_marks]
  refine ⟨biUnion_subset_biUnion_of_subset_left _ h.1, ?_⟩
  intro v u hv hu he
  obtain ⟨x, hx, hv⟩ := mem_biUnion.mp hv
  obtain ⟨y, hy, hu⟩ := mem_biUnion.mp hu
  exact mem_biUnion.mpr ⟨y, mem_of_contact h hx hy hv hu (.inr he), hu⟩

theorem left_eq (h : (P.overlap G).IsComponentUnion (P.marks ω) K) :
    K.toLeft = P.project K ∩ P.report ω := by
  ext v
  rw [mem_toLeft, mem_inter]
  constructor
  · intro hv
    exact ⟨mem_biUnion.mpr ⟨.inl v, hv, mem_singleton_self v⟩, inl_mem_disjSum.mp (h.1 hv)⟩
  · rintro ⟨hv, hr⟩
    obtain ⟨x, hx, hv⟩ := mem_biUnion.mp hv
    exact mem_of_contact h hx (inl_mem_disjSum.mpr hr) hv (mem_singleton_self v) (.inl rfl)

theorem right_eq (h : (P.overlap G).IsComponentUnion (P.marks ω) K) :
    K.toRight = P.faults ω ∩ P.seen (P.project K) := by
  ext l
  rw [mem_toRight, mem_inter]
  constructor
  · intro hl
    obtain ⟨v, hv⟩ := mark_nonempty (h.1 hl)
    exact ⟨(mem_inter.mp (inr_mem_disjSum.mp (h.1 hl))).1,
      mem_biUnion.mpr ⟨v, mem_biUnion.mpr ⟨.inr l, hl, hv⟩, (mem_filter.mp hv).2⟩⟩
  · rintro ⟨hf, hs⟩
    obtain ⟨v, hv, ht⟩ := mem_biUnion.mp hs
    obtain ⟨x, hx, hv⟩ := mem_biUnion.mp hv
    exact mem_of_contact h hx (inr_mem_disjSum.mpr (mem_inter.mpr ⟨hf,
      mem_biUnion.mpr ⟨v, mem_univ _, ht⟩⟩)) hv (mem_filter.mpr ⟨mem_univ _, ht⟩) (.inl rfl)

variable [DecidableRel G.Adj]

/-- There are no active extra faults on the external boundary. -/
theorem right_eq_closed (h : (P.overlap G).IsComponentUnion (P.marks ω) K) :
    P.faults ω ∩ P.seen (P.project K ∪ G.outerBoundary (P.project K)) = K.toRight := by
  rw [right_eq h]
  exact Subset.antisymm (fun _ hx => mem_inter.mpr
    ⟨(mem_inter.mp hx).1, seen_subset_of_componentUnion (project_componentUnion h) hx⟩)
    (inter_subset_inter Subset.rfl (biUnion_subset_biUnion_of_subset_left _ subset_union_left))

omit [DecidableEq V] in
theorem Agree.mark_iff {U : Finset V} (he : P.Agree U ω ω') (hv : v ∈ U)
    (hx : v ∈ P.footprint x) : x ∈ P.marks ω ↔ x ∈ P.marks ω' := by
  cases x with
  | inl w => simp [marks, he.1]
  | inr l =>
    have ht := (mem_filter.mp hx).2
    have hc := Finset.ext_iff.mp (he.touch_eq hv) l
    simp only [mem_inter, ht, true_and] at hc
    simp only [marks, inr_mem_disjSum, mem_inter, hc]

theorem Agree.marked_componentUnion
    (he : P.Agree (P.project K ∪ G.outerBoundary (P.project K)) ω ω') (hJ : J ⊆ K)
    (h : (P.overlap G).IsComponentUnion (P.marks ω) J) :
    (P.overlap G).IsComponentUnion (P.marks ω') J := by
  constructor
  · intro x hx
    obtain ⟨v, hv⟩ := mark_nonempty (h.1 hx)
    exact (he.mark_iff (mem_union_left _ (mem_biUnion.mpr ⟨x, hJ hx, hv⟩)) hv).mp (h.1 hx)
  · rintro x y hx hy ⟨hne, v, hv, u, hu, hadj⟩
    have h₀ : v ∈ P.project K := mem_biUnion.mpr ⟨x, hJ hx, hv⟩
    have h₁ : u ∈ P.project K ∪ G.outerBoundary (P.project K) := by
      by_cases h' : u ∈ P.project K
      · exact mem_union_left _ h'
      have hvu : v ≠ u := fun heq => h' (heq ▸ h₀)
      exact mem_union_right _ (mem_outerBoundary.mpr ⟨⟨_, h₀, hadj.resolve_left hvu⟩, h'⟩)
    exact h.2 hx ((he.mark_iff h₁ hu).mpr hy) ⟨hne, v, hv, u, hu, hadj⟩

/-- The two vertex types can have different auxiliary opening probabilities. -/
def price (u s : ℝ) : V ⊕ L → ℝ := Sum.elim (fun _ => u) (fun _ => s)

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
theorem prod_price (u s : ℝ) (K : Finset (V ⊕ L)) :
    ∏ x ∈ K, price u s x = u ^ #K.toLeft * s ^ #K.toRight := by
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [price, Sum.elim_inl, Sum.elim_inr, prod_const]

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
theorem prod_one_sub_price (u s : ℝ) (K : Finset (V ⊕ L)) :
    ∏ x ∈ K, (1 - price u s x) = (1 - u) ^ #K.toLeft * (1 - s) ^ #K.toRight := by
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [price, Sum.elim_inl, Sum.elim_inr, prod_const]

variable [Fintype L] [DecidableRel (P.overlap G).Adj]

theorem footprint_boundary {y : V ⊕ L} (hy : y ∈ (P.overlap G).outerBoundary K) :
    ∃ u ∈ P.footprint y, u ∈ P.project K ∪ G.outerBoundary (P.project K) := by
  obtain ⟨⟨x, hx, -, v, hv, u, hu, hadj⟩, -⟩ := mem_outerBoundary.mp hy
  refine ⟨u, hu, ?_⟩
  have h₀ : v ∈ P.project K := mem_biUnion.mpr ⟨x, hx, hv⟩
  by_cases h' : u ∈ P.project K
  · exact mem_union_left _ h'
  have hvu : v ≠ u := fun heq => h' (heq ▸ h₀)
  exact mem_union_right _ (mem_outerBoundary.mpr ⟨⟨_, h₀, hadj.resolve_left hvu⟩, h'⟩)

variable [Fintype Ω] {w : Ω → ℂ} {Δ D r m : ℕ} {a p z u s : ℝ}

omit [Fintype L] [DecidableRel (P.overlap G).Adj] in
theorem Bounds.card_project_le (h : P.Bounds G w Δ D r m a) (K : Finset (V ⊕ L)) :
    #(P.project K) ≤ #K.toLeft + r * #K.toRight := by
  refine card_biUnion_le.trans ?_
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  apply Nat.add_le_add
  · simp only [footprint, card_singleton, sum_const, smul_eq_mul, mul_one, le_refl]
  · calc
      _ ≤ ∑ _l ∈ K.toRight, r := sum_le_sum fun l _ => h.spread l
      _ = r * #K.toRight := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Cost of closing a neighborhood of one exposed qubit. -/
noncomputable def closure (Δ D : ℕ) (u s : ℝ) : ℝ :=
  ((1 - u) * (1 - s) ^ D) ^ (Δ + 1)

theorem closure_mem {Δ D : ℕ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ closure Δ D u s ∧ closure Δ D u s ≤ 1 := by
  have h₁ := sub_nonneg.mpr hu'
  have h₂ := sub_nonneg.mpr hs'
  exact ⟨by unfold closure; positivity, pow_le_one₀ (by positivity)
    ((mul_le_of_le_one_right h₁ (pow_le_one₀ h₂ (sub_le_self _ hs))).trans (sub_le_self _ hu))⟩

/-- Joint probability cost of the boundary, charging the whole footprint of a
location, with only one factor of `s` for opening that location. -/
theorem Bounds.boundary_price (h : P.Bounds G w Δ D r m a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (K : Finset (V ⊕ L)) :
    closure Δ D u s ^ (#K.toLeft + r * #K.toRight) ≤
      ∏ x ∈ (P.overlap G).outerBoundary K, (1 - price u s x) := by
  let U := P.project K ∪ G.outerBoundary (P.project K)
  let B := (P.overlap G).outerBoundary K
  have hl : B.toLeft ⊆ U := by
    intro v hv
    obtain ⟨v', hv', he⟩ := footprint_boundary (P := P) (G := G) (mem_toLeft.mp hv)
    exact (mem_singleton.mp hv') ▸ he
  have hr : B.toRight ⊆ P.seen U := by
    intro l hl
    obtain ⟨v, hv, he⟩ := footprint_boundary (P := P) (G := G) (mem_toRight.mp hl)
    exact mem_biUnion.mpr ⟨v, he, (mem_filter.mp hv).2⟩
  have hv : #U ≤ (Δ + 1) * (#K.toLeft + r * #K.toRight) := by
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add le_rfl (card_outerBoundary_le h.degree (P.project K))).trans ?_
    rw [Nat.add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (h.card_project_le K)
  rw [closure, ← pow_mul, mul_pow, ← pow_mul, prod_one_sub_price]
  have h₁ := sub_nonneg.mpr hu'
  have h₂ := sub_nonneg.mpr hs'
  exact mul_le_mul
    (pow_le_pow_of_le_one h₁ (sub_le_self _ hu) ((card_le_card hl).trans hv))
    (pow_le_pow_of_le_one h₂ (sub_le_self _ hs)
      ((card_le_card hr).trans ((h.card_seen_le _).trans (Nat.mul_le_mul_left _ hv))))
    (by positivity) (by positivity)

/-- A choice of auxiliary probabilities `u,s` for sites and locations. The upper bound
`p` pays for possible roots per physical site. The variable `t` charges for reported
sites, which may number up to `r/m` per fault. -/
structure MarkRate (Δ D r m : ℕ) (a p z u s t : ℝ) : Prop where
  ha : 0 ≤ a
  hz : 0 ≤ z
  hz' : z ≤ 1
  hu : 0 ≤ u
  hu' : u ≤ 1
  hs : 0 ≤ s
  hs' : s ≤ 1
  ht : 0 ≤ t
  ht' : t ≤ 1
  hm : 0 < m
  roots : D * s ≤ p
  sites : u ≤ p
  site : t ^ m ≤ u * closure Δ D u s
  fault : a ≤ s * (z * t * closure Δ D u s) ^ r

/-- Product of the two weights after budgeting for the external boundary. -/
noncomputable def bill (Δ D r : ℕ) (u s : ℝ) (K : Finset (V ⊕ L)) : ℝ :=
  ∏ x ∈ K, price (u * closure Δ D u s) (s * closure Δ D u s ^ r) x

variable {t : ℝ}

omit [Fintype L] [DecidableRel (P.overlap G).Adj] [DecidableEq V] [DecidableEq L]
  [Fintype V] in
theorem MarkRate.bill_nonneg (hr : MarkRate Δ D r m a p z u s t) (K : Finset (V ⊕ L)) :
    0 ≤ bill Δ D r u s K := by
  have h₀ := (closure_mem (Δ := Δ) (D := D) hr.hu hr.hu' hr.hs hr.hs').1
  have hu := hr.hu
  have hs := hr.hs
  rw [bill, prod_price]
  positivity

theorem Bounds.bill_le (h : P.Bounds G w Δ D r m a) (hr : MarkRate Δ D r m a p z u s t)
    (K : Finset (V ⊕ L)) :
    bill Δ D r u s K ≤ (∏ x ∈ K, price u s x) *
      ∏ x ∈ (P.overlap G).outerBoundary K, (1 - price u s x) := by
  have hu := hr.hu
  have hs := hr.hs
  rw [bill, prod_price, prod_price, mul_pow, mul_pow, ← pow_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (h.boundary_price hu hr.hu' hs hr.hs' K) (by positivity))
  rw [pow_add]
  ring

omit [Fintype L] [DecidableRel (P.overlap G).Adj] in
/-- On a prescribed union of marked components there is a *single* cylinder:
the marked locations are exactly the observed faults. -/
theorem Bounds.norm_sum_marked_le (h : P.Bounds G w Δ D r m a)
    (hr : MarkRate Δ D r m a p z u s t) {E : Finset Ω} {d : ℕ}
    (hc : ∀ ω ∈ E, (P.overlap G).IsComponentUnion (P.marks ω) K)
    (he : ∀ ω ∈ E, ∀ ω', P.Agree (P.project K ∪ G.outerBoundary (P.project K)) ω ω' →
      ω' ∈ E)
    (hd : ∀ ω ∈ E, w ω ≠ 0 → d ≤ r * #K.toRight) :
    ‖∑ ω ∈ E, w ω‖ ≤ z ^ d * bill Δ D r u s K := by
  have hz := hr.hz
  by_cases hE : ∃ ω ∈ E, w ω ≠ 0
  swap
  · rw [sum_eq_zero (fun ω hω => by_contra fun hw => hE ⟨ω, hω, hw⟩), norm_zero]
    exact mul_nonneg (pow_nonneg hz _) (hr.bill_nonneg _)
  obtain ⟨ω, hω, hw⟩ := hE
  have hcω := hc ω hω
  let U := P.project K ∪ G.outerBoundary (P.project K)
  have hf : K.toRight ⊆ P.seen U := by rw [← right_eq_closed hcω]; exact inter_subset_right
  have hm := h.noise.norm_sum_fiber_le he hf
  rw [filter_eq_self.mpr (fun i hi => right_eq_closed (hc i hi))] at hm
  have hmin : m * #K.toLeft ≤ r * #K.toRight := by
    rw [left_eq hcω, right_eq hcω]
    exact (h.local_min _ hw _ (project_componentUnion hcω)).trans (h.cost_le _ _)
  have hs := hr.hs
  have ht := hr.ht
  have hb := (closure_mem (Δ := Δ) (D := D) hr.hu hr.hu' hr.hs hr.hs').1
  refine hm.trans ((pow_le_pow_left₀ hr.ha hr.fault _).trans ?_)
  rw [bill, prod_price]
  calc
    _ = z ^ (r * #K.toRight) * t ^ (r * #K.toRight) *
        (s * closure Δ D u s ^ r) ^ #K.toRight := by
      rw [mul_pow, ← pow_mul, mul_pow, mul_pow, mul_pow, ← pow_mul]
      ring
    _ ≤ _ := by
      rw [← mul_assoc]
      gcongr ?_ * ?_ * _
      · exact pow_le_pow_of_le_one hz hr.hz' (hd ω hω hw)
      · refine (pow_le_pow_of_le_one ht hr.ht' hmin).trans ?_
        rw [pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg ht m) hr.site _

omit [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L] in
theorem MarkRate.price_nonneg (hr : MarkRate Δ D r m a p z u s t) (x : V ⊕ L) :
    0 ≤ price u s x := by
  cases x
  · exact hr.hu
  · exact hr.hs

omit [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L] in
theorem MarkRate.price_le (hr : MarkRate Δ D r m a p z u s t) (x : V ⊕ L) :
    price u s x ≤ 1 := by
  cases x
  · exact hr.hu'
  · exact hr.hs'

omit [Fintype L] [DecidableRel (P.overlap G).Adj] in
/-- The auxiliary site probability `u` pays for all reported roots, including roots
which are also exposed to faults. -/
theorem Bounds.marked_report_le [Finite L] (h : P.Bounds G w Δ D r m a)
    (hr : MarkRate Δ D r m a p z u s t) (R : Finset V) :
    ‖∑ ω with R ⊆ P.report ω, w ω‖ ≤ (u * z ^ m) ^ #R := by
  classical
  let _ := Fintype.ofFinite L
  let H := P.overlap G
  let X := R.disjSum (∅ : Finset L)
  let F := univ.filter fun ω => R ⊆ P.report ω
  let A := univ.filter (H.IsClusterCover X)
  let reach := fun ω => H.reachSet (P.marks ω) X
  have hmap : ∀ ω ∈ F, reach ω ∈ A := by
    intro ω hω
    exact mem_filter.mpr ⟨mem_univ _, H.isClusterCover_reachSet
      (disjSum_mono (mem_filter.mp hω).2 (empty_subset _))⟩
  rw [← sum_fiberwise_of_maps_to hmap w]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ K ∈ A, z ^ (m * #R) * bill Δ D r u s K := by
      refine sum_le_sum fun K hK => ?_
      have hc : ∀ ω ∈ F.filter (fun ω => reach ω = K), H.IsComponentUnion (P.marks ω) K :=
        fun ω hω => (mem_filter.mp hω).2 ▸ H.isComponentUnion_reachSet _ _
      refine h.norm_sum_marked_le hr hc ?_ ?_
      · intro ω hω ω' he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he.1 ▸
          (mem_filter.mp (mem_filter.mp hω).1).2⟩,
          (he.marked_componentUnion Subset.rfl (hc ω hω)).reachSet_eq (mem_filter.mp hK).2⟩
      · intro ω hω hw
        have hsub : R ⊆ K.toLeft := fun v hv =>
          mem_toLeft.mpr ((mem_filter.mp hK).2.subset (inl_mem_disjSum.mpr hv))
        refine (Nat.mul_le_mul_left m (card_le_card hsub)).trans ?_
        rw [left_eq (hc ω hω), right_eq (hc ω hω)]
        exact (h.local_min _ hw _ (project_componentUnion (hc ω hω))).trans (h.cost_le _ _)
    _ ≤ z ^ (m * #R) * ∏ x ∈ X, price u s x := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_clusterCover_weight_le hr.price_nonneg hr.price_le (h.bill_le hr) X)
        (pow_nonneg hr.hz _)
    _ = _ := by simp only [X, prod_price, toLeft_disjSum, toRight_disjSum, card_empty,
      pow_zero, mul_one, mul_pow, pow_mul, mul_comm]

variable {d : ℕ}

open scoped Classical in
/-- Candidate large components must touch a qubit. Empty error locations are harmless. -/
noncomputable def candidates (P : Paths Ω L V) (G : SimpleGraph V) (r d : ℕ) :
    Finset (Finset (V ⊕ L)) :=
  univ.filter fun K => (P.overlap G).IsConnectedFinset K ∧
    (∃ l ∈ P.seen univ, l ∈ K.toRight) ∧ d ≤ r * #K.toRight

/-- Paths with the exact component `K` in the marked graph. -/
noncomputable def hasMark (P : Paths Ω L V) (G : SimpleGraph V) (K : Finset (V ⊕ L)) :
    Finset Ω :=
  univ.filter fun ω => K ∈ (P.overlap G).componentsIn (P.marks ω)

omit [DecidableRel (P.overlap G).Adj] in
open scoped Classical in
theorem Bounds.bad_subset_candidates (h : P.Bounds G w Δ D r m a) (hm : 0 < m) :
    (P.bad G d).filter (fun ω => w ω ≠ 0) ⊆ (P.candidates G r d).biUnion (P.hasMark G) := by
  classical
  intro ω hω
  obtain ⟨hω, hw⟩ := mem_filter.mp hω
  obtain ⟨Y, hY, hd⟩ := mem_bad.mp hω
  obtain ⟨hy, hc⟩ := mem_componentsIn.mp hY
  obtain ⟨v, hv⟩ := hy.nonempty
  have hact := hc.1 hv
  rw [← P.project_marks] at hact
  obtain ⟨x, hx, hxv⟩ := mem_biUnion.mp hact
  let K := (P.overlap G).compIn (P.marks ω) x
  have hk : (P.overlap G).IsComponentUnion (P.marks ω) K :=
    (P.overlap G).isComponentUnion_compIn _ _
  have hkv : v ∈ P.project K := mem_biUnion.mpr ⟨x, self_mem_compIn hx, hxv⟩
  have hcon : (P.overlap G).IsConnectedFinset K := isConnectedFinset_compIn hx
  have hsub : Y ⊆ P.project K := by
    intro u hu
    exact (project_componentUnion hk).compIn_subset hkv (mem_compIn.mpr ⟨hc.1 hv, hc.1 hu,
      (hy.preconnected ⟨v, hv⟩ ⟨u, hu⟩).induce_mono (fun _ h' => hc.1 h')⟩)
  have hcost : P.cost ω Y ≤ r * #K.toRight := by
    rw [right_eq hk]
    exact (sum_le_sum_of_subset hsub).trans (h.cost_le ω _)
  have hpos : 0 < P.cost ω Y := by
    have hpos := (Nat.mul_pos hm (card_pos.mpr hy.nonempty)).trans_le (h.volume_le hw hc)
    exact Nat.pos_of_mul_pos_left hpos
  obtain ⟨l, hl⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hpos.trans_le hcost))
  have hl' := (mem_inter.mp (inr_mem_disjSum.mp (hk.1 (mem_toRight.mp hl)))).2
  exact mem_biUnion.mpr ⟨K, mem_filter.mpr ⟨mem_univ _, hcon, ⟨l, hl', hl⟩, hd.trans hcost⟩,
    mem_filter.mpr ⟨mem_univ _, mem_componentsIn.mpr ⟨hcon, hk⟩⟩⟩

omit [Fintype L] [DecidableRel (P.overlap G).Adj] in
open scoped Classical in
theorem Bounds.intersection_le (h : P.Bounds G w Δ D r m a)
    (hr : MarkRate Δ D r m a p z u s t) {T : Finset (Finset (V ⊕ L))}
    (hd : ∀ K ∈ T, d ≤ r * #K.toRight) (hT : T.Nonempty) :
    ‖∑ ω ∈ T.inf' hT (P.hasMark G), w ω‖ ≤ ∏ K ∈ T, z ^ d * bill Δ D r u s K := by
  let E := T.inf' hT (P.hasMark G)
  let X := T.biUnion id
  have he (ω) : ω ∈ E ↔ ∀ K ∈ T, K ∈ (P.overlap G).componentsIn (P.marks ω) := by
    simp only [E, mem_inf', hasMark, mem_filter, mem_univ, true_and]
  by_cases hem : E.Nonempty
  swap
  · rw [show T.inf' hT (P.hasMark G) = ∅ from not_nonempty_iff_eq_empty.mp hem,
      sum_empty, norm_zero]
    exact prod_nonneg fun _ _ => mul_nonneg (pow_nonneg hr.hz _) (hr.bill_nonneg _)
  obtain ⟨ω₀, hω₀⟩ := hem
  have hp : (T : Set (Finset (V ⊕ L))).PairwiseDisjoint id :=
    ((P.overlap G).pairwiseDisjoint_componentsIn (P.marks ω₀)).subset
      fun _ hk => (he _).mp hω₀ _ hk
  have hsum : #X.toRight = ∑ K ∈ T, #K.toRight := by
    have heq : X.toRight = T.biUnion toRight := by
      ext l
      simp only [X, mem_toRight, mem_biUnion, id_eq]
    rw [heq]
    exact card_biUnion (fun K hK J hJ hne => disjoint_left.mpr fun _ h₁ h₂ =>
      disjoint_left.mp (hp hK hJ hne) (mem_toRight.mp h₁) (mem_toRight.mp h₂))
  have hb : ∏ K ∈ T, bill Δ D r u s K = bill Δ D r u s X := by
    unfold bill X
    exact (prod_biUnion hp).symm
  rw [prod_mul_distrib, prod_const, ← pow_mul, hb]
  refine h.norm_sum_marked_le hr ?_ ?_ ?_
  · intro ω hω
    have hc : ∀ K ∈ T, (P.overlap G).IsComponentUnion (P.marks ω) K := fun K hk =>
      (mem_componentsIn.mp ((he ω).mp hω K hk)).2
    constructor
    · intro x hx
      obtain ⟨K, hk, hx⟩ := mem_biUnion.mp hx
      exact (hc K hk).1 hx
    · intro x y hx hy he'
      obtain ⟨K, hk, hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨K, hk, (hc K hk).2 hx hy he'⟩
  · intro ω hω ω' hag
    refine (he ω').mpr fun K hk => ?_
    obtain ⟨hcon, hc⟩ := mem_componentsIn.mp ((he ω).mp hω K hk)
    exact mem_componentsIn.mpr ⟨hcon, hag.marked_componentUnion (subset_biUnion_of_mem id hk) hc⟩
  · intro _ _ _
    rw [hsum, Finset.mul_sum]
    exact (show d * #T = ∑ _K ∈ T, d by rw [sum_const, smul_eq_mul, mul_comm]).le.trans
      (sum_le_sum hd)

omit [DecidableRel (P.overlap G).Adj] in
/-- Only nonempty locations can serve as roots of candidate bad components.
Their number is at most `D` per site in the entire register. -/
theorem Bounds.sum_candidate_le (h : P.Bounds G w Δ D r m a)
    (hr : MarkRate Δ D r m a p z u s t) (d : ℕ) :
    ∑ K ∈ P.candidates G r d, bill Δ D r u s K ≤ Fintype.card V * (D * s) := by
  classical
  let B := (∅ : Finset V).disjSum (P.seen univ)
  calc
    _ ≤ ∑ x ∈ B, price u s x := by
      refine sum_connected_weight_le hr.price_nonneg hr.price_le hr.bill_nonneg
        (h.bill_le hr) ?_
      intro K hK
      obtain ⟨-, hc, ⟨l, hl, hl'⟩, -⟩ := mem_filter.mp hK
      exact ⟨hc, .inr l, inr_mem_disjSum.mpr hl, mem_toRight.mp hl'⟩
    _ = #(P.seen univ) * s := by
      simp only [B, sum_disjSum, sum_empty, zero_add, price, Sum.elim_inr, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hc := h.card_seen_le univ
      rw [card_univ, Nat.mul_comm] at hc
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hr.hs

omit [Fintype L] [DecidableRel (P.overlap G).Adj] in
/-- Location-counted bound on any centered test supported on bad paths. It is enough
that the test vanishes on good paths, since the marked components can be larger
than the original qubit components. -/
theorem Bounds.marked_total_le [Finite L] (h : P.Bounds G w Δ D r m a)
    (hr : MarkRate Δ D r m a p z u s t) (d : ℕ)
    (hgood : ∀ ω, ω ∉ P.bad G d → w ω = 0) :
    ‖∑ ω, w ω‖ ≤ Real.exp (z ^ d * (Fintype.card V * (D * s))) - 1 := by
  classical
  let _ := Fintype.ofFinite L
  have he : ∑ ω ∈ (P.candidates G r d).biUnion (P.hasMark G), w ω = ∑ ω, w ω := by
    refine sum_subset (subset_univ _) fun ω _ hn => ?_
    by_contra hw
    exact hn (h.bad_subset_candidates hr.hm
      (mem_filter.mpr ⟨by_contra (fun hω => hw (hgood ω hω)), hw⟩))
  rw [← he]
  refine (norm_sum_biUnion_le_exp _ _ w (fun K => z ^ d * bill Δ D r u s K)
    (fun K _ => mul_nonneg (pow_nonneg hr.hz _) (hr.bill_nonneg K))
    (fun _ ht hn => h.intersection_le hr (fun _ hk => (mem_filter.mp (ht hk)).2.2.2) hn)).trans ?_
  rw [← mul_sum]
  exact sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.sum_candidate_le hr d)
    (pow_nonneg hr.hz _))) le_rfl

end Paths

/-- Two alternative sets of sufficient conditions, proved by counting qubit clusters
or clusters of whole locations. Both feed the same channel and runtime estimates. -/
inductive Rates (Δ D r m : ℕ) (a p z : ℝ) : Prop
  | site (h : SiteRates Δ D r m a p z)
  | marked {u s t : ℝ} (h : Paths.MarkRate Δ D r m a p z u s t)

variable {Δ D r m : ℕ} {a p z η s b : ℝ}

theorem Rates.ha (hr : Rates Δ D r m a p z) : 0 ≤ a := by
  cases hr with
  | site h => exact h.ha
  | marked h => exact h.ha

theorem Rates.hz (hr : Rates Δ D r m a p z) : 0 ≤ z := by
  cases hr with
  | site h => exact h.hz
  | marked h => exact h.hz

theorem Rates.hp (hr : Rates Δ D r m a p z) : 0 ≤ p := by
  cases hr with
  | site h => exact h.hp
  | marked h => exact h.hu.trans h.sites

/-- Site counting, useful in particular for single-qubit locations. -/
theorem Rates.paired (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ budget Δ D r p b * z ^ r) :
    Rates Δ (2 * D) r 2 η p z :=
  .site (SiteRates.paired hp hp' hb hz hz' hη ha)

/-- Whole-location counting budget. There are `D` physical locations per site
before pairing. The variable `s` pays once per faulty location across its footprint. -/
noncomputable def locationBudget (Δ D r : ℕ) (p s : ℝ) : ℝ :=
  let c := Paths.closure Δ (2 * D) p s
  s * (Real.sqrt (p * c) * c) ^ r

/-- Whole-location counting. In particular one may take `s = p/(2D)` when `D ≥ 1`. -/
theorem Rates.locations (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hroot : (↑(2 * D : ℕ) : ℝ) * s ≤ p) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ locationBudget Δ D r p s * z ^ r) :
    Rates Δ (2 * D) r 2 η p z := by
  let c := Paths.closure Δ (2 * D) p s
  have hc : 0 ≤ c ∧ c ≤ 1 := Paths.closure_mem hp hp' hs hs'
  refine .marked (u := p) (s := s) (t := Real.sqrt (p * c))
    ⟨hη, hz, hz', hp, hp', hs, hs', Real.sqrt_nonneg _, ?_, by decide, hroot, le_rfl, ?_, ?_⟩
  · exact Real.sqrt_le_one.mpr ((mul_le_of_le_one_right hp hc.2).trans hp')
  · exact (Real.sq_sqrt (mul_nonneg hp hc.1)).le
  · refine ha.trans_eq ?_
    change s * (Real.sqrt (p * c) * c) ^ r * z ^ r =
      s * (z * Real.sqrt (p * c) * c) ^ r
    rw [mul_assoc, mul_comm (_ ^ r), ← mul_pow, mul_assoc z]

variable {α q : ℝ}

private theorem closure_lower (hD : 1 ≤ D) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hp : p * (Δ + 1 : ℕ) = α) :
    let s := p / D
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ D * s = p ∧
      (1 - α) ^ 2 ≤ Paths.closure Δ D p s := by
  intro s
  have hd : 1 ≤ (↑D : ℝ) := by exact_mod_cast hD
  have hd' : 0 < (D : ℝ) := lt_of_lt_of_le zero_lt_one hd
  have hΔ : 1 ≤ (↑(Δ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos Δ
  have hΔ' : 0 < (↑(Δ + 1 : ℕ) : ℝ) := by positivity
  have hp0 : 0 ≤ p := nonneg_of_mul_nonneg_left (hp ▸ hα : 0 ≤ p * (Δ + 1 : ℕ)) hΔ'
  have hp1 : p ≤ 1 := (le_mul_of_one_le_right hp0 hΔ).trans (hp.le.trans hα')
  have hs : 0 ≤ s := div_nonneg hp0 hd'.le
  have hs' : s ≤ 1 := (div_le_self hp0 hd).trans hp1
  have hroot : (D : ℝ) * s = p := mul_div_cancel₀ _ hd'.ne'
  refine ⟨hp0, hp1, hs, hs', hroot, ?_⟩
  have hpow (x : ℝ) (n : ℕ) (hx : x ≤ 1) (he : (n : ℝ) * x = α) :
      1 - α ≤ (1 - x) ^ n := by
    rw [sub_eq_add_neg 1 x]
    have hb := one_add_mul_le_pow (show -2 ≤ -x by linarith) n
    rw [mul_neg, he] at hb
    exact hb
  rw [Paths.closure, mul_pow, ← pow_mul, sq]
  refine mul_le_mul (hpow _ _ hp1 ((mul_comm _ _).trans hp)) (hpow _ _ hs' ?_)
    (sub_nonneg.mpr hα') (pow_nonneg (sub_nonneg.mpr hp1) _)
  rw [Nat.cast_mul, mul_comm (↑D : ℝ), mul_assoc, hroot, mul_comm, hp]

/-- A dimension-free explicit specialization. For fixed `α` in the open unit interval
take `p = α / (Δ+1)`. The amplitude budget has only one factor of the incidence
and a power `1 + r/2` of the degree plus one in the denominator. -/
theorem Rates.explicit (hD : 1 ≤ D) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hp : p * (Δ + 1 : ℕ) = α) (hz : 0 ≤ z) (hz' : z ≤ 1) (hη : 0 ≤ η)
    (ha : η ≤ p / (2 * D) * ((1 - α) ^ 3 * Real.sqrt p * z) ^ r) :
    Rates Δ (2 * D) r 2 η p z := by
  let s := p / (2 * D)
  have hm := closure_lower (D := 2 * D) (by omega) hα hα' hp
  dsimp only at hm
  rw [Nat.cast_mul, Nat.cast_ofNat] at hm
  obtain ⟨hp0, hp1, hs, hs', hroot, hc⟩ := hm
  refine Rates.locations hp0 hp1 hs hs' (by push_cast; exact hroot.le) hz hz' hη (ha.trans ?_)
  let c := Paths.closure Δ (2 * D) p s
  have hc0 : 0 ≤ c := (sq_nonneg _).trans hc
  have hroot' : 1 - α ≤ Real.sqrt c := (Real.le_sqrt (sub_nonneg.mpr hα') hc0).mpr hc
  have hbase : (1 - α) ^ 3 * Real.sqrt p ≤ Real.sqrt (p * c) * c := by
    rw [Real.sqrt_mul hp0]
    calc
      _ = Real.sqrt p * (1 - α) * (1 - α) ^ 2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hroot' (Real.sqrt_nonneg _)) hc
        (sq_nonneg _) (by positivity)
  change s * _ ≤ s * (Real.sqrt (p * c) * c) ^ r * z ^ r
  rw [mul_pow _ z, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (pow_nonneg (sub_nonneg.mpr hα') _) (Real.sqrt_nonneg _))
      hbase _) hs) (pow_nonneg hz _)

/-- Directly target a desired local stochastic rate `q` for the observed correction.
The logical estimate uses `z = √(6r(Δ+1)q)`. -/
theorem Rates.target (hD : 1 ≤ D) (hr : 1 ≤ r) (hq : 0 ≤ q)
    (hq' : 6 * r * (Δ + 1 : ℝ) * q ≤ 1) (hη : 0 ≤ η)
    (ha : 24 * D * r * (Δ + 1 : ℝ) * η ≤ Real.sqrt q ^ r) :
    let p := (6 * r * (Δ + 1 : ℝ))⁻¹
    let z := Real.sqrt (6 * r * (Δ + 1 : ℝ) * q)
    p * z ^ 2 = q ∧ Rates Δ (2 * D) r 2 η p z := by
  intro p z
  let N := 6 * r * (Δ + 1 : ℝ)
  let α := (6 * (r : ℝ))⁻¹
  have hd : 1 ≤ (↑D : ℝ) := by exact_mod_cast hD
  have hr' : 1 ≤ (↑r : ℝ) := by exact_mod_cast hr
  have hn : 0 < N := by unfold N; positivity
  have hα : 0 ≤ α := by unfold α; positivity
  have hα' : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 6 * (r : ℝ))
  have hp0 : 0 ≤ p := inv_nonneg.mpr hn.le
  have hp : p * (Δ + 1 : ℕ) = α := by
    unfold p α
    push_cast
    field_simp
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have he : p * z ^ 2 = q := by
    change N⁻¹ * Real.sqrt (N * q) ^ 2 = q
    rw [Real.sq_sqrt (mul_nonneg hn.le hq), inv_mul_cancel_left₀ hn.ne']
  refine ⟨he, Rates.explicit hD hα hα' hp hz (Real.sqrt_le_one.mpr hq') hη ?_⟩
  have hpow : (2 : ℝ)⁻¹ ≤ (1 - α) ^ (3 * r) := by
    have hb := one_add_mul_le_pow (show -2 ≤ -α by linarith) (3 * r)
    have he' : (↑(3 * r : ℕ) : ℝ) * α = 2⁻¹ := by
      unfold α
      push_cast
      field_simp
      ring
    rw [mul_neg, he'] at hb
    rw [sub_eq_add_neg]
    linarith
  have hroot : Real.sqrt p * z = Real.sqrt q := by
    rw [← he, Real.sqrt_mul hp0, Real.sqrt_sq hz]
  rw [mul_assoc ((1 - α) ^ 3), hroot, mul_pow, ← pow_mul]
  calc
    _ ≤ p / (2 * D) * (2⁻¹ * Real.sqrt q ^ r) := by
      unfold p
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)

/-- Whole-location estimate for a channel difference. The physical strength
`a` is the *full* diamond distance at each location. -/
theorem Rates.channel (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hroot : (D : ℝ) * s ≤ p) (hz : 0 ≤ z) (hz' : z ≤ 1) (ha : 0 ≤ a)
    (h : a ≤ s * (p * z * Paths.closure Δ D p s ^ 2) ^ r) :
    Rates Δ D r 1 a p z := by
  let c := Paths.closure Δ D p s
  have hc : 0 ≤ c ∧ c ≤ 1 := Paths.closure_mem hp hp' hs hs'
  refine .marked (u := p) (s := s) (t := p * c)
    ⟨ha, hz, hz', hp, hp', hs, hs', mul_nonneg hp hc.1, ?_, by decide, hroot,
      le_rfl, ?_, h.trans_eq ?_⟩
  · exact (mul_le_of_le_one_right hp hc.2).trans hp'
  · rw [pow_one]
  · change s * (p * z * c ^ 2) ^ r = s * (z * (p * c) * c) ^ r
    ring

/-- Target rate `q` with a bound on the local half-diamond distance `δ`. Compared
with taking the square root of the infidelity and applying `Rates.target`, only one
power of the degree and location incidence is needed. -/
theorem Rates.channel_target {δ : ℝ} (hD : 1 ≤ D) (hr : 1 ≤ r) (hq : 0 ≤ q)
    (hq' : 8 * r * (Δ + 1 : ℝ) * q ≤ 1) (hδ : 0 ≤ δ)
    (ha : 32 * D * r * (Δ + 1 : ℝ) * δ ≤ q ^ r) :
    let p := (8 * r * (Δ + 1 : ℝ))⁻¹
    let z := 8 * r * (Δ + 1 : ℝ) * q
    p * z ^ 1 = q ∧ Rates Δ (1 * D) r 1 (2 * δ) p z := by
  intro p z
  let α := (8 * (r : ℝ))⁻¹
  have hd : 1 ≤ (↑D : ℝ) := by exact_mod_cast hD
  have hr' : 1 ≤ (↑r : ℝ) := by exact_mod_cast hr
  have hα : 0 ≤ α := by unfold α; positivity
  have hα' : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 8 * (r : ℝ))
  have hp : p * (Δ + 1 : ℕ) = α := by
    unfold p α
    push_cast
    field_simp
  have he : p * z = q := inv_mul_cancel_left₀ (by positivity) _
  obtain ⟨hp0, hp1, hs, hs', hroot, hc⟩ := closure_lower hD hα hα' hp
  rw [pow_one, he, one_mul]
  refine ⟨rfl, Rates.channel hp0 hp1 hs hs' hroot.le (by unfold z; positivity) hq'
    (by positivity) ?_⟩
  have hpow : (2 : ℝ)⁻¹ ≤ (1 - α) ^ (4 * r) := by
    have hb := one_add_mul_le_pow (show -2 ≤ -α by linarith) (4 * r)
    have he' : (↑(4 * r : ℕ) : ℝ) * α = 2⁻¹ := by
      unfold α
      push_cast
      field_simp
      ring
    rw [mul_neg, he'] at hb
    rw [sub_eq_add_neg]
    linarith
  rw [he, mul_pow]
  calc
    _ ≤ p / D * (q ^ r * 2⁻¹) := by
      unfold p
      field_simp
      linarith
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hpow.trans ?_) (pow_nonneg hq _)) hs
      rw [pow_mul, show 4 = 2 * 2 from rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (sq_nonneg _) hc _) _

namespace Paths

variable {Ω L V : Type*} [Fintype Ω] [Finite L] [Fintype V] [DecidableEq V] [DecidableEq L]
  {P : Paths Ω L V} {G : SimpleGraph V} [DecidableRel G.Adj] {w : Ω → ℂ}

/-- Rooted transfer under either counting bound. -/
theorem Bounds.norm_sum_report_le (h : P.Bounds G w Δ D r m a)
    (hr : Rates Δ D r m a p z) (R : Finset V) :
    ‖∑ ω with R ⊆ P.report ω, w ω‖ ≤ (p * z ^ m) ^ #R := by
  cases hr with
  | site h' => exact h.site_report_le h' R
  | marked h' =>
    exact (h.marked_report_le h' R).trans
      (pow_le_pow_left₀ (mul_nonneg h'.hu (pow_nonneg h'.hz _))
        (mul_le_mul_of_nonneg_right h'.sites (pow_nonneg h'.hz _)) _)

/-- The rooted bound applies to a readout law obtained by summing the paths. -/
theorem Bounds.isLocalStochasticSet (h : P.Bounds G w Δ D r m a)
    (hr : Rates Δ D r m a p z) {S : Type*} [Fintype S] {μ : S → ℝ} {C : S → Finset V}
    (hμ : ∀ R, ∑ s with R ⊆ C s, μ s = (∑ ω with R ⊆ P.report ω, w ω).re) :
    SmallSetFlip.IsLocalStochasticSet μ C (p * z ^ m) := by
  intro R
  rw [hμ]
  exact (Complex.re_le_norm _).trans (h.norm_sum_report_le hr R)

/-- Unrooted transfer for a test vanishing on paths without a costly component. -/
theorem Bounds.norm_sum_total_le (h : P.Bounds G w Δ D r m a)
    (hr : Rates Δ D r m a p z) (d : ℕ) (hgood : ∀ ω, ω ∉ P.bad G d → w ω = 0) :
    ‖∑ ω, w ω‖ ≤ Real.exp (z ^ d * (Fintype.card V * p)) - 1 := by
  cases hr with
  | site h' =>
    have he : ∑ ω ∈ P.bad G d, w ω = ∑ ω, w ω :=
      sum_subset (subset_univ _) fun ω _ hn => hgood ω hn
    rw [← he]
    exact h.norm_sum_bad_le h' d
  | marked h' =>
    refine (h.marked_total_le h' d hgood).trans ?_
    exact sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h'.roots (Nat.cast_nonneg _)) (pow_nonneg h'.hz _))) le_rfl

end Paths

end SyndromeTransfer
