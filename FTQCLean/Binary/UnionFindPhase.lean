/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind

/-!
# The phase of the union-find growth

Algorithm 1 of Delfosse–Nickerson (arXiv:1709.06218v3) grows every odd cluster by one
half-edge per round (`UnionFind.grow`). The proof of Theorem 1 charges each round of growth of
an odd cluster to a newly grown half-edge of the error. For this charge to be counted once, a
newly grown half-edge must not be grown by two different odd clusters in the same round. This
file proves that it is not, by a parity invariant of the growth; the source does not state it
(`docs/paper-gaps/dn_cluster_diameter.tex`).

In the subdivided graph (`UnionFind.halfGraph`) a cluster is *saturated* (`IsSaturated`) if
every half-edge at each of its vertices is grown, and *tip-free* (`IsTipFree`) if every
midpoint in it has both or neither of its halves grown. The invariant (`PhaseInv`): every
cluster is tip-free or saturated, and either every odd cluster is tip-free or every odd cluster
is saturated. A round from tip-free odd clusters grows half-edges from their vertices only and
produces saturated clusters; a round from saturated odd clusters completes their midpoints only
and produces tip-free clusters (`phaseInv_grow`). The growth starts tip-free
(`phaseInv_initHalves`).

## Main results

* `phaseInv_iterate`: the invariant holds after every number of rounds.
* `reachable_of_mem_grow`: **a half-edge grown in a round is grown by one odd cluster only**:
  two odd clusters at which the same new half-edge is grown coincide.
* `exists_incident_of_isOdd`: every odd cluster grows a half-edge of the error at one of its
  own nodes.

Source: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
codes*, arXiv:1709.06218v3, Algorithm 1 and proof of Theorem 1. The invariant is not in the
source.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- The cluster of `p` is **saturated**: every half-edge at a vertex of the cluster is grown. -/
def IsSaturated (ends : E → V × V) (H : Finset (E × Bool)) (p : V ⊕ E) : Prop :=
  ∀ h : E × Bool, (halfGraph ends H).Reachable p (.inl (endOf ends h)) → h ∈ H

/-- The cluster of `p` is **tip-free**: a midpoint of the cluster with one half grown has its
other half grown. -/
def IsTipFree (ends : E → V × V) (H : Finset (E × Bool)) (p : V ⊕ E) : Prop :=
  ∀ e b, (e, b) ∈ H → (halfGraph ends H).Reachable p (.inr e) → (e, !b) ∈ H

/-- The **phase invariant** of the growth: every cluster is tip-free or saturated, and either
every odd cluster is tip-free or every odd cluster is saturated. -/
def PhaseInv [Fintype V] (ends : E → V × V) (O : V → Prop) (σ : V → F2)
    (H : Finset (E × Bool)) : Prop :=
  (∀ p, IsTipFree ends H p ∨ IsSaturated ends H p) ∧
    ((∀ p, IsOdd ends O H σ p → IsTipFree ends H p) ∨
      ∀ p, IsOdd ends O H σ p → IsSaturated ends H p)

variable {ends : E → V × V} {O : V → Prop}

omit [Fintype E] [DecidableEq E] in
/-- More grown half-edges give more links of the subdivided graph. -/
theorem halfGraph_mono {H H' : Finset (E × Bool)} (hHH' : H ⊆ H') :
    halfGraph ends H ≤ halfGraph ends H' :=
  fun _ _ ⟨h, hh, hpq⟩ => ⟨h, hHH' hh, hpq⟩

omit [Fintype E] [DecidableEq E] in
/-- A midpoint joined to a vertex has a grown half. -/
theorem exists_mem_of_reachable_inr {H : Finset (E × Bool)} {e : E} {v : V}
    (hr : (halfGraph ends H).Reachable (.inr e) (.inl v)) : ∃ b, (e, b) ∈ H := by
  obtain ⟨w⟩ := hr
  cases w with
  | cons hadj _ =>
    obtain ⟨h, hh, ⟨h1, -⟩ | ⟨-, h2⟩⟩ := hadj
    · cases h1
    · cases h2
      exact ⟨h.2, hh⟩

omit [Fintype E] [DecidableEq E] in
/-- A property preserved along links is preserved along reachability. -/
theorem of_reachable_of_adj {N : Type*} {G : SimpleGraph N} {Y : N → Prop}
    (hY : ∀ x y, Y x → G.Adj x y → Y y) {a b : N} (hab : G.Reachable a b) (ha : Y a) : Y b := by
  obtain ⟨w⟩ := hab
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hY _ _ ha hadj)

omit [Fintype E] [DecidableEq E] in
/-- Saturation is a property of the cluster. -/
theorem isSaturated_congr {H : Finset (E × Bool)} {p q : V ⊕ E}
    (hpq : (halfGraph ends H).Reachable p q) : IsSaturated ends H p ↔ IsSaturated ends H q :=
  ⟨fun h g hg => h g (hpq.trans hg), fun h g hg => h g (hpq.symm.trans hg)⟩

omit [Fintype E] [DecidableEq E] in
/-- Being tip-free is a property of the cluster. -/
theorem isTipFree_congr {H : Finset (E × Bool)} {p q : V ⊕ E}
    (hpq : (halfGraph ends H).Reachable p q) : IsTipFree ends H p ↔ IsTipFree ends H q :=
  ⟨fun h e b hb hr => h e b hb (hpq.trans hr), fun h e b hb hr => h e b hb (hpq.symm.trans hr)⟩

section Growth

variable [Fintype V]

omit [Fintype E] [DecidableEq E] in
/-- Oddness depends only on the vertices of the cluster. -/
theorem isOdd_iff_of_forall_iff {H H' : Finset (E × Bool)} {σ : V → F2} {p q : V ⊕ E}
    (h : ∀ v, (halfGraph ends H).Reachable p (.inl v) ↔
      (halfGraph ends H').Reachable q (.inl v)) :
    IsOdd ends O H σ p ↔ IsOdd ends O H' σ q := by
  classical
  unfold IsOdd
  have hs : ∑ v ∈ univ.filter (fun v => (halfGraph ends H).Reachable p (.inl v)), σ v =
      ∑ v ∈ univ.filter (fun v => (halfGraph ends H').Reachable q (.inl v)), σ v := by
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact h v
  rw [hs]
  simp only [h]

omit [Fintype E] [DecidableEq E] in
/-- Oddness is a property of the cluster. -/
theorem isOdd_congr {H : Finset (E × Bool)} {σ : V → F2} {p q : V ⊕ E}
    (hpq : (halfGraph ends H).Reachable p q) : IsOdd ends O H σ p ↔ IsOdd ends O H σ q :=
  isOdd_iff_of_forall_iff fun _ => ⟨fun h => hpq.symm.trans h, fun h => hpq.trans h⟩

omit [Fintype E] [DecidableEq E] in
/-- An odd cluster contains a vertex. -/
theorem exists_reachable_of_isOdd {H : Finset (E × Bool)} {σ : V → F2} {p : V ⊕ E}
    (hp : IsOdd ends O H σ p) : ∃ v, (halfGraph ends H).Reachable p (.inl v) := by
  classical
  by_contra h
  push Not at h
  have h1 := hp.2
  rw [Finset.filter_false_of_mem (fun v _ => h v), Finset.sum_empty] at h1
  exact zero_ne_one h1

/-- The half-edges grown in one round are those at a node of an odd cluster. -/
theorem mem_grow_iff {σ : V → F2} {H : Finset (E × Bool)} {h : E × Bool} :
    h ∈ grow ends O σ H ↔ h ∈ H ∨ ∃ p, IsOdd ends O H σ p ∧
      ((halfGraph ends H).Reachable p (.inl (endOf ends h)) ∨
        (halfGraph ends H).Reachable p (.inr h.1)) := by
  classical
  unfold grow
  simp [Finset.mem_union, Finset.mem_filter]

omit [Fintype E] [DecidableEq E] in
/-- From tip-free odd clusters, a new half-edge is not grown from its midpoint. -/
theorem not_reachable_inr_of_isTipFree {σ : V → F2} {H : Finset (E × Bool)}
    (hA : ∀ p, IsOdd ends O H σ p → IsTipFree ends H p) {h : E × Bool} (hh : h ∉ H)
    {p : V ⊕ E} (hp : IsOdd ends O H σ p) : ¬ (halfGraph ends H).Reachable p (.inr h.1) := by
  intro hr
  obtain ⟨v, hv⟩ := exists_reachable_of_isOdd hp
  obtain ⟨b, hb⟩ := exists_mem_of_reachable_inr (hr.symm.trans hv)
  have h2 := hA p hp h.1 b hb hr
  obtain ⟨e, c⟩ := h
  cases b <;> cases c <;> simp_all

omit [Fintype E] [DecidableEq E] in
/-- From saturated odd clusters, a new half-edge is not grown from its vertex. -/
theorem not_reachable_inl_of_isSaturated {σ : V → F2} {H : Finset (E × Bool)}
    (hB : ∀ p, IsOdd ends O H σ p → IsSaturated ends H p) {h : E × Bool} (hh : h ∉ H)
    {p : V ⊕ E} (hp : IsOdd ends O H σ p) :
    ¬ (halfGraph ends H).Reachable p (.inl (endOf ends h)) :=
  fun hr => hh (hB p hp h hr)

omit [Fintype E] [DecidableEq E] in
/-- **A new half-edge is grown by one odd cluster only.** Under the phase invariant, if a
half-edge not yet grown lies at a node of the odd cluster of `p` and at a node of the odd
cluster of `p'`, the two clusters coincide. -/
theorem reachable_of_mem_grow {σ : V → F2} {H : Finset (E × Bool)} (hP : PhaseInv ends O σ H)
    {h : E × Bool} (hh : h ∉ H) {p p' : V ⊕ E} (hp : IsOdd ends O H σ p)
    (hp' : IsOdd ends O H σ p')
    (hph : (halfGraph ends H).Reachable p (.inl (endOf ends h)) ∨
      (halfGraph ends H).Reachable p (.inr h.1))
    (hph' : (halfGraph ends H).Reachable p' (.inl (endOf ends h)) ∨
      (halfGraph ends H).Reachable p' (.inr h.1)) :
    (halfGraph ends H).Reachable p p' := by
  rcases hP.2 with hA | hB
  · have h1 := hph.resolve_right (not_reachable_inr_of_isTipFree hA hh hp)
    have h2 := hph'.resolve_right (not_reachable_inr_of_isTipFree hA hh hp')
    exact h1.trans h2.symm
  · have h1 := hph.resolve_left (not_reachable_inl_of_isSaturated hB hh hp)
    have h2 := hph'.resolve_left (not_reachable_inl_of_isSaturated hB hh hp')
    exact h1.trans h2.symm

/-- A link of the next round is a link of this round, or a new half-edge grown at a node of an
odd cluster. -/
theorem adj_grow {σ : V → F2} {H : Finset (E × Bool)} {x y : V ⊕ E}
    (hxy : (halfGraph ends (grow ends O σ H)).Adj x y) :
    (halfGraph ends H).Adj x y ∨ ∃ h ∉ H, ∃ p, IsOdd ends O H σ p ∧
      ((halfGraph ends H).Reachable p (.inl (endOf ends h)) ∨
        (halfGraph ends H).Reachable p (.inr h.1)) ∧
      ((x = .inl (endOf ends h) ∧ y = .inr h.1) ∨ (y = .inl (endOf ends h) ∧ x = .inr h.1)) := by
  obtain ⟨h, hh, hends⟩ := hxy
  by_cases hH : h ∈ H
  · exact Or.inl ⟨h, hH, hends⟩
  · obtain ⟨p, hp, hr⟩ := (mem_grow_iff.1 hh).resolve_left hH
    exact Or.inr ⟨h, hH, p, hp, hr, hends⟩

/-- A cluster of the next round containing no node of an odd cluster is a cluster of this
round. -/
theorem reachable_of_reachable_grow {σ : V → F2} {H : Finset (E × Bool)} {q : V ⊕ E}
    (hq : ∀ o, IsOdd ends O H σ o → ¬ (halfGraph ends (grow ends O σ H)).Reachable q o)
    {x : V ⊕ E} (hx : (halfGraph ends (grow ends O σ H)).Reachable q x) :
    (halfGraph ends H).Reachable q x := by
  have hle := halfGraph_mono (ends := ends) (subset_grow (ends := ends) (O := O) σ H)
  have hY : ∀ y y', ((halfGraph ends (grow ends O σ H)).Reachable q y ∧
      (halfGraph ends H).Reachable q y) → (halfGraph ends (grow ends O σ H)).Adj y y' →
      (halfGraph ends (grow ends O σ H)).Reachable q y' ∧ (halfGraph ends H).Reachable q y' := by
    rintro y y' ⟨hy, hy'⟩ hadj
    have hb : (halfGraph ends (grow ends O σ H)).Reachable q y' := hy.trans hadj.reachable
    refine ⟨hb, ?_⟩
    rcases adj_grow hadj with h | ⟨h, -, p, hp, hr, hends⟩
    · exact hy'.trans h.reachable
    · exfalso
      have hpab : (halfGraph ends H).Reachable p y ∨ (halfGraph ends H).Reachable p y' := by
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with hr | hr <;> simp [hr]
      refine hq p hp ?_
      rcases hpab with hpa | hpa
      · exact hy.trans (hpa.mono hle).symm
      · exact hb.trans (hpa.mono hle).symm
  exact (of_reachable_of_adj hY hx ⟨SimpleGraph.Reachable.refl _,
    SimpleGraph.Reachable.refl _⟩).2

/-- **The phase invariant is preserved by a round of growth.** -/
theorem phaseInv_grow {σ : V → F2} {H : Finset (E × Bool)} (hP : PhaseInv ends O σ H) :
    PhaseInv ends O σ (grow ends O σ H) := by
  set H' := grow ends O σ H with hH'
  have hsub : H ⊆ H' := subset_grow σ H
  -- clusters of the next round meeting no odd cluster
  have hiff : ∀ q, (∀ o, IsOdd ends O H σ o → ¬ (halfGraph ends H').Reachable q o) →
      ∀ x, (halfGraph ends H').Reachable q x ↔ (halfGraph ends H).Reachable q x :=
    fun q hq x => ⟨reachable_of_reachable_grow hq,
      fun h => h.mono (halfGraph_mono hsub)⟩
  have hodd_un : ∀ q, (∀ o, IsOdd ends O H σ o → ¬ (halfGraph ends H').Reachable q o) →
      ¬ IsOdd ends O H' σ q := by
    intro q hq hodd
    have hodd' : IsOdd ends O H σ q :=
      (isOdd_iff_of_forall_iff fun v => hiff q hq (.inl v)).1 hodd
    exact hq q hodd' (SimpleGraph.Reachable.refl _)
  have hstat_un : ∀ q, (∀ o, IsOdd ends O H σ o → ¬ (halfGraph ends H').Reachable q o) →
      IsTipFree ends H' q ∨ IsSaturated ends H' q := by
    intro q hq
    rcases hP.1 q with htf | hsat
    · left
      intro e b heb hr
      have hr' := (hiff q hq _).1 hr
      have hebH : (e, b) ∈ H := by
        by_contra hn
        obtain ⟨p, hp, hpr⟩ := (mem_grow_iff.1 heb).resolve_left hn
        have hv : (halfGraph ends H').Reachable q (.inl (endOf ends (e, b))) :=
          hr.trans (adj_of_mem heb).symm.reachable
        rcases hpr with hpr | hpr
        · exact hq p hp (hv.trans (hpr.mono (halfGraph_mono hsub)).symm)
        · exact hq p hp (hr.trans (hpr.mono (halfGraph_mono hsub)).symm)
      exact hsub (htf e b hebH hr')
    · exact Or.inr fun h hr => hsub (hsat h ((hiff q hq _).1 hr))
  -- clusters of the next round meeting an odd cluster, from tip-free odd clusters
  have hsat_A : (∀ p, IsOdd ends O H σ p → IsTipFree ends H p) →
      ∀ q o, IsOdd ends O H σ o → (halfGraph ends H').Reachable q o →
        IsSaturated ends H' q := by
    intro hA q o ho hqo
    have hY : ∀ x y, (IsOdd ends O H σ x ∨ IsSaturated ends H x) →
        (halfGraph ends H').Adj x y → IsOdd ends O H σ y ∨ IsSaturated ends H y := by
      intro x y hx hxy
      rcases adj_grow hxy with h | ⟨h, hh, p, hp, hr, hends⟩
      · rwa [← isOdd_congr h.reachable, ← isSaturated_congr h.reachable]
      have hr' := hr.resolve_right (not_reachable_inr_of_isTipFree hA hh hp)
      rcases hends with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · right
        intro g hg
        obtain ⟨b, hb⟩ := exists_mem_of_reachable_inr hg
        rcases hP.1 (.inr h.1) with htf | hsat
        · have h2 := htf h.1 b hb (SimpleGraph.Reachable.refl _)
          obtain ⟨e, c⟩ := h
          cases b <;> cases c <;> simp_all
        · exact hsat g hg
      · exact Or.inl ((isOdd_congr hr').1 hp)
    intro h hr
    rcases of_reachable_of_adj hY (hqo.symm.trans hr) (Or.inl ho) with hodd | hsat
    · exact mem_grow_iff.2 (Or.inr ⟨_, hodd, Or.inl (SimpleGraph.Reachable.refl _)⟩)
    · exact hsub (hsat h (SimpleGraph.Reachable.refl _))
  -- clusters of the next round meeting an odd cluster, from saturated odd clusters
  have htf_B : (∀ p, IsOdd ends O H σ p → IsSaturated ends H p) →
      ∀ q o, IsOdd ends O H σ o → (halfGraph ends H').Reachable q o →
        IsTipFree ends H' q := by
    intro hB q o ho hqo
    have hY : ∀ x y, (IsOdd ends O H σ x ∨ IsTipFree ends H x) →
        (halfGraph ends H').Adj x y → IsOdd ends O H σ y ∨ IsTipFree ends H y := by
      intro x y hx hxy
      rcases adj_grow hxy with h | ⟨h, hh, p, hp, hr, hends⟩
      · rwa [← isOdd_congr h.reachable, ← isTipFree_congr h.reachable]
      have hr' := hr.resolve_left (not_reachable_inl_of_isSaturated hB hh hp)
      rcases hends with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact Or.inl ((isOdd_congr hr').1 hp)
      · rcases hP.1 (.inl (endOf ends h)) with htf | hsat
        · exact Or.inr htf
        · exact absurd (hsat h (SimpleGraph.Reachable.refl _)) hh
    intro e b heb hr
    by_cases hodd : IsOdd ends O H σ (.inr e)
    · exact mem_grow_iff.2 (Or.inr ⟨_, hodd, Or.inr (SimpleGraph.Reachable.refl _)⟩)
    have htf : IsTipFree ends H (.inr e) :=
      (of_reachable_of_adj hY (hqo.symm.trans hr) (Or.inl ho)).resolve_left hodd
    have hebH : (e, b) ∈ H := by
      by_contra hn
      obtain ⟨p, hp, hpr⟩ := (mem_grow_iff.1 heb).resolve_left hn
      exact hodd ((isOdd_congr
        (hpr.resolve_left (not_reachable_inl_of_isSaturated hB hn hp))).1 hp)
    exact hsub (htf e b hebH (SimpleGraph.Reachable.refl _))
  refine ⟨fun q => ?_, ?_⟩
  · by_cases hq : ∃ o, IsOdd ends O H σ o ∧ (halfGraph ends H').Reachable q o
    · obtain ⟨o, ho, hqo⟩ := hq
      rcases hP.2 with hA | hB
      · exact Or.inr (hsat_A hA q o ho hqo)
      · exact Or.inl (htf_B hB q o ho hqo)
    · push Not at hq
      exact hstat_un q hq
  · rcases hP.2 with hA | hB
    · refine Or.inr fun q hq => ?_
      by_cases ht : ∃ o, IsOdd ends O H σ o ∧ (halfGraph ends H').Reachable q o
      · obtain ⟨o, ho, hqo⟩ := ht
        exact hsat_A hA q o ho hqo
      · push Not at ht
        exact absurd hq (hodd_un q ht)
    · refine Or.inl fun q hq => ?_
      by_cases ht : ∃ o, IsOdd ends O H σ o ∧ (halfGraph ends H').Reachable q o
      · obtain ⟨o, ho, hqo⟩ := ht
        exact htf_B hB q o ho hqo
      · push Not at ht
        exact absurd hq (hodd_un q ht)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The growth starts tip-free: both halves of every erased edge are grown. -/
theorem isTipFree_initHalves (ε : Finset E) (p : V ⊕ E) : IsTipFree ends (initHalves ε) p := by
  intro e b heb _
  simp only [initHalves, Finset.mem_product, Finset.mem_univ, and_true] at heb ⊢
  exact heb

omit [Fintype E] [DecidableEq E] in
/-- The phase invariant holds at the start. -/
theorem phaseInv_initHalves (σ : V → F2) (ε : Finset E) :
    PhaseInv ends O σ (initHalves ε) :=
  ⟨fun p => Or.inl (isTipFree_initHalves ε p),
    Or.inl fun p _ => isTipFree_initHalves ε p⟩

/-- **The phase invariant holds after every number of rounds.** -/
theorem phaseInv_iterate (σ : V → F2) (ε : Finset E) (n : ℕ) :
    PhaseInv ends O σ ((grow ends O σ)^[n] (initHalves ε)) := by
  induction n with
  | zero => exact phaseInv_initHalves σ ε
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact phaseInv_grow ih

end Growth

section Error

variable [Fintype V] [DecidableEq V] [DecidablePred O]

omit [DecidableEq E] in
/-- **An odd cluster grows a half-edge of the error at one of its own nodes.** If the syndrome
is the relative boundary of `z` and the cluster of `p` is odd, some half-edge of an edge of the
support of `z` is not yet grown and lies at a node of that cluster; it is grown in this round.
This strengthens `UnionFind.exists_grow_of_isOdd` by the location of the half-edge. -/
theorem exists_incident_of_isOdd {σ : V → F2} {z : E → F2} (hσ : relBd ends O z = σ)
    {H : Finset (E × Bool)} {p : V ⊕ E} (hodd : IsOdd ends O H σ p) :
    ∃ h : E × Bool, z h.1 ≠ 0 ∧ h ∉ H ∧
      ((halfGraph ends H).Reachable p (.inl (endOf ends h)) ∨
        (halfGraph ends H).Reachable p (.inr h.1)) := by
  classical
  by_contra hne
  push Not at hne
  set G := halfGraph ends H
  set W := univ.filter fun v => G.Reachable p (.inl v)
  have hgrown : ∀ h : E × Bool, z h.1 ≠ 0 → (G.Reachable p (.inl (endOf ends h)) ∨
      G.Reachable p (.inr h.1)) → h ∈ H := by
    intro h hz hr
    by_contra hH
    rcases hr with hr | hr
    · exact (hne h hz hH).1 hr
    · exact (hne h hz hH).2 hr
  have hclosed : ∀ (e : E) (b : Bool), z e ≠ 0 → endOf ends (e, b) ∈ W →
      endOf ends (e, !b) ∈ W := by
    intro e b hz hb
    have hrb : G.Reachable p (.inl (endOf ends (e, b))) := (mem_filter.1 hb).2
    have h1 : (e, b) ∈ H := hgrown _ hz (Or.inl hrb)
    have hm : G.Reachable p (.inr e) := hrb.trans (adj_of_mem h1).reachable
    have h2 : (e, !b) ∈ H := hgrown _ hz (Or.inr hm)
    exact mem_filter.2 ⟨mem_univ _, hm.trans (adj_of_mem h2).symm.reachable⟩
  have hiff : ∀ e : E, z e ≠ 0 → ((ends e).1 ∈ W ↔ (ends e).2 ∈ W) := fun e hz =>
    ⟨fun h => hclosed e false hz h, fun h => hclosed e true hz h⟩
  have hsum : ∑ v ∈ W, σ v = 0 := by
    rw [← hσ]
    have h1 : ∀ v ∈ W, relBd ends O z v = bd ends z v := fun v hv => by
      rw [relBd_eq_ite]; simp [hodd.1 v (mem_filter.1 hv).2]
    rw [Finset.sum_congr rfl h1]
    simp only [bd_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.mul_sum, sum_mark]
    by_cases hz : z e = 0
    · simp [hz]
    by_cases h : (ends e).2 ∈ W
    · simp [(hiff e hz).2 h, h, F2.add_self]
    · simp [mt (hiff e hz).1 h, h]
  have h1 := hodd.2
  change ∑ v ∈ W, σ v = 1 at h1
  rw [hsum] at h1
  exact zero_ne_one h1

end Error

end UnionFind
