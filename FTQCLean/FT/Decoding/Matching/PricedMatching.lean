/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Witness
import FTQCLean.FT.Decoding.Matching.MinCostDecoder

/-!
# Matching with a price for unmatched defects

Let `z` be an error on the edges of a detector graph with open vertices `O`, let
`σ = relBd ends O z` be its syndrome, and let `ℓ ≥ 0` be edge lengths. A chain `c` leaves the
vertices of `σ + relBd ends O c` *free*. For a price `τ`, `IsPricedOpt ends O ℓ τ σ c` says that
`c` minimizes `length + τ · (number of free vertices)` over all chains.

This is the problem that a primal-dual matching algorithm with uniform growth (sparse blossom,
parity blossom) has solved at time `τ`: its dual variables certify optimality, with every free
defect at radius `τ` (`FTQCLean/FT/Decoding/Matching/GrowthState.lean`). The analysis below uses
only the optimality, so it covers every implementation and needs no blossoms.

## Main result

* `IsPricedOpt.exists_path`: if `v` is free, there is a path `K` from `v` to an open vertex or to
  another free vertex with `ℓ(K \ z) + τ ≤ ℓ(K ∩ z)`. The proof is one exchange: adding `K`
  to `c` matches `v`, so it must cost at least `τ`.
-/

open Finset Peeling UnionFind

namespace MatchingGrowth

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-! ### Walks as lists of darts -/

section Walks

variable (ends : E → V × V) (O : V → Prop)

/-- The end of the dart `j`; its start is `endOf ends j`. -/
def tgt (j : E × Bool) : V := endOf ends (j.1, !j.2)

/-- The list of darts `l` is a walk from `v` to `w` that uses no loop and visits no open vertex
before its end. -/
def IsWalk : V → List (E × Bool) → V → Prop
  | v, [], w => v = w
  | v, j :: l, w => endOf ends j = v ∧ ¬ O v ∧ endOf ends j ≠ tgt ends j ∧ IsWalk (tgt ends j) l w

variable {ends O}

omit [DecidableEq V] [Fintype E] in
theorem exists_dart {i : E} {u v : V} (h : LabelledCycles.footprint ends i = s(u, v)) :
    ∃ b, endOf ends (i, b) = u ∧ tgt ends (i, b) = v := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨false, h1, h2⟩
  · exact ⟨true, h2, h1⟩

omit [DecidableEq V] [Fintype E] in
/-- A walk in the graph of `S` that reaches a vertex with the property `Q ⊇ O` has a prefix that is
a walk of darts and ends at the first such vertex. -/
theorem exists_isWalk {S : Finset E} {Q : V → Prop} (hQ : ∀ v, O v → Q v) {u x : V}
    (p : (LabelledCycles.graph ends S).Walk u x) (hx : Q x) :
    ∃ w l, Q w ∧ IsWalk ends O u l w ∧ (∀ j ∈ l, j.1 ∈ S) ∧
      (l.map fun j => LabelledCycles.footprint ends j.1).Sublist p.edges := by
  induction p with
  | nil => exact ⟨_, [], hx, rfl, by simp, by simp⟩
  | @cons u v x hadj p ih =>
    by_cases hu : Q u
    · exact ⟨u, [], hu, rfl, by simp, by simp⟩
    · obtain ⟨w, l, hw, hl, hS, hsub⟩ := ih hx
      obtain ⟨hne, i, hi, hfoot⟩ := id hadj
      obtain ⟨b, h1, h2⟩ := exists_dart hfoot
      refine ⟨w, (i, b) :: l, hw, ⟨h1, fun h => hu (hQ u h), ?_, h2 ▸ hl⟩, ?_, ?_⟩
      · rw [h1, h2]; exact hne
      · exact List.forall_mem_cons.2 ⟨hi, hS⟩
      · have h := hsub.cons_cons (LabelledCycles.footprint ends i)
        rw [SimpleGraph.Walk.edges_cons, ← hfoot]
        exact h

/-- The set of edges of a list of darts. -/
def edgesOf [DecidableEq E] (l : List (E × Bool)) : Finset E := (l.map Prod.fst).toFinset

omit [DecidableEq V] [Fintype E] in
theorem mem_edgesOf [DecidableEq E] {l : List (E × Bool)} {e : E} :
    e ∈ edgesOf l ↔ ∃ j ∈ l, j.1 = e := by
  simp [edgesOf]

/-- The boundary of a walk without repeated edges consists of its two ends. -/
theorem bd_indicator_of_isWalk [DecidableEq E] {l : List (E × Bool)} {v w : V}
    (hl : IsWalk ends O v l w) (hnd : (l.map Prod.fst).Nodup) :
    bd ends (F2.indicator (edgesOf l)) = EndpointPairing.mark v w := by
  induction l generalizing v with
  | nil =>
    obtain rfl : v = w := hl
    have : F2.indicator (edgesOf ([] : List (E × Bool))) = 0 := by
      funext e; simp [edgesOf]
    rw [this, map_zero, EndpointPairing.mark, F2.vec_add_self]
  | cons j l ih =>
    obtain ⟨h1, -, -, h3⟩ := hl
    obtain ⟨hj, hnd⟩ := List.nodup_cons.1 hnd
    have hjl : j.1 ∉ edgesOf l := fun h => hj (List.mem_toFinset.1 h)
    have hcons : edgesOf (j :: l) = insert j.1 (edgesOf l) := List.toFinset_cons
    have hsplit : F2.indicator (edgesOf (j :: l)) =
        Pi.single j.1 1 + F2.indicator (edgesOf l) := by
      funext e
      by_cases he : e = j.1
      · subst he
        simp [F2.indicator_apply, hjl, hcons]
      · simp [F2.indicator_apply, hcons, he]
    have hm : bd ends (Pi.single j.1 1) = EndpointPairing.mark v (tgt ends j) := by
      rw [bd_single, ← h1]
      obtain ⟨e, b⟩ := j
      cases b
      · rfl
      · exact add_comm _ _
    rw [hsplit, map_add, ih h3 hnd, hm]
    simp only [EndpointPairing.mark]
    rw [add_assoc, ← add_assoc (Pi.single (tgt ends j) 1), F2.vec_add_self, zero_add]

end Walks

/-! ### Priced optima -/

section Priced

variable [Fintype V] (ends : E → V × V) (O : V → Prop) [DecidablePred O]

/-- The vertices left unmatched by the chain `c` for the syndrome `σ`. -/
def free (σ : V → F2) (c : E → F2) : Finset V := univ.filter fun v => (σ + relBd ends O c) v ≠ 0

/-- `c` minimizes the length plus `τ` for every free vertex. -/
def IsPricedOpt (ℓ : E → ℝ) (τ : ℝ) (σ : V → F2) (c : E → F2) : Prop :=
  ∀ c' : E → F2, F2.cost ℓ c + τ * #(free ends O σ c) ≤ F2.cost ℓ c' + τ * #(free ends O σ c')

variable {ends O} {ℓ : E → ℝ} {τ : ℝ} {z c : E → F2} {σ : V → F2}

theorem mem_free {v : V} : v ∈ free ends O σ c ↔ (σ + relBd ends O c) v ≠ 0 := by simp [free]

/-- For the syndrome of `z` the free vertices are the boundary of `z + c`. -/
theorem mem_free_relBd {v : V} :
    v ∈ free ends O (relBd ends O z) c ↔ relBd ends O (z + c) v ≠ 0 := by
  rw [mem_free, map_add]

theorem not_open_of_mem_free {v : V} (hv : v ∈ free ends O (relBd ends O z) c) : ¬ O v :=
  fun h => mem_free_relBd.1 hv (relBd_apply_of_open _ _ _ h)

/-- There is a priced optimum for every price. -/
theorem exists_isPricedOpt (ℓ : E → ℝ) (τ : ℝ) (σ : V → F2) : ∃ c, IsPricedOpt ends O ℓ τ σ c := by
  classical
  obtain ⟨c, -, hc⟩ := exists_min_image (univ : Finset (E → F2))
    (fun c => F2.cost ℓ c + τ * #(free ends O σ c)) ⟨0, mem_univ _⟩
  exact ⟨c, fun c' => hc c' (mem_univ _)⟩

omit [DecidableEq V] [Fintype V] in
/-- Exchange on a set `A` of edges on which exactly one of `z`, `c` is present. -/
theorem cost_add_indicator [DecidableEq E] {A : Finset E} (hA : ∀ e ∈ A, z e + c e ≠ 0) :
    F2.cost ℓ (c + F2.indicator A) + ∑ e ∈ A with z e = 0, ℓ e =
      F2.cost ℓ c + ∑ e ∈ A with z e ≠ 0, ℓ e := by
  unfold F2.cost
  rw [sum_filter, sum_filter, ← sum_filter_add_sum_filter_not univ (· ∈ A),
    ← sum_filter_add_sum_filter_not (s := univ) (p := (· ∈ A))
      (f := fun i => if c i = 0 then 0 else ℓ i)]
  have h1 : ∑ e with e ∉ A, (if (c + F2.indicator A) e = 0 then 0 else ℓ e) =
      ∑ e with e ∉ A, if c e = 0 then 0 else ℓ e :=
    sum_congr rfl fun e he => by simp [F2.indicator_apply, (mem_filter.1 he).2]
  have h2 : ∑ e with e ∈ A, (if (c + F2.indicator A) e = 0 then 0 else ℓ e) +
      ∑ e ∈ A, (if z e = 0 then ℓ e else 0) =
      ∑ e with e ∈ A, (if c e = 0 then 0 else ℓ e) + ∑ e ∈ A, if z e ≠ 0 then ℓ e else 0 := by
    rw [filter_mem_eq_inter, univ_inter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    have := hA e he
    rcases F2.eq_zero_or_eq_one (z e) with hz | hz <;>
      rcases F2.eq_zero_or_eq_one (c e) with hc | hc <;>
      simp_all [F2.indicator_apply, F2.add_self]
  rw [h1]
  linarith

/-- **The path of a free vertex.** Let `c` be optimal for the price `τ` and the syndrome of `z`.
From every free vertex `v` a path of edges `K` leads to an open vertex or another free vertex,
with `ℓ(K \ z) + τ ≤ ℓ(K ∩ z)`. -/
theorem IsPricedOpt.exists_path [DecidableEq E] (hτ : 0 ≤ τ)
    (hc : IsPricedOpt ends O ℓ τ (relBd ends O z) c) {v : V}
    (hv : v ∈ free ends O (relBd ends O z) c) :
    ∃ w l, IsWalk ends O v l w ∧ (l.map Prod.fst).Nodup ∧ l ≠ [] ∧
      ∑ e ∈ edgesOf l with z e = 0, ℓ e + τ ≤ ∑ e ∈ edgesOf l with z e ≠ 0, ℓ e := by
  classical
  set S : Finset E := univ.filter fun e => (z + c) e ≠ 0 with hS
  have hvO := not_open_of_mem_free hv
  let Q : V → Prop := fun w => O w ∨ (w ≠ v ∧ w ∈ free ends O (relBd ends O z) c)
  -- some vertex of the cluster of `v` is open or free
  obtain ⟨x, hxv, hx⟩ : ∃ x ∈ cluster ends S v, Q x := by
    by_contra hno
    push Not at hno
    have hopen : ∀ w ∈ cluster ends S v, ¬ O w := fun w hw h => hno w hw (Or.inl h)
    have h1 := sum_relBd_eq (ends := ends) hopen (z + c)
    have h2 : ∑ e with Crosses ends (cluster ends S v) e, (z + c) e = 0 := by
      refine sum_eq_zero fun e he => ?_
      by_contra hne
      exact not_crosses_of_mem (X := S) (mem_filter.2 ⟨mem_univ _, hne⟩) v (mem_filter.1 he).2
    have h3 : ∑ w ∈ cluster ends S v, relBd ends O (z + c) w = relBd ends O (z + c) v := by
      refine sum_eq_single_of_mem v (self_mem_cluster S v) fun w hw hwv => ?_
      by_contra hne
      exact hno w hw (Or.inr ⟨hwv, mem_free_relBd.2 hne⟩)
    rw [h2, h3] at h1
    exact mem_free_relBd.1 hv h1
  obtain ⟨p, hp⟩ := (mem_cluster.1 hxv).exists_isPath
  obtain ⟨w, l, hw, hl, hlS, hsub⟩ := exists_isWalk (O := O) (Q := Q) (fun _ h => Or.inl h) p hx
  have hnd : (l.map Prod.fst).Nodup := by
    have h := hsub.nodup hp.isTrail.edges_nodup
    rw [show (l.map fun j => LabelledCycles.footprint ends j.1) =
      (l.map Prod.fst).map (LabelledCycles.footprint ends) by simp] at h
    exact h.of_map
  have hwv : w ≠ v := by
    rcases hw with h | h
    · exact fun h' => hvO (h' ▸ h)
    · exact h.1
  refine ⟨w, l, hl, hnd, ?_, ?_⟩
  · rintro rfl
    exact hwv (Eq.symm hl)
  have hA : ∀ e ∈ edgesOf l, z e + c e ≠ 0 := fun e he => by
    obtain ⟨j, hj, rfl⟩ := mem_edgesOf.1 he
    exact (mem_filter.1 (hlS j hj)).2
  have h1 := cost_add_indicator (ℓ := ℓ) hA
  -- the exchange matches `v` and frees no vertex
  have h2 : #(free ends O (relBd ends O z) (c + F2.indicator (edgesOf l))) + 1 ≤
      #(free ends O (relBd ends O z) c) := by
    rw [← card_erase_add_one hv]
    refine Nat.add_le_add_right (card_le_card fun u hu => ?_) 1
    have huO := not_open_of_mem_free hu
    rw [mem_free_relBd, ← add_assoc, map_add, Pi.add_apply, relBd_eq_ite (F2.indicator _),
      ite_eq_right huO, bd_indicator_of_isWalk hl hnd] at hu
    have hfree : ∀ y, y ∈ free ends O (relBd ends O z) c → relBd ends O (z + c) y = 1 :=
      fun y hy => F2.eq_one_of_ne_zero (mem_free_relBd.1 hy)
    by_cases huv : u = v
    · subst huv
      exact absurd (by simp [hfree u hv, EndpointPairing.mark, hwv, F2.add_self]) hu
    · refine mem_erase.2 ⟨huv, ?_⟩
      by_cases huw : u = w
      · subst huw
        exact (hw.resolve_left huO).2
      · rw [mem_free_relBd]
        simpa [EndpointPairing.mark, huv, huw] using hu
  have h3 := hc (c + F2.indicator (edgesOf l))
  have h4 : (#(free ends O (relBd ends O z) (c + F2.indicator (edgesOf l))) : ℝ) + 1 ≤
      #(free ends O (relBd ends O z) c) := by exact_mod_cast h2
  nlinarith [mul_le_mul_of_nonneg_left h4 hτ]

end Priced

end MatchingGrowth
