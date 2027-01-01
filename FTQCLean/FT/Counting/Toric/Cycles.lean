/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SelfAvoidingWalks.ToricWalks
import FTQCLean.FT.Counting.Peierls

/-!
# A closed chain of the toric code that is not a stabilizer contains a simple nontrivial cycle

A chain `z` of the `L × L` toric code with no boundary is a sum of edge-disjoint simple cycles:
walk along edges of `z` without repeating a vertex until the walk would close, cut off the cycle and
repeat. If `z` is not a `Z` stabilizer, one of the cycles is not either.

## Main definitions

* `Toric.SimpleP u w`: the walk `(u, w)` visits no vertex twice.
* `Toric.SimpleC u w`: the closed walk `(u, w)` visits no vertex twice, except at its ends.

## Main statements

* `Toric.exists_cycle`: an edge set with no boundary contains a simple closed walk.
* `Toric.exists_nontrivial_cycle`: if the edge set is not a stabilizer, the walk can be taken not to
  be a stabilizer.
-/

open Finset GreedyMatching

namespace Toric

variable {L : ℕ}

/-- The walk visits no vertex twice. -/
def SimpleP (u : Site L) (w : List (Fin 4)) : Prop :=
  ∀ a b c, w = a ++ b ++ c → b ≠ [] → endpt u (a ++ b) ≠ endpt u a

/-- The closed walk visits no vertex twice, except that it ends where it starts. -/
def SimpleC (u : Site L) (w : List (Fin 4)) : Prop :=
  ∀ a b c, w = a ++ b ++ c → b ≠ [] → (a ≠ [] ∨ c ≠ []) → endpt u (a ++ b) ≠ endpt u a

theorem mem_edges_iff {u : Site L} {w : List (Fin 4)} {e : Edge L} :
    e ∈ edges u w ↔ ∃ a d c, w = a ++ d :: c ∧ e = edgeOf (endpt u a) d := by
  induction w generalizing u with
  | nil => simp
  | cons d w ih =>
    simp only [edges_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨a, d', c, rfl, rfl⟩)
      · exact ⟨[], d, w, rfl, rfl⟩
      · exact ⟨d :: a, d', c, rfl, rfl⟩
    · rintro ⟨a, d', c, h, rfl⟩
      match a, h with
      | [], h =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl rfl
      | x :: a, h =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨a, d', c, rfl, rfl⟩

/-- The vertices visited by the walk. -/
def visited (u : Site L) (w : List (Fin 4)) : Finset (Site L) := (w.inits.map (endpt u)).toFinset

theorem mem_visited {u x : Site L} {w : List (Fin 4)} :
    x ∈ visited u w ↔ ∃ a, a <+: w ∧ endpt u a = x := by
  simp [visited, List.mem_inits]

theorem visited_append_single (u : Site L) (w : List (Fin 4)) (d : Fin 4) :
    visited u (w ++ [d]) = insert (endpt u (w ++ [d])) (visited u w) := by
  ext x
  simp only [mem_visited, mem_insert, List.prefix_concat_iff]
  constructor
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl (by rw [ha])
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩

theorem SimpleP.tail {u : Site L} {d : Fin 4} {w : List (Fin 4)} (h : SimpleP u (d :: w)) :
    SimpleP (nb u d) w := fun a b c hw hb => h (d :: a) b c (by simp [hw]) hb

theorem SimpleP.prefix {u : Site L} {w w' : List (Fin 4)} (h : SimpleP u w) (hw : w' <+: w) :
    SimpleP u w' := by
  obtain ⟨t, rfl⟩ := hw
  exact fun a b c hw hb => h a b (c ++ t) (by simp [hw]) hb

theorem SimpleP.nodup (hL : 2 ≤ L) {u : Site L} {w : List (Fin 4)} (h : SimpleP u w) :
    (edges u w).Nodup := by
  induction w generalizing u with
  | nil => simp
  | cons d w ih =>
    rw [edges_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h.tail⟩
    obtain ⟨a, d', c, rfl, he⟩ := mem_edges_iff.1 hmem
    rcases eq_or_eq_of_edgeOf_eq he with h1 | h1
    · -- the walk returns to `u`
      exact h [] (d :: a) (d' :: c) (by simp) (by simp) (by simpa using h1)
    · rcases a with _ | ⟨x, a⟩
      · -- two steps back along the same edge
        simp only [endpt_nil] at h1 he
        rcases eq_or_eq_of_edgeOf_eq he.symm with h2 | h2
        · exact nb_ne hL u d h2.symm
        · exact h [] [d, d'] c (by simp) (by simp) (by simpa [h1] using h2.symm)
      · exact h [d] (x :: a) (d' :: c) (by simp) (by simp) (by simpa using h1)

theorem SimpleP.snoc {u : Site L} {w : List (Fin 4)} {d : Fin 4} (h : SimpleP u w)
    (hx : endpt u (w ++ [d]) ∉ visited u w) : SimpleP u (w ++ [d]) := by
  intro a b c hw hb
  rcases List.eq_nil_or_concat c with rfl | ⟨c', d', rfl⟩
  · rw [List.append_nil] at hw
    rw [← hw]
    intro heq
    refine hx (mem_visited.2 ⟨a, ?_, heq.symm⟩)
    obtain ⟨b', d'', rfl⟩ := List.eq_nil_or_concat b |>.resolve_left hb
    rw [List.concat_eq_append, ← List.append_assoc] at hw
    exact ⟨b', (List.append_inj' hw rfl).1.symm⟩
  · rw [List.concat_eq_append, ← List.append_assoc] at hw
    obtain ⟨hw1, -⟩ := List.append_inj' hw rfl
    exact h a b c' hw1 hb

/-- In `𝔽₂`, a vanishing sum of four terms, one of them `1`, has another term `1`. -/
theorem exists_other_of_sum (f : Fin 4 → F2) (hs : ∑ d, f d = 0) {d₀ : Fin 4} (h0 : f d₀ = 1) :
    ∃ d ≠ d₀, f d = 1 := by
  by_contra hno
  push Not at hno
  have : ∑ d, f d = f d₀ := by
    refine sum_eq_single d₀ (fun d _ hd => ?_) (by simp)
    have key : ∀ x : F2, x ≠ 1 → x = 0 := by decide
    exact key _ (hno d hd)
  rw [this, h0] at hs
  exact one_ne_zero hs

/-- The closed walk obtained when the walk `(u, a ++ b)` steps from its end back to `endpt u a`. -/
theorem simpleC_of_close {u : Site L} {a b : List (Fin 4)} {d : Fin 4}
    (hS : SimpleP u (a ++ b)) (hx : nb (endpt u (a ++ b)) d = endpt u a) :
    SimpleC (endpt u a) (b ++ [d]) := by
  intro a1 b1 c1 hc hb1 hac
  rw [← endpt_append, ← endpt_append]
  rcases List.eq_nil_or_concat c1 with rfl | ⟨c1', e1, rfl⟩
  · have ha1 : a1 ≠ [] := by simpa using hac
    obtain ⟨b1', d1, rfl⟩ := List.eq_nil_or_concat b1 |>.resolve_left hb1
    rw [List.append_nil, List.concat_eq_append, ← List.append_assoc] at hc
    obtain ⟨hb, hd⟩ := List.append_inj' hc rfl
    simp only [List.cons.injEq, and_true] at hd
    have h1 : a ++ (a1 ++ b1'.concat d1) = (a ++ b) ++ [d] := by
      rw [hb, hd, List.concat_eq_append]; simp
    rw [h1, endpt_append]
    simp only [endpt_cons, endpt_nil, hx]
    exact (hS a a1 b1' (by rw [hb, List.append_assoc]) ha1).symm
  · rw [List.concat_eq_append, ← List.append_assoc] at hc
    obtain ⟨hb, -⟩ := List.append_inj' hc rfl
    have := hS (a ++ a1) b1 c1' (by rw [hb]; simp) hb1
    simpa [List.append_assoc] using this

/-- The new edge closing the cycle is not an edge of the closed part. -/
theorem not_mem_edges_of_close (hL : 2 ≤ L) {u : Site L} {a b : List (Fin 4)} {d dl : Fin 4}
    {w' : List (Fin 4)} (hS : SimpleP u (a ++ b)) (hab : a ++ b = w' ++ [dl])
    (hx : nb (endpt u (a ++ b)) d = endpt u a) (hd : d ≠ opp dl) :
    edgeOf (endpt u (a ++ b)) d ∉ edges (endpt u a) b := by
  set v := endpt u (a ++ b) with hv_def
  intro hmem
  obtain ⟨a2, d', c2, rfl, he⟩ := mem_edges_iff.1 hmem
  rw [← endpt_append] at he
  rcases eq_or_eq_of_edgeOf_eq he with h1 | h1
  · exact hS (a ++ a2) (d' :: c2) [] (by simp) (by simp) (by rw [h1, hv_def]; simp)
  · rcases a2 with _ | ⟨y, a2⟩
    · simp only [List.append_nil] at he h1
      rcases eq_or_eq_of_edgeOf_eq he.symm with h2 | h2
      · exact hS a (d' :: c2) [] (by simp) (by simp) (by rw [← h2, hv_def]; simp)
      · rcases List.eq_nil_or_concat c2 with rfl | ⟨c2', e2, rfl⟩
        · have hw : a ++ [d'] = w' ++ [dl] := by simpa using hab
          obtain ⟨-, hd'⟩ := List.append_inj' hw rfl
          simp only [List.cons.injEq, and_true] at hd'
          subst hd'
          have : edgeOf v d = edgeOf v (opp d') := by
            rw [he, h2, edgeOf_opp]
          exact hd (edgeOf_injective hL v this)
        · refine hS (a ++ [d']) (c2' ++ [e2]) [] (by simp) (by simp) ?_
          have h3 : endpt u (a ++ [d']) = v := by rw [h2, endpt_append]; rfl
          rw [h3, hv_def]
          simp [List.concat_eq_append]
    · exact hS a (y :: a2) (d' :: c2) (by simp) (by simp) (by rw [h1, hx])

/-- **A boundaryless edge set contains a simple closed walk.** Walk along edges of `R` without
repeating a vertex; the vertex boundary of `R` vanishes, so at the end of the walk another edge of
`R` leaves. Either it reaches a new vertex, and the walk goes on, or it closes a cycle. -/
theorem find_cycle (hL : 2 ≤ L) {R : Finset (Edge L)}
    (hR : ∀ v, ∑ d, (if edgeOf v d ∈ R then (1 : F2) else 0) = 0) (n : ℕ) :
    ∀ (u : Site L) (w : List (Fin 4)), Fintype.card (Site L) - #(visited u w) = n → w ≠ [] →
      SimpleP u w → (∀ e ∈ edges u w, e ∈ R) →
      ∃ x c, c ≠ [] ∧ endpt x c = x ∧ SimpleC x c ∧ (edges x c).Nodup ∧ ∀ e ∈ edges x c, e ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u w hn hw hS hE
  obtain ⟨w', dl, hw'⟩ := List.eq_nil_or_concat w |>.resolve_left hw
  rw [List.concat_eq_append] at hw'
  set v := endpt u w with hv_def
  have hv : v = nb (endpt u w') dl := by simp [hv_def, hw', endpt_append]
  have hg : edgeOf v (opp dl) ∈ R := by
    rw [hv, edgeOf_opp]
    exact hE _ (by rw [hw', edges_append]; simp)
  obtain ⟨d, hd, hdR⟩ := exists_other_of_sum (fun d => if edgeOf v d ∈ R then (1 : F2) else 0)
    (hR v) (d₀ := opp dl) (by simp [hg])
  have hdR' : edgeOf v d ∈ R := by
    by_contra h
    simp [h] at hdR
  by_cases hx : nb v d ∈ visited u w
  · obtain ⟨a, ⟨b, hab⟩, hxa⟩ := mem_visited.1 hx
    subst hab
    refine ⟨endpt u a, b ++ [d], by simp, ?_, simpleC_of_close hS hxa.symm, ?_, ?_⟩
    · rw [← endpt_append, ← List.append_assoc, endpt_append, ← hv_def]
      simpa using hxa.symm
    · rw [edges_append, ← endpt_append, ← hv_def]
      simp only [edges_cons, edges_nil, List.nodup_append, List.nodup_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self, true_and, List.mem_singleton]
      refine ⟨?_, ?_⟩
      · have := hS.nodup hL
        rw [edges_append] at this
        exact this.of_append_right
      · intro e hmem e' he' hee
        subst he' hee
        exact not_mem_edges_of_close hL hS hw' hxa.symm hd hmem
    · intro e he
      rw [edges_append, List.mem_append] at he
      rcases he with he | he
      · exact hE e (by rw [edges_append]; exact List.mem_append_right _ he)
      · rw [← endpt_append, ← hv_def] at he
        simp only [edges_cons, edges_nil, List.mem_singleton] at he
        rw [he]; exact hdR'
  · have hlt : #(visited u w) < Fintype.card (Site L) := card_lt_univ_of_notMem hx
    refine ih (n - 1) (by omega) u (w ++ [d]) ?_ (by simp) (hS.snoc ?_) ?_
    · rw [visited_append_single, card_insert_of_notMem (by simpa [endpt_append] using hx)]
      omega
    · simpa [endpt_append] using hx
    · intro e he
      rw [edges_append, List.mem_append] at he
      rcases he with he | he
      · exact hE e he
      · simp only [← hv_def, edges_cons, edges_nil, List.mem_singleton] at he
        rw [he]; exact hdR'

theorem simpleP_single (hL : 2 ≤ L) (v : Site L) (d : Fin 4) : SimpleP v [d] := by
  intro a b c h hb
  rcases a with _ | ⟨x, a⟩
  · rcases b with _ | ⟨y, b⟩
    · exact absurd rfl hb
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have hb' : b = [] := (List.append_eq_nil_iff.1 h.symm).1
      subst hb'
      exact nb_ne hL v _
  · simp only [List.cons_append, List.cons.injEq] at h
    have := List.append_eq_nil_iff.1 h.2.symm
    exact absurd (List.append_eq_nil_iff.1 this.1).2 hb

theorem vec_eq_indicator {l : List (Edge L)} (hl : l.Nodup) : vec l = F2.indicator l.toFinset := by
  induction l with
  | nil => funext i; simp [F2.indicator_apply]
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    rw [vec_cons, ih hl.2]
    funext i
    simp only [Pi.add_apply, F2.indicator_apply, List.toFinset_cons, mem_insert,
      List.mem_toFinset, Pi.single_apply]
    by_cases h1 : i = e
    · subst h1; simp [hl.1]
    · simp [h1]

theorem boundary_vec_edges {x : Site L} {c : List (Fin 4)} (hc : endpt x c = x) :
    boundary (vec (edges x c)) = 0 := by
  rw [← relBd_toricEnds]
  exact relBd_vec_eq_zero (walk_edges x c) (Or.inl hc.symm)

/-- A simple closed walk inside `R`. -/
def IsCycleIn (R : Finset (Edge L)) (x : Site L) (c : List (Fin 4)) : Prop :=
  c ≠ [] ∧ endpt x c = x ∧ SimpleC x c ∧ (edges x c).Nodup ∧ ∀ e ∈ edges x c, e ∈ R

theorem exists_cycle (hL : 2 ≤ L) {R : Finset (Edge L)} (hne : R.Nonempty)
    (hR : boundary (F2.indicator R) = 0) : ∃ x c, IsCycleIn R x c := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨v, d, rfl⟩ := exists_edgeOf e
  have hR' : ∀ v, ∑ d, (if edgeOf v d ∈ R then (1 : F2) else 0) = 0 := fun v => by
    have := congrFun hR v
    rw [boundary_eq_sum_edgeOf] at this
    simpa [F2.indicator_apply] using this
  exact find_cycle hL hR' _ v [d] rfl (by simp) (simpleP_single hL v d) (by simp [he])

/-- **Decomposition into simple cycles.** If every simple closed walk inside a boundaryless edge
set `R` is a `Z` stabilizer, so is `R`. -/
theorem indicator_mem_of_cycles (hL : 2 ≤ L) (n : ℕ) :
    ∀ R : Finset (Edge L), #R = n → boundary (F2.indicator R) = 0 →
      (∀ x c, IsCycleIn R x c → vec (edges x c) ∈ (toricCode L hL).C_Z) →
      F2.indicator R ∈ (toricCode L hL).C_Z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hn hR hcyc
  rcases R.eq_empty_or_nonempty with rfl | hne
  · have : F2.indicator (∅ : Finset (Edge L)) = 0 := by funext i; simp [F2.indicator_apply]
    rw [this]; exact Submodule.zero_mem _
  obtain ⟨x, c, hC⟩ := exists_cycle hL hne hR
  obtain ⟨hc0, hcl, hsc, hnd, hsub⟩ := hC
  set R' := R \ (edges x c).toFinset
  have hsplit : F2.indicator R = F2.indicator R' + vec (edges x c) := by
    rw [vec_eq_indicator hnd]
    funext i
    simp only [Pi.add_apply, F2.indicator_apply, R', mem_sdiff, List.mem_toFinset]
    by_cases h1 : i ∈ edges x c
    · simp [h1, hsub i h1]
    · simp [h1]
  have hR'b : boundary (F2.indicator R') = 0 := by
    have := congrArg boundary hsplit
    rw [map_add, boundary_vec_edges hcl, add_zero, hR] at this
    exact this.symm
  have hlt : #R' < n := by
    rw [← hn]
    refine card_lt_card ⟨sdiff_subset, fun h => ?_⟩
    obtain ⟨d, c', rfl⟩ := List.exists_cons_of_ne_nil hc0
    have h1 := hsub _ (List.mem_cons_self ..)
    have := h h1
    simp [R'] at this
  rw [hsplit]
  refine Submodule.add_mem _ (ih _ hlt R' rfl hR'b fun y c' hc' => hcyc y c' ?_)
    (hcyc x c ⟨hc0, hcl, hsc, hnd, hsub⟩)
  exact ⟨hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2.1, fun e he => (mem_sdiff.1 (hc'.2.2.2.2 e he)).1⟩

/-- **A boundaryless chain that is not a `Z` stabilizer contains a simple closed walk that is not
a `Z` stabilizer.** -/
theorem exists_nontrivial_cycle (hL : 2 ≤ L) {z : Edge L → F2} (hz : boundary z = 0)
    (hnt : z ∉ (toricCode L hL).C_Z) :
    ∃ x c, IsCycleIn (F2.support z) x c ∧ vec (edges x c) ∉ (toricCode L hL).C_Z := by
  by_contra hno
  push Not at hno
  apply hnt
  rw [← F2.indicator_support z] at hz ⊢
  exact indicator_mem_of_cycles hL _ _ rfl hz hno

end Toric
