/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Simple cycles in lattice-like graphs

A *step graph* has vertices `V`, edges `E` and `k` directions: from every vertex `v` the step `d`
leads along the edge `edgeOf v d` to `nb v d`, and the opposite step `opp d` leads back along the
same edge. Every edge is a step, distinct steps from a vertex use distinct edges, and no edge is a
loop. The toric lattice and its spacetime version with periodic time are step graphs.

The vertex boundary is `bd z v = ∑ d, z (edgeOf v d)`. A boundaryless edge set contains a closed
walk visiting no vertex twice, and is the sum of such walks. So if it lies outside a subspace `K`,
one of the walks does (`StepGraph.exists_nontrivial_cycle`).
-/

open Finset

/-- A graph in which every edge is a step in one of `k` directions from each of its two ends. -/
structure StepGraph (V E : Type*) (k : ℕ) where
  /-- The neighbour in direction `d`. -/
  nb : V → Fin k → V
  /-- The edge in direction `d`. -/
  edgeOf : V → Fin k → E
  /-- The opposite direction. -/
  opp : Fin k → Fin k
  nb_opp : ∀ v d, nb (nb v d) (opp d) = v
  edgeOf_opp : ∀ v d, edgeOf (nb v d) (opp d) = edgeOf v d
  ends : ∀ {v v' : V} {d d' : Fin k}, edgeOf v d = edgeOf v' d' → v' = v ∨ v' = nb v d
  inj : ∀ v, Function.Injective (edgeOf v)
  nb_ne : ∀ v d, nb v d ≠ v
  surj : ∀ e, ∃ v d, edgeOf v d = e

namespace StepGraph

variable {V E : Type*} {k : ℕ} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : StepGraph V E k}

variable (G) in
/-- The vertex boundary. -/
def bd : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun z v := ∑ d, z (G.edgeOf v d)
  map_add' z z' := by funext v; simp [sum_add_distrib]
  map_smul' c z := by funext v; simp [mul_sum]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem bd_apply (z : E → ZMod 2) (v : V) : bd G z v = ∑ d, z (G.edgeOf v d) := rfl

omit [Fintype V] [Fintype E] in
theorem bd_single (u : V) (d : Fin k) :
    bd G (Pi.single (G.edgeOf u d) 1) = Pi.single u 1 + Pi.single (G.nb u d) 1 := by
  funext v
  rw [bd_apply, Pi.add_apply]
  have hne := G.nb_ne u d
  by_cases hvu : v = u
  · subst hvu
    rw [sum_eq_single d (fun d' _ hd' => by
      exact Pi.single_eq_of_ne (fun h => hd' (G.inj v h)) _) (by simp)]
    simp [Ne.symm hne]
  · by_cases hvn : v = G.nb u d
    · subst hvn
      rw [sum_eq_single (G.opp d) (fun d' _ hd' => by
        exact Pi.single_eq_of_ne (fun h => hd' (G.inj _ (h.trans (G.edgeOf_opp u d).symm))) _)
        (by simp)]
      simp [G.edgeOf_opp, hvu]
    · rw [sum_eq_zero fun d' _ => by
        exact Pi.single_eq_of_ne (fun h => by
          rcases G.ends h.symm with h1 | h1
          · exact hvu h1
          · exact hvn h1) _]
      simp [hvu, hvn]

variable (G) in
/-- The last vertex of the walk. -/
def endpt (u : V) : List (Fin k) → V
  | [] => u
  | d :: w => endpt (G.nb u d) w

variable (G) in
/-- The edges of the walk. -/
def edges (u : V) : List (Fin k) → List (E)
  | [] => []
  | d :: w => G.edgeOf u d :: edges (G.nb u d) w

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
@[simp] theorem endpt_nil (u : V) : G.endpt u [] = u := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
@[simp] theorem endpt_cons (u : V) (d : Fin k) (w : List (Fin k)) :
    G.endpt u (d :: w) = G.endpt (G.nb u d) w := rfl
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
@[simp] theorem edges_nil (u : V) : G.edges u [] = [] := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
@[simp] theorem edges_cons (u : V) (d : Fin k) (w : List (Fin k)) :
    G.edges u (d :: w) = G.edgeOf u d :: G.edges (G.nb u d) w := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem endpt_append (u : V) (a b : List (Fin k)) :
    G.endpt u (a ++ b) = G.endpt (G.endpt u a) b := by
  induction a generalizing u with
  | nil => rfl
  | cons d a ih => exact ih _

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem edges_append (u : V) (a b : List (Fin k)) :
    G.edges u (a ++ b) = G.edges u a ++ G.edges (G.endpt u a) b := by
  induction a generalizing u with
  | nil => rfl
  | cons d a ih => simp [ih]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem length_edges (u : V) (w : List (Fin k)) : (G.edges u w).length = w.length := by
  induction w generalizing u with
  | nil => rfl
  | cons d w ih => simp [ih]

variable (G) in
/-- The walk visits no vertex twice. -/
def SimpleP (u : V) (w : List (Fin k)) : Prop :=
  ∀ a b c, w = a ++ b ++ c → b ≠ [] → G.endpt u (a ++ b) ≠ G.endpt u a

variable (G) in
/-- The closed walk visits no vertex twice, except that it ends where it starts. -/
def SimpleC (u : V) (w : List (Fin k)) : Prop :=
  ∀ a b c, w = a ++ b ++ c → b ≠ [] → (a ≠ [] ∨ c ≠ []) → G.endpt u (a ++ b) ≠ G.endpt u a

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem mem_edges_iff {u : V} {w : List (Fin k)} {e : E} :
    e ∈ G.edges u w ↔ ∃ a d c, w = a ++ d :: c ∧ e = G.edgeOf (G.endpt u a) d := by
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

variable (G) in
/-- The vertices visited by the walk. -/
def visited (u : V) (w : List (Fin k)) : Finset (V) := (w.inits.map (G.endpt u)).toFinset

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem mem_visited {u x : V} {w : List (Fin k)} :
    x ∈ G.visited u w ↔ ∃ a, a <+: w ∧ G.endpt u a = x := by
  simp [visited, List.mem_inits]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem visited_append_single (u : V) (w : List (Fin k)) (d : Fin k) :
    G.visited u (w ++ [d]) = insert (G.endpt u (w ++ [d])) (G.visited u w) := by
  ext x
  simp only [mem_visited, mem_insert, List.prefix_concat_iff]
  constructor
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl (by rw [ha])
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem SimpleP.tail {u : V} {d : Fin k} {w : List (Fin k)} (h : G.SimpleP u (d :: w)) :
    G.SimpleP (G.nb u d) w := fun a b c hw hb => h (d :: a) b c (by simp [hw]) hb

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem SimpleP.prefix {u : V} {w w' : List (Fin k)} (h : G.SimpleP u w) (hw : w' <+: w) :
    G.SimpleP u w' := by
  obtain ⟨t, rfl⟩ := hw
  exact fun a b c hw hb => h a b (c ++ t) (by simp [hw]) hb

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem SimpleP.nodup {u : V} {w : List (Fin k)} (h : G.SimpleP u w) :
    (G.edges u w).Nodup := by
  induction w generalizing u with
  | nil => simp
  | cons d w ih =>
    rw [edges_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h.tail⟩
    obtain ⟨a, d', c, rfl, he⟩ := mem_edges_iff.1 hmem
    rcases G.ends he with h1 | h1
    · -- the walk returns to `u`
      exact h [] (d :: a) (d' :: c) (by simp) (by simp) (by simpa using h1)
    · rcases a with _ | ⟨x, a⟩
      · -- two steps back along the same edge
        simp only [endpt_nil] at h1 he
        rcases G.ends he.symm with h2 | h2
        · exact G.nb_ne u d h2.symm
        · exact h [] [d, d'] c (by simp) (by simp) (by simpa [h1] using h2.symm)
      · exact h [d] (x :: a) (d' :: c) (by simp) (by simp) (by simpa using h1)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem SimpleP.snoc {u : V} {w : List (Fin k)} {d : Fin k} (h : G.SimpleP u w)
    (hx : G.endpt u (w ++ [d]) ∉ G.visited u w) : G.SimpleP u (w ++ [d]) := by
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

/-- In `𝔽₂`, a vanishing sum of terms, one of them `1`, has another term `1`. -/
theorem exists_other_of_sum (f : Fin k → ZMod 2) (hs : ∑ d, f d = 0) {d₀ : Fin k} (h0 : f d₀ = 1) :
    ∃ d ≠ d₀, f d = 1 := by
  by_contra hno
  push Not at hno
  have : ∑ d, f d = f d₀ := by
    refine sum_eq_single d₀ (fun d _ hd => ?_) (by simp)
    have key : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    exact key _ (hno d hd)
  rw [this, h0] at hs
  exact one_ne_zero hs

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The closed walk obtained when the walk `(u, a ++ b)` steps from its end back to
`G.endpt u a`. -/
theorem simpleC_of_close {u : V} {a b : List (Fin k)} {d : Fin k}
    (hS : G.SimpleP u (a ++ b)) (hx : G.nb (G.endpt u (a ++ b)) d = G.endpt u a) :
    G.SimpleC (G.endpt u a) (b ++ [d]) := by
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

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The new edge closing the cycle is not an edge of the closed part. -/
theorem not_mem_edges_of_close {u : V} {a b : List (Fin k)} {d dl : Fin k}
    {w' : List (Fin k)} (hS : G.SimpleP u (a ++ b)) (hab : a ++ b = w' ++ [dl])
    (hx : G.nb (G.endpt u (a ++ b)) d = G.endpt u a) (hd : d ≠ G.opp dl) :
    G.edgeOf (G.endpt u (a ++ b)) d ∉ G.edges (G.endpt u a) b := by
  set v := G.endpt u (a ++ b) with hv_def
  intro hmem
  obtain ⟨a2, d', c2, rfl, he⟩ := mem_edges_iff.1 hmem
  rw [← endpt_append] at he
  rcases G.ends he with h1 | h1
  · exact hS (a ++ a2) (d' :: c2) [] (by simp) (by simp) (by rw [h1, hv_def]; simp)
  · rcases a2 with _ | ⟨y, a2⟩
    · simp only [List.append_nil] at he h1
      rcases G.ends he.symm with h2 | h2
      · exact hS a (d' :: c2) [] (by simp) (by simp) (by rw [← h2, hv_def]; simp)
      · rcases List.eq_nil_or_concat c2 with rfl | ⟨c2', e2, rfl⟩
        · have hw : a ++ [d'] = w' ++ [dl] := by simpa using hab
          obtain ⟨-, hd'⟩ := List.append_inj' hw rfl
          simp only [List.cons.injEq, and_true] at hd'
          subst hd'
          have : G.edgeOf v d = G.edgeOf v (G.opp d') := by
            rw [he, h2, G.edgeOf_opp]
          exact hd (G.inj v this)
        · refine hS (a ++ [d']) (c2' ++ [e2]) [] (by simp) (by simp) ?_
          have h3 : G.endpt u (a ++ [d']) = v := by rw [h2, endpt_append]; rfl
          rw [h3, hv_def]
          simp [List.concat_eq_append]
    · exact hS a (y :: a2) (d' :: c2) (by simp) (by simp) (by rw [h1, hx])

omit [Fintype E] in
/-- **A boundaryless edge set contains a simple closed walk.** Walk along G.edges of `R` without
repeating a vertex; the vertex bd G of `R` vanishes, so at the end of the walk another edge of
`R` leaves. Either it reaches a new vertex, and the walk goes on, or it closes a cycle. -/
theorem find_cycle {R : Finset (E)}
    (hR : ∀ v, ∑ d, (if G.edgeOf v d ∈ R then (1 : ZMod 2) else 0) = 0) (n : ℕ) :
    ∀ (u : V) (w : List (Fin k)), Fintype.card (V) - #(G.visited u w) = n → w ≠ [] →
      G.SimpleP u w → (∀ e ∈ G.edges u w, e ∈ R) →
      ∃ x c, c ≠ [] ∧ G.endpt x c = x ∧ G.SimpleC x c ∧ (G.edges x c).Nodup ∧
        ∀ e ∈ G.edges x c, e ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u w hn hw hS hE
  obtain ⟨w', dl, hw'⟩ := List.eq_nil_or_concat w |>.resolve_left hw
  rw [List.concat_eq_append] at hw'
  set v := G.endpt u w with hv_def
  have hv : v = G.nb (G.endpt u w') dl := by simp [hv_def, hw', endpt_append]
  have hg : G.edgeOf v (G.opp dl) ∈ R := by
    rw [hv, G.edgeOf_opp]
    exact hE _ (by rw [hw', edges_append]; simp)
  obtain ⟨d, hd, hdR⟩ := exists_other_of_sum
    (fun d => if G.edgeOf v d ∈ R then (1 : ZMod 2) else 0)
    (hR v) (d₀ := G.opp dl) (by simp [hg])
  have hdR' : G.edgeOf v d ∈ R := by
    by_contra h
    simp [h] at hdR
  by_cases hx : G.nb v d ∈ G.visited u w
  · obtain ⟨a, ⟨b, hab⟩, hxa⟩ := mem_visited.1 hx
    subst hab
    refine ⟨G.endpt u a, b ++ [d], by simp, ?_, simpleC_of_close hS hxa.symm, ?_, ?_⟩
    · rw [← endpt_append, ← List.append_assoc, endpt_append, ← hv_def]
      simpa using hxa.symm
    · rw [edges_append, ← endpt_append, ← hv_def]
      simp only [edges_cons, edges_nil, List.nodup_append, List.nodup_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self, true_and, List.mem_singleton]
      refine ⟨?_, ?_⟩
      · have := hS.nodup
        rw [edges_append] at this
        exact this.of_append_right
      · intro e hmem e' he' hee
        subst he' hee
        exact not_mem_edges_of_close hS hw' hxa.symm hd hmem
    · intro e he
      rw [edges_append, List.mem_append] at he
      rcases he with he | he
      · exact hE e (by rw [edges_append]; exact List.mem_append_right _ he)
      · rw [← endpt_append, ← hv_def] at he
        simp only [edges_cons, edges_nil, List.mem_singleton] at he
        rw [he]; exact hdR'
  · have hlt : #(G.visited u w) < Fintype.card (V) := card_lt_univ_of_notMem hx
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

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem simpleP_single (v : V) (d : Fin k) : G.SimpleP v [d] := by
  intro a b c h hb
  rcases a with _ | ⟨x, a⟩
  · rcases b with _ | ⟨y, b⟩
    · exact absurd rfl hb
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have hb' : b = [] := (List.append_eq_nil_iff.1 h.symm).1
      subst hb'
      exact G.nb_ne v _
  · simp only [List.cons_append, List.cons.injEq] at h
    have := List.append_eq_nil_iff.1 h.2.symm
    exact absurd (List.append_eq_nil_iff.1 this.1).2 hb

/-- The indicator vector in `E → ZMod 2` of a list of edges (with multiplicity mod 2). -/
abbrev walkVec (l : List E) : E → ZMod 2 := (l.map fun e => Pi.single e 1).sum

/-- The indicator vector in `E → ZMod 2` of a finite set of edges. -/
abbrev indicator (S : Finset E) : E → ZMod 2 := fun i => if i ∈ S then 1 else 0

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem vec_eq_indicator {l : List (E)} (hl : l.Nodup) :
    walkVec l = indicator l.toFinset := by
  induction l with
  | nil => funext i; simp [walkVec, indicator]
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    have hcons : walkVec (e :: l) = Pi.single e 1 + walkVec l := rfl
    rw [hcons, ih hl.2]
    funext i
    simp only [Pi.add_apply, indicator, List.toFinset_cons, mem_insert,
      List.mem_toFinset, Pi.single_apply]
    by_cases h1 : i = e
    · subst h1; simp [hl.1]
    · simp [h1]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem bd_vec_edges {x : V} {c : List (Fin k)} (hc : G.endpt x c = x) :
    bd G (walkVec (G.edges x c)) = 0 := by
  classical
  have key : ∀ (u : V) (w : List (Fin k)), bd G (walkVec (G.edges u w)) =
      Pi.single u 1 + Pi.single (G.endpt u w) 1 := by
    intro u w
    induction w generalizing u with
    | nil =>
      simp only [edges_nil, walkVec, List.map_nil, List.sum_nil, map_zero, endpt_nil]
      funext v
      exact (CharTwo.add_self_eq_zero _).symm
    | cons d w ih =>
      have hcons : walkVec (G.edges u (d :: w)) =
          Pi.single (G.edgeOf u d) 1 + walkVec (G.edges (G.nb u d) w) := rfl
      rw [hcons, map_add, ih, bd_single, endpt_cons]
      funext v
      simp only [Pi.add_apply]
      have h := CharTwo.add_self_eq_zero ((Pi.single (G.nb u d) 1 : V → ZMod 2) v)
      linear_combination h
  rw [key, hc]
  funext v
  exact CharTwo.add_self_eq_zero _

variable (G) in
/-- A simple closed walk inside `R`. -/
def IsCycleIn (R : Finset (E)) (x : V) (c : List (Fin k)) : Prop :=
  c ≠ [] ∧ G.endpt x c = x ∧ G.SimpleC x c ∧ (G.edges x c).Nodup ∧ ∀ e ∈ G.edges x c, e ∈ R

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem exists_cycle [Finite V] {R : Finset (E)} (hne : R.Nonempty)
    (hR : bd G (indicator R) = 0) : ∃ x c, G.IsCycleIn R x c := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨e, he⟩ := hne
  obtain ⟨v, d, rfl⟩ := G.surj e
  have hR' : ∀ v, ∑ d, (if G.edgeOf v d ∈ R then (1 : ZMod 2) else 0) = 0 := fun v => by
    have := congrFun hR v
    rw [bd_apply] at this
    simpa [indicator] using this
  exact find_cycle hR' _ v [d] rfl (by simp) (simpleP_single v d) (by simp [he])

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- **Decomposition into simple cycles.** If every simple closed walk inside a boundaryless edge
set `R` lies in a subspace `K`, so does `R`. -/
theorem indicator_mem_of_cycles [Finite V] (K : Submodule (ZMod 2) (E → ZMod 2)) (n : ℕ) :
    ∀ R : Finset (E), #R = n → bd G (indicator R) = 0 →
      (∀ x c, G.IsCycleIn R x c → walkVec (G.edges x c) ∈ K) →
      indicator R ∈ K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hn hR hcyc
  classical
  have := Fintype.ofFinite V
  rcases R.eq_empty_or_nonempty with rfl | hne
  · have : indicator (∅ : Finset (E)) = 0 := by funext i; simp [indicator]
    rw [this]; exact Submodule.zero_mem _
  obtain ⟨x, c, hC⟩ := exists_cycle hne hR
  obtain ⟨hc0, hcl, hsc, hnd, hsub⟩ := hC
  set R' := R \ (G.edges x c).toFinset
  have hsplit : indicator R = indicator R' + walkVec (G.edges x c) := by
    rw [vec_eq_indicator hnd]
    funext i
    simp only [Pi.add_apply, indicator, R', mem_sdiff, List.mem_toFinset]
    by_cases h1 : i ∈ G.edges x c
    · simp [h1, hsub i h1]
    · simp [h1]
  have hR'b : bd G (indicator R') = 0 := by
    have := congrArg (bd G) hsplit
    rw [map_add, bd_vec_edges hcl, add_zero, hR] at this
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

omit [Fintype V] [DecidableEq V] in
/-- **A boundaryless chain outside a subspace `K` contains a simple closed walk outside `K`.** -/
theorem exists_nontrivial_cycle [Finite V] {K : Submodule (ZMod 2) (E → ZMod 2)} {z : E → ZMod 2}
    (hz : bd G z = 0)
    (hnt : z ∉ K) :
    ∃ x c, G.IsCycleIn (univ.filter fun i => z i ≠ 0) x c ∧ walkVec (G.edges x c) ∉ K := by
  by_contra hno
  push Not at hno
  apply hnt
  have hz_ind : indicator (univ.filter fun i => z i ≠ 0) = z := by
    funext i
    simp only [indicator, mem_filter, mem_univ, true_and]
    by_cases hi : z i = 0
    · simp [hi]
    · have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      simp [key _ hi]
  rw [← hz_ind] at hz ⊢
  exact indicator_mem_of_cycles _ _ _ rfl hz hno

end StepGraph
