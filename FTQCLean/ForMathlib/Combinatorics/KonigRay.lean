/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Kőnig's lemma for graphs: geodesic rays

This states Kőnig's infinity lemma for graphs, the TODO in `Mathlib.Order.KonigLemma`. In fact
it proves the stronger *geodesic* form: every vertex of an infinite, connected, locally finite
graph starts a ray `f` with `dist v (f n) = n` for all `n`.

* `GeodesicRay.Good v u` : `u` lies on a geodesic from `v` to infinitely many vertices.
* `GeodesicRay.exists_good_succ` : a good vertex has a good neighbour one step further from `v`.
  Every geodesic from `v` through `u` continues through one of the finitely many neighbours of
  `u`, so by pigeonhole one of them carries infinitely many.
* `GeodesicRay.exists_geodesic_ray`, `GeodesicRay.exists_ray` : **Kőnig's lemma**.
-/

namespace GeodesicRay

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- `u` lies on geodesics from `v` to infinitely many vertices. -/
def Good (G : SimpleGraph V) (v u : V) : Prop :=
  {w | G.dist v w = G.dist v u + G.dist u w}.Infinite

lemma good_self [Infinite V] (v : V) : Good G v v := by
  simp only [Good, dist_self, zero_add]
  exact Set.infinite_univ

/-- One step of a geodesic from `v` through `u` to `w ≠ u`. -/
lemma exists_step (hconn : G.Connected) {v u w : V} (hw : G.dist v w = G.dist v u + G.dist u w)
    (hwu : w ≠ u) :
    ∃ x, G.Adj u x ∧ G.dist v x = G.dist v u + 1 ∧ G.dist v w = G.dist v x + G.dist x w := by
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u w
  cases q with
  | nil => exact absurd rfl hwu
  | @cons _ x _ h q' =>
    rw [Walk.length_cons] at hq
    have h1 : G.dist x w ≤ q'.length := dist_le q'
    have h2 : G.dist u w ≤ G.dist u x + G.dist x w := hconn.dist_triangle
    have h3 : G.dist u x = 1 := dist_eq_one_iff_adj.2 h
    have h4 : G.dist v x ≤ G.dist v u + G.dist u x := hconn.dist_triangle
    have h5 : G.dist v w ≤ G.dist v x + G.dist x w := hconn.dist_triangle
    refine ⟨x, h, ?_, ?_⟩ <;> omega

lemma exists_good_succ [G.LocallyFinite] (hconn : G.Connected) {v u : V} (hu : Good G v u) :
    ∃ x, G.Adj u x ∧ G.dist v x = G.dist v u + 1 ∧ Good G v x := by
  classical
  set T : Set V := {x | G.Adj u x ∧ G.dist v x = G.dist v u + 1}
  have hT : T.Finite := (G.neighborSet u).toFinite.subset fun x hx => hx.1
  by_contra hcon
  push Not at hcon
  have hfin : (⋃ x ∈ T, {w | G.dist v w = G.dist v x + G.dist x w}).Finite :=
    hT.biUnion fun x hx => by
      have := hcon x hx.1 hx.2
      simpa [Good] using this
  apply hu
  refine (hfin.union (Set.finite_singleton u)).subset fun w hw => ?_
  by_cases hwu : w = u
  · exact Or.inr hwu
  · left
    obtain ⟨x, hx1, hx2, hx3⟩ := exists_step hconn hw hwu
    exact Set.mem_biUnion (x := x) ⟨hx1, hx2⟩ hx3

/-- **Kőnig's lemma** (geodesic form): an infinite, connected, locally finite graph has a
geodesic ray from every vertex. -/
theorem exists_geodesic_ray [G.LocallyFinite] [Infinite V] (hconn : G.Connected) (v : V) :
    ∃ f : ℕ → V, f 0 = v ∧ (∀ n, G.Adj (f n) (f (n + 1))) ∧ ∀ n, G.dist v (f n) = n := by
  have step : ∀ u : {u // Good G v u}, ∃ x : {x // Good G v x},
      G.Adj u.val x.val ∧ G.dist v x.val = G.dist v u.val + 1 := fun u => by
    obtain ⟨x, h1, h2, h3⟩ := exists_good_succ hconn u.property
    exact ⟨⟨x, h3⟩, h1, h2⟩
  choose g hg using step
  let s : ℕ → {u // Good G v u} := fun n => Nat.rec ⟨v, good_self v⟩ (fun _ u => g u) n
  refine ⟨fun n => (s n).val, rfl, fun n => (hg (s n)).1, fun n => ?_⟩
  induction n with
  | zero => exact dist_self
  | succ n ih =>
    change G.dist v (g (s n)).val = n + 1
    rw [(hg (s n)).2, ih]

/-- **Kőnig's infinity lemma**: an infinite, connected, locally finite graph contains an
infinite simple path (a ray) from every vertex. -/
theorem exists_ray [G.LocallyFinite] [Infinite V] (hconn : G.Connected) (v : V) :
    ∃ f : ℕ → V, f 0 = v ∧ Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)) := by
  obtain ⟨f, h0, hadj, hd⟩ := exists_geodesic_ray hconn v
  refine ⟨f, h0, fun m n h => ?_, hadj⟩
  have := congrArg (G.dist v) h
  rwa [hd, hd] at this

end GeodesicRay
