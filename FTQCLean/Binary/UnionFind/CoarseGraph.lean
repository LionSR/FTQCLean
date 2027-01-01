/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Decoder

/-!
# Coarse graining of a detector graph

`Coarsening ends ends'` maps the vertices of a graph to those of a coarser graph; an edge is either
inside a block or lies over an edge of the coarse graph. Every vertex is joined to the centre of its
block by a path inside the block.

* `push`: the coarse chain of a chain, that is the parity of the edges over every coarse edge.
* `bd_push`: its boundary at a block is the parity of the boundary in the block.
* `total`: a residual error `w` and a correction `c` of its coarse chain, on the coarse graph, give
  a correction of `w`: move the syndrome inside every block to the centre, then use paths between
  centres for the edges of `c`.
* `bd_total`, `push_total`: if `push w + c` is a cycle, so is `total w c`, and the coarse chain of
  `total w c` is `push w + c`.
-/

open Finset Peeling

namespace UnionFind

variable {V E V' E' : Type*}

private theorem mark_ite [DecidableEq V] (a b v : V) : EndpointPairing.mark a b v =
    (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  simp [EndpointPairing.mark, Pi.single_apply]

/-- A map to a coarser graph. -/
structure Coarsening [Fintype E] [DecidableEq V] (ends : E → V × V) (ends' : E' → V' × V') where
  /-- the block of a vertex -/
  vert : V → V'
  /-- the coarse edge below an edge, if it joins two blocks -/
  edge : E → Option E'
  inside : ∀ e, edge e = none → vert (ends e).1 = vert (ends e).2
  over : ∀ e e', edge e = some e' → ends' e' = (vert (ends e).1, vert (ends e).2)
  /-- the centre of a block -/
  center : V' → V
  vert_center : ∀ v', vert (center v') = v'
  /-- a path to the centre inside the block -/
  path : V → E → F2
  bd_path : ∀ v, bd ends (path v) = EndpointPairing.mark v (center (vert v))
  path_inside : ∀ v e, path v e ≠ 0 → edge e = none ∧ vert (ends e).1 = vert v
  /-- an edge over a coarse edge -/
  cross : E' → E
  edge_cross : ∀ e', edge (cross e') = some e'

namespace Coarsening

variable [DecidableEq V] [Fintype E] [DecidableEq E']
variable {ends : E → V × V} {ends' : E' → V' × V'} (Q : Coarsening ends ends')

/-- **The coarse chain**: the parity of the edges over every coarse edge. -/
def push : (E → F2) →ₗ[F2] (E' → F2) where
  toFun w e' := ∑ e with Q.edge e = some e', w e
  map_add' a b := by funext e'; simp [sum_add_distrib]
  map_smul' a b := by funext e'; simp [mul_sum]

theorem push_apply (w : E → F2) (e' : E') :
    Q.push w e' = ∑ e with Q.edge e = some e', w e := rfl

/-- A coarse edge in the coarse chain lies below an edge of the chain. -/
theorem exists_of_push_ne {w : E → F2} {e' : E'} (h : Q.push w e' ≠ 0) :
    ∃ e, w e ≠ 0 ∧ Q.edge e = some e' := by
  obtain ⟨e, he, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨e, hne, (mem_filter.1 he).2⟩

theorem push_eq_zero {w : E → F2} (h : ∀ e, w e ≠ 0 → Q.edge e = none) : Q.push w = 0 := by
  funext e'
  by_contra hne
  obtain ⟨e, h1, h2⟩ := Q.exists_of_push_ne hne
  rw [h e h1] at h2
  cases h2

variable [DecidableEq E]

theorem push_single (e : E) (e' : E') (h : Q.edge e = some e') :
    Q.push (Pi.single e 1) = Pi.single e' 1 := by
  funext f
  rw [push_apply]
  by_cases hf : f = e'
  · subst hf
    rw [sum_eq_single_of_mem e (mem_filter.2 ⟨mem_univ _, h⟩) fun g _ hg => by simp [hg]]
    simp
  · rw [Pi.single_eq_of_ne hf]
    refine sum_eq_zero fun g hg => Pi.single_eq_of_ne (fun hge => hf ?_) 1
    have h1 := (mem_filter.1 hg).2
    rw [hge, h] at h1
    exact (Option.some_injective _ h1).symm

section PushV

variable [Fintype V] [DecidableEq V']

/-- The parity of a set of vertices in every block. -/
def pushV : (V → F2) →ₗ[F2] (V' → F2) where
  toFun σ v' := ∑ v with Q.vert v = v', σ v
  map_add' a b := by funext e'; simp [sum_add_distrib]
  map_smul' a b := by funext e'; simp [mul_sum]

omit [DecidableEq E'] [DecidableEq E] in
theorem pushV_apply (σ : V → F2) (v' : V') : Q.pushV σ v' = ∑ v with Q.vert v = v', σ v := rfl

omit [DecidableEq E'] [DecidableEq E] in
theorem pushV_mark (a b : V) :
    Q.pushV (EndpointPairing.mark a b) = EndpointPairing.mark (Q.vert a) (Q.vert b) := by
  funext v'
  rw [pushV_apply]
  simp only [mark_ite, sum_add_distrib]
  congr 1 <;> rw [sum_ite_eq'] <;> simp [eq_comm]

variable [Fintype E']

omit [DecidableEq E] in
/-- **The boundary of the coarse chain** at a block is the parity of the boundary in the block. -/
theorem bd_push (w : E → F2) : bd ends' (Q.push w) = Q.pushV (bd ends w) := by
  classical
  have h : (bd ends').comp Q.push = Q.pushV.comp (bd ends) := by
    refine LinearMap.pi_ext' fun e => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    rw [bd_single, pushV_mark]
    cases he : Q.edge e with
    | none =>
      rw [Q.push_eq_zero (w := Pi.single e 1) fun f hf => ?_, map_zero, Q.inside e he]
      · funext v; simp [EndpointPairing.mark, F2.add_self]
      · have : f = e := by by_contra h; exact hf (Pi.single_eq_of_ne h 1)
        rw [this, he]
    | some e' => rw [Q.push_single e e' he, bd_single, Q.over e e' he]
  exact LinearMap.congr_fun h w

end PushV

/-! ### Corrections -/

section Correction

variable [Fintype V]

/-- Paths from the vertices of a set to the centres of their blocks. -/
def clean (σ : V → F2) : E → F2 := ∑ v, σ v • Q.path v

variable [Fintype E']

/-- The path between two centres over a coarse edge. -/
def lift (c : E' → F2) : E → F2 :=
  ∑ e', c e' • (Pi.single (Q.cross e') 1 + Q.path (ends (Q.cross e')).1 +
    Q.path (ends (Q.cross e')).2)

/-- The error `w` after the correction by means of the coarse correction `c`. -/
def total (w : E → F2) (c : E' → F2) : E → F2 := w + (Q.clean (bd ends w) + Q.lift c)

omit [Fintype V] [DecidableEq E] [Fintype E'] in
theorem push_path (v : V) : Q.push (Q.path v) = 0 :=
  Q.push_eq_zero fun e he => (Q.path_inside v e he).1

omit [DecidableEq E] [Fintype E'] in
theorem push_clean (σ : V → F2) : Q.push (Q.clean σ) = 0 := by
  unfold clean
  rw [map_sum]
  exact sum_eq_zero fun v _ => by rw [map_smul, push_path, smul_zero]

omit [Fintype V] in
theorem push_lift (c : E' → F2) : Q.push (Q.lift c) = c := by
  unfold lift
  rw [map_sum]
  funext e'
  rw [Finset.sum_apply, sum_eq_single_of_mem e' (mem_univ _) fun f _ hf => ?_]
  · rw [map_smul, map_add, map_add, push_path, push_path, add_zero, add_zero,
      Q.push_single _ _ (Q.edge_cross e')]
    simp
  · rw [map_smul, map_add, map_add, push_path, push_path, add_zero, add_zero,
      Q.push_single _ _ (Q.edge_cross f)]
    simp [Ne.symm hf]

/-- **The coarse chain of the corrected error.** -/
theorem push_total (w : E → F2) (c : E' → F2) : Q.push (Q.total w c) = Q.push w + c := by
  unfold total
  rw [map_add, map_add, push_clean, push_lift, zero_add]

variable [DecidableEq V']

/-- The set with the vertex `center v'` for every `v'` in a set. -/
def atCenter (τ : V' → F2) (v : V) : F2 := if Q.center (Q.vert v) = v then τ (Q.vert v) else 0

omit [DecidableEq E] [DecidableEq E'] [Fintype E'] in
theorem bd_clean (σ : V → F2) : bd ends (Q.clean σ) = σ + Q.atCenter (Q.pushV σ) := by
  unfold clean
  rw [map_sum]
  funext v
  rw [Finset.sum_apply]
  simp only [map_smul, Q.bd_path, Pi.smul_apply, smul_eq_mul, mark_ite, mul_add,
    sum_add_distrib, Pi.add_apply]
  congr 1
  · simp
  · unfold atCenter
    split_ifs with h
    · rw [pushV_apply, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : Q.vert u = Q.vert v
      · simp [hu, h]
      · have h1 : v ≠ Q.center (Q.vert u) := fun h' => hu (by rw [h', Q.vert_center])
        simp [hu, h1]
    · refine sum_eq_zero fun u _ => ?_
      have h1 : v ≠ Q.center (Q.vert u) := fun h' => h (by rw [h', Q.vert_center])
      simp [h1]

omit [Fintype V] [DecidableEq E'] in
theorem bd_lift (c : E' → F2) : bd ends (Q.lift c) = Q.atCenter (bd ends' c) := by
  have h1 : ∀ a : V', ∀ v, (if v = Q.center a then (1 : F2) else 0) =
      if Q.center (Q.vert v) = v then (if Q.vert v = a then 1 else 0) else 0 := by
    intro a v
    by_cases h : v = Q.center a
    · subst h; simp [Q.vert_center]
    · rw [ite_eq_right h]
      split_ifs with h2 h3
      · exact absurd (by rw [← h3, h2]) h
      · rfl
      · rfl
  unfold lift
  rw [map_sum]
  funext v
  rw [Finset.sum_apply]
  have h2 : ∀ e', bd ends (c e' • (Pi.single (Q.cross e') 1 + Q.path (ends (Q.cross e')).1 +
      Q.path (ends (Q.cross e')).2)) v = if Q.center (Q.vert v) = v then
        c e' * EndpointPairing.mark (ends' e').1 (ends' e').2 (Q.vert v) else 0 := by
    intro e'
    rw [map_smul, map_add, map_add, bd_single, Q.bd_path, Q.bd_path,
      Q.over _ _ (Q.edge_cross e')]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mark_ite]
    rw [h1 (Q.vert (ends (Q.cross e')).1) v, h1 (Q.vert (ends (Q.cross e')).2) v]
    split_ifs <;> grind [F2.add_self]
  rw [sum_congr rfl fun e' _ => h2 e']
  unfold atCenter
  split_ifs with h
  · rw [bd_apply]
  · exact sum_const_zero

/-- **The corrected error has no boundary** if the coarse correction is right. -/
theorem bd_total {w : E → F2} {c : E' → F2} (h : bd ends' (Q.push w + c) = 0) :
    bd ends (Q.total w c) = 0 := by
  have h1 : bd ends' c = Q.pushV (bd ends w) := by
    rw [map_add, bd_push] at h
    have := congrArg (Q.pushV (bd ends w) + ·) h
    simpa [← add_assoc, F2.vec_add_self] using this
  unfold total
  rw [map_add, map_add, bd_clean, bd_lift, h1, add_assoc, F2.vec_add_self, add_zero,
    F2.vec_add_self]

end Correction

end Coarsening

end UnionFind
