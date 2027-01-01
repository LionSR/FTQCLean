/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Equivariant
import FTQCLean.FT.LocalDecoder.Latency.LocalMemory

/-!
# The invariant decoder on a periodic space-time

The space-time is the group `(ℤ/L)^D × ℤ/P`, with periodic time. The decoder `eqCorr` of
`Binary/UnionFind/Equivariant.lean` commutes with its translations. This file describes what it does
if there is no *dense witness*, a connected set of more than `R` edges at least one tenth of which
are faults. Let `3R < L` and `3R < P`. After `3R` rounds of growth

* the correction has the syndrome of the error (`relBd_eqCorr_of_sparse`);
* error and correction together do not wind around the space (`timeSum_mem_of_sparse`);
* the correction at an edge depends only on the syndrome within distance `6R`
  (`eqCorr_congr_of_sparse`).

A small cluster is not fixed by a translation `g ≠ 0`, because it would contain the points `v + k g`
for all `k`, and one of them is far from `v` (`eq_zero_of_multiples`).
-/

open Finset Peeling UnionFind UnionFind.Cayley

namespace LocalDecoder.Memory.Invariant

open Torus ClusterAutomaton

/-- If all multiples of `a` in `ℤ/m` are within distance `R < m / 3` of `0`, then `a = 0`. -/
theorem eq_zero_of_multiples {m R : ℕ} (h : 3 * R < m) (a : ZMod m)
    (ha : ∀ k : ℕ, ∃ i : ℤ, |i| ≤ R ∧ (k : ZMod m) * a = i) : a = 0 := by
  obtain ⟨i, hi, h1⟩ := ha 1
  rw [Nat.cast_one, one_mul] at h1
  by_cases h0 : i = 0
  · rw [h1, h0, Int.cast_zero]
  exfalso
  have hn : 0 < i.natAbs := Int.natAbs_pos.2 h0
  obtain ⟨i', hi', h2⟩ := ha (R / i.natAbs + 1)
  set k := R / i.natAbs + 1 with hk
  have h3 : R < k * i.natAbs := by
    rw [hk, mul_comm]; exact Nat.lt_mul_div_succ R hn
  have h4 : k * i.natAbs ≤ R + i.natAbs := by
    rw [hk, add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h5 : i.natAbs ≤ R := by rw [abs_le] at hi; omega
  have h6 : ((k * i - i' : ℤ) : ZMod m) = 0 := by
    push_cast
    rw [← h2, h1, sub_self]
  have h7 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h6
  have h8 : ((k : ℤ) * i).natAbs = k * i.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [abs_le] at hi'
  have h9 : (k * i - i' : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd h7 (by rw [abs_lt]; omega)
  omega

variable {D L P : ℕ}

/-- The periodic space-time. -/
abbrev Cyl (D L P : ℕ) : Type := Site D L × ZMod P

/-- The steps along the edges: `none` is the time. -/
def dir (D L P : ℕ) : Option (Fin D) → Cyl D L P
  | none => (0, 1)
  | some i => (Pi.single i 1, 0)

/-- The points `u` and `v` are within distance `ρ` in every coordinate. -/
def CylNear (ρ : ℕ) (u v : Cyl D L P) : Prop :=
  Near ρ u.1 v.1 ∧ ∃ k : ℤ, |k| ≤ ρ ∧ v.2 = u.2 + k

theorem CylNear.trans {ρ ρ' : ℕ} {u v w : Cyl D L P} (h : CylNear ρ u v) (h' : CylNear ρ' v w) :
    CylNear (ρ + ρ') u w := by
  obtain ⟨h1, k, hk, h2⟩ := h
  obtain ⟨h1', k', hk', h2'⟩ := h'
  exact ⟨h1.trans h1', k + k', (abs_add_le k k').trans (by push_cast; omega),
    by rw [h2', h2]; push_cast; ring⟩

theorem CylNear.mono {ρ ρ' : ℕ} (hρ : ρ ≤ ρ') {u v : Cyl D L P} (h : CylNear ρ u v) :
    CylNear ρ' u v := by
  obtain ⟨h1, k, hk, h2⟩ := h
  exact ⟨h1.mono hρ, k, hk.trans (by exact_mod_cast hρ), h2⟩

theorem cylNear_refl (ρ : ℕ) (u : Cyl D L P) : CylNear ρ u u :=
  ⟨fun _ => ⟨0, by simp, by simp⟩, 0, by simp, by simp⟩

theorem cylNear_mirror (g : (Cyl D L P × Option (Fin D)) × Bool) :
    CylNear 1 (endOf (cayEnds (dir D L P)) (mirror g)) (endOf (cayEnds (dir D L P)) g) := by
  obtain ⟨⟨⟨x, s⟩, _ | i⟩, b⟩ := g <;> cases b
  · exact ⟨fun j => ⟨0, by simp, by simp [endOf, mirror, cayEnds, dir]⟩, -1, by simp,
      by simp [endOf, mirror, cayEnds, dir]⟩
  · exact ⟨fun j => ⟨0, by simp, by simp [endOf, mirror, cayEnds, dir]⟩, 1, by simp,
      by simp [endOf, mirror, cayEnds, dir]⟩
  · refine ⟨?_, 0, by simp, by simp [endOf, mirror, cayEnds, dir]⟩
    have := (near_ends (x, i)).symm
    simpa [endOf, mirror, cayEnds, dir, ends] using this
  · refine ⟨?_, 0, by simp, by simp [endOf, mirror, cayEnds, dir]⟩
    have := near_ends (x, i)
    simpa [endOf, mirror, cayEnds, dir, ends] using this

theorem cylNear_of_walk {x y : Cyl D L P} {X : Finset (Cyl D L P × Option (Fin D))}
    (w : (LabelledCycles.graph (cayEnds (dir D L P)) X).Walk x y) : CylNear w.length x y := by
  induction w with
  | nil => exact cylNear_refl _ _
  | cons hadj w ih =>
    obtain ⟨g, -, h1, h2⟩ := exists_half_of_adj hadj
    subst h1 h2
    rw [SimpleGraph.Walk.length_cons, add_comm]
    exact (cylNear_mirror g).trans ih

theorem cylNear_of_dist {x y : Cyl D L P} {X : Finset (Cyl D L P × Option (Fin D))}
    [Fintype (Cyl D L P × Option (Fin D))]
    (h : (LabelledCycles.graph (cayEnds (dir D L P)) X).Reachable x y) {ρ : ℕ}
    (hd : (LabelledCycles.graph (cayEnds (dir D L P)) univ).dist x y ≤ ρ) : CylNear ρ x y := by
  obtain ⟨w, hw⟩ := (h.mono (graph_mono (subset_univ X))).exists_walk_length_eq_dist
  exact (cylNear_of_walk w).mono (hw ▸ hd)

variable [NeZero L] [NeZero P]

omit [NeZero L] [NeZero P] in
/-- **Small clusters are not fixed by a translation.** -/
theorem free_of_near {R : ℕ} (hL : 3 * R < L) (hP : 3 * R < P)
    {X : Finset (Cyl D L P × Option (Fin D))} {σ : Cyl D L P → F2}
    {e : Cyl D L P × Option (Fin D)} (he : e ∈ X)
    (h : ∀ u, (LabelledCycles.graph (cayEnds (dir D L P)) X).Reachable e.1 u → CylNear R e.1 u) :
    Free (config (dir D L P) X σ e.1) := by
  obtain ⟨v, j⟩ := e
  intro g hg
  have h1 : ∀ k : ℕ, (config (dir D L P) X σ v).1 (v + k • g, j) := by
    intro k
    induction k with
    | zero => rw [zero_smul, add_zero]; exact ⟨he, .refl _⟩
    | succ k ih =>
      rw [← hg] at ih
      change (config (dir D L P) X σ v).1 (v + k • g + g, j) at ih
      rwa [succ_nsmul, ← add_assoc]
  have h2 : ∀ k : ℕ, CylNear R v (v + k • g) := fun k => h _ (h1 k).2
  refine Prod.ext (funext fun i => ?_) ?_
  · refine eq_zero_of_multiples hL _ fun k => ?_
    obtain ⟨n, hn, h3⟩ := (h2 k).1 i
    refine ⟨n, hn, ?_⟩
    have h4 : v.1 i + k • g.1 i = v.1 i + n := h3
    rwa [add_right_inj, nsmul_eq_mul] at h4
  · refine eq_zero_of_multiples hP _ fun k => ?_
    obtain ⟨n, hn, h3⟩ := (h2 k).2
    refine ⟨n, hn, ?_⟩
    have h4 : v.2 + k • g.2 = v.2 + n := h3
    rwa [add_right_inj, nsmul_eq_mul] at h4

/-- There is no dense witness: no connected set of more than `R` edges with one tenth faults. -/
def Sparse (R : ℕ) (z : Cyl D L P × Option (Fin D) → F2) : Prop :=
  ¬ ∃ A : Finset (Cyl D L P × Option (Fin D)), R + 1 ≤ #A ∧
    (edgeGraph (cayEnds (dir D L P)) closed).IsConnectedFinset A ∧ #A ≤ 10 * #(A ∩ faults z ∅)

section Bounds

variable {R : ℕ} {z : Cyl D L P × Option (Fin D) → F2}

theorem Sparse.rounds_le (h : Sparse R z) :
    rounds (cayEnds (dir D L P)) closed z ∅ ≤ 3 * R := by
  by_contra hr
  obtain ⟨A, h1, h2, h3⟩ := exists_witness_of_lt_rounds (not_le.1 hr)
  exact h ⟨A, by omega, h2, by omega⟩

/-- The edges of the final erasure and of the error form small clusters. -/
theorem Sparse.near (h : Sparse R z) {X : Finset (Cyl D L P × Option (Fin D))}
    (hX : ∀ e ∈ X, e ∈ ufErasure (cayEnds (dir D L P)) closed
      (relBd (cayEnds (dir D L P)) closed z) ∅ ∨ z e ≠ 0) {x y : Cyl D L P}
    (hr : (LabelledCycles.graph (cayEnds (dir D L P)) X).Reachable x y) : CylNear R x y := by
  refine cylNear_of_dist hr ?_
  by_contra hd
  obtain ⟨A, h1, h2, h3⟩ := exists_witness_of_residual (fun _ => not_false) hX hr (by omega)
  exact h ⟨A, by omega, h2, by omega⟩

theorem Sparse.grownAt_eq (h : Sparse R z) :
    grownAt (cayEnds (dir D L P)) closed (relBd (cayEnds (dir D L P)) closed z) ∅ (3 * R) =
      ufErasure (cayEnds (dir D L P)) closed (relBd (cayEnds (dir D L P)) closed z) ∅ :=
  Automaton.grownAt_eq_of_rounds_le h.rounds_le

/-- **The correction has the syndrome of the error.** -/
theorem relBd_eqCorr_of_sparse (hL : 3 * R < L) (hP : 3 * R < P) (h : Sparse R z) :
    relBd (cayEnds (dir D L P)) closed
        (eqCorr (dir D L P) (relBd (cayEnds (dir D L P)) closed z) (3 * R)) =
      relBd (cayEnds (dir D L P)) closed z := by
  refine relBd_eqCorr _ h.grownAt_eq fun e he => free_of_near hL hP he fun u hu => ?_
  exact h.near (fun f hf => Or.inl (h.grownAt_eq ▸ hf)) hu

/-- **Locality.** -/
theorem eqCorr_congr_of_sparse (hR : 1 ≤ R) (h : Sparse R z) {σ' : Cyl D L P → F2}
    {e : Cyl D L P × Option (Fin D)}
    (hσ : ∀ u, CylNear (6 * R) e.1 u → relBd (cayEnds (dir D L P)) closed z u = σ' u) :
    eqCorr (dir D L P) (relBd (cayEnds (dir D L P)) closed z) (3 * R) e =
      eqCorr (dir D L P) σ' (3 * R) e := by
  refine eqCorr_congr _ fun y hy => hσ y ?_
  have hreach : (LabelledCycles.graph (cayEnds (dir D L P)) univ).Reachable e.1 y := by
    generalize 3 * R = n at hy
    generalize e.1 = x at hy
    induction hy with
    | base h => exact h.mono (graph_mono (subset_univ _))
    | step _ h _ ih =>
      exact ((h.mono (graph_mono (subset_univ _))).trans (endOf_reachable (mem_univ _))).trans ih
  refine cylNear_of_dist hreach ?_
  by_contra hd
  obtain ⟨A, h1, h2, h3⟩ := exists_witness_of_hop (fun _ => not_false) hy (by omega) (by omega)
  exact h ⟨A, by omega, h2, h3⟩

end Bounds

/-! ### No winding -/

/-- The sum over the time. -/
def timeSum (x : Cyl D L P × Option (Fin D) → F2) (e : Site D L × Fin D) : F2 :=
  ∑ s : ZMod P, x ((e.1, s), some e.2)

theorem relBd_timeSum (x : Cyl D L P × Option (Fin D) → F2) (y : Site D L) :
    relBd ends noOpen (timeSum x) y =
      ∑ s : ZMod P, relBd (cayEnds (dir D L P)) closed x (y, s) := by
  rw [relBd_torus]
  simp only [relBd_cay, Fintype.sum_option, sum_add_distrib]
  have h1 : ∑ s : ZMod P, x ((y, s) - dir D L P none, none) = ∑ s : ZMod P, x ((y, s), none) := by
    refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun s => ?_
    simp [dir]
  rw [h1, add_add_add_comm, F2.add_self, zero_add]
  unfold timeSum
  rw [sum_comm]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  simp [dir]

theorem flux_const {w : Site D L × Fin D → F2} (hw : relBd ends noOpen w = 0) (i : Fin D)
    (c : ZMod L) : flux i c w = flux i 0 w := by
  have h : ∀ n : ℕ, flux i (n : ZMod L) w = flux i 0 w := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      rw [← ih, ← flux_eq hw i ((n + 1 : ℕ) : ZMod L)]
      push_cast
      rw [add_sub_cancel_right]
  rw [← ZMod.natCast_zmod_val c]
  exact h _

/-- **A cycle with small clusters does not wind around the space.** -/
theorem timeSum_mem_noWinding {R : ℕ} (hR : 1 ≤ R) (hL : 3 * R < L)
    {r : Cyl D L P × Option (Fin D) → F2} (hr : relBd (cayEnds (dir D L P)) closed r = 0)
    {X : Finset (Cyl D L P × Option (Fin D))} (hX : ∀ e, r e ≠ 0 → e ∈ X)
    (hnear : ∀ x y, (LabelledCycles.graph (cayEnds (dir D L P)) X).Reachable x y →
      CylNear R x y) : timeSum r ∈ noWinding D L := by
  classical
  set cl := cluster (cayEnds (dir D L P)) X with hcl
  -- the part in one cluster
  let part : Finset (Cyl D L P) → Cyl D L P × Option (Fin D) → F2 := fun C e =>
    if cl e.1 = C then r e else 0
  have hsum : timeSum r = ∑ C, timeSum (part C) := by
    funext e
    rw [Finset.sum_apply]
    unfold timeSum
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [part]
    rw [sum_ite_eq]
    exact (ite_eq_left (mem_univ _)).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun C _ => ?_
  have hpart : relBd (cayEnds (dir D L P)) closed (part C) = 0 := by
    funext v
    rw [relBd_cay]
    have h1 : ∀ j, part C (v - dir D L P j, j) =
        if cl v = C then r (v - dir D L P j, j) else 0 := by
      intro j
      by_cases h : r (v - dir D L P j, j) = 0
      · simp only [part, h, ite_self]
      · have h2 := endOf_reachable (ends := cayEnds (dir D L P))
          (h := ((v - dir D L P j, j), false)) (hX _ h)
        simp only [endOf, cayEnds, mirror, Bool.not_false, Bool.false_eq_true, ite_false,
          ite_true, sub_add_cancel] at h2
        have h3 : cl (v - dir D L P j) = cl v := (cluster_eq_of_mem (mem_cluster.2 h2)).symm
        simp only [part, h3]
    simp only [h1]
    have h4 := congrFun hr v
    rw [relBd_cay] at h4
    by_cases hv : cl v = C
    · simpa only [part, hv, ite_true] using h4
    · simp [part, hv]
  have hcyc : relBd ends noOpen (timeSum (part C)) = 0 := by
    funext y
    rw [relBd_timeSum, hpart]
    simp
  intro i
  by_cases hC : ∃ v, cl v = C
  · obtain ⟨v, hv⟩ := hC
    -- a plane without edges of the cluster
    rw [← flux_const hcyc i (v.1 i + ((R + 1 : ℕ) : ZMod L))]
    unfold flux
    refine sum_eq_zero fun x hx => sum_eq_zero fun s _ => ite_eq_right fun h => ?_
    have h1 : (x, s) ∈ cl v := by rw [hv, ← h]; exact self_mem_cluster _ _
    obtain ⟨k, hk, h2⟩ := (hnear _ _ (mem_cluster.1 h1)).1 i
    have h3 : v.1 i + ((R + 1 : ℕ) : ZMod L) = v.1 i + (k : ZMod L) :=
      (mem_filter.1 hx).2.symm.trans h2
    rw [add_right_inj] at h3
    have h4 : (((R + 1 : ℕ) - k : ℤ) : ZMod L) = 0 := by
      push_cast at h3 ⊢
      rw [h3, sub_self]
    have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
    rw [abs_le] at hk
    have h6 := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; push_cast; omega)
    push_cast at h6
    omega
  · push Not at hC
    unfold flux
    exact sum_eq_zero fun x _ => sum_eq_zero fun s _ => ite_eq_right (hC _)

/-- **Error and correction do not wind around the space.** -/
theorem timeSum_mem_of_sparse {R : ℕ} (hR : 1 ≤ R) (hL : 3 * R < L) (hP : 3 * R < P)
    {z : Cyl D L P × Option (Fin D) → F2} (h : Sparse R z) :
    timeSum (z + eqCorr (dir D L P) (relBd (cayEnds (dir D L P)) closed z) (3 * R)) ∈
      noWinding D L := by
  classical
  refine timeSum_mem_noWinding hR hL (X := univ.filter fun e => e ∈ ufErasure
    (cayEnds (dir D L P)) closed (relBd (cayEnds (dir D L P)) closed z) ∅ ∨ z e ≠ 0) ?_
    (fun e he => ?_) fun x y hxy => h.near (fun e he => (mem_filter.1 he).2) hxy
  · rw [map_add, relBd_eqCorr_of_sparse hL hP h, F2.vec_add_self]
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra hno
    push Not at hno
    refine he ?_
    rw [Pi.add_apply, hno.2, zero_add]
    by_contra hne
    exact hno.1 (h.grownAt_eq ▸ eqCorr_ne_zero _ hne)

end LocalDecoder.Memory.Invariant
