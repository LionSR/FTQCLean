/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Open paths in a percolated multigraph of bounded degree

This file proves the percolation half of the entanglement-breaking percolation bound on fault
tolerance (`docs/new-results/percolation-upper-bounds.tex`, Theorem 3.3 and Lemma 3.4).

The **gate graph** of a circuit with a fixed schedule is a finite multigraph: its vertices are
the gates (and the preparations, measurements and inputs), its edges are the wire segments
between consecutive locations on the same qubit. Two qubits passing from one gate to the next
give two parallel edges, so the graph is a `MultiGraph`, given by the two ends of every edge.
A gate on `k` qubits has degree `2 k`. Every wire segment carries the noise of one time step;
when that noise acts as an entanglement-breaking channel (probability `r`), the segment is
*closed*, otherwise it is *open*. The open segments form a random set `Φ` of edges whose law `w`
is local stochastic with rate `a = 1 - r` on every edge (`IsLocalStochastic w (fun _ => a)`); for
independent coins this holds with equality (`isLocalStochastic_faultWeight`).

A *time* function `τ` with `|τ (src e) - τ (dst e)| ≤ 1` on every edge (the time step of a gate)
bounds how far in time an open walk of length `ℓ` can go. The main statement is
`prob_reach_le`: **the probability that the open cluster of a vertex `u` contains a vertex at
time `τ u + t` is at most `D (D - 1) ^ (t - 1) a ^ t`** in a multigraph of maximum degree `D`.
For `D = 2 k` this is the non-backtracking count `(2 k - 1) a < 1` of the note: the cluster of
an input qubit dies out at an exponential rate in time, whatever the geometry of the schedule.

The proof: an open walk from `u` to a late vertex can be shortened to one without repeated
vertices (`exists_verts_nodup`, loop erasure), whose edges are then distinct (`nodup_of_verts`);
its first `t` edges form a non-backtracking walk of `t` distinct edges, of which there are at
most `D (D - 1) ^ (t - 1)` (`card_nbWalks_none_le`), each open with probability at most `a ^ t`
(the union bound `IsLocalStochastic.sum_le_sum_of_exists_subset`).

## Main definitions

* `PercolationUpperBound.MultiGraph`: a finite multigraph, by the ends of its edges.
* `MultiGraph.Valid`, `MultiGraph.endpoint`, `MultiGraph.verts`: walks as lists of edges.
* `MultiGraph.incSet`: the edges at a vertex.
* `MultiGraph.nbWalks`: the non-backtracking walks of a given length.

## Main statements

* `MultiGraph.card_nbWalks_none_le`: at most `D (D - 1) ^ n` non-backtracking walks of length
  `n + 1` from a vertex.
* `MultiGraph.exists_verts_nodup`: loop erasure.
* `MultiGraph.prob_reach_le`, `MultiGraph.prob_reach_le_pow`: the percolation bound.
* `MultiGraph.prob_reach_set_le`: the same bound summed over a set of starting vertices.
-/

open Finset

namespace PercolationUpperBound

/-- A finite multigraph on the vertices `V` with edges `Loc`: every edge has two ends, `src`
and `dst` (equal for a loop). Parallel edges are allowed. -/
structure MultiGraph (V Loc : Type*) where
  /-- The first end of an edge (for a wire segment, the earlier location). -/
  src : Loc → V
  /-- The second end of an edge (for a wire segment, the later location). -/
  dst : Loc → V

namespace MultiGraph

variable {V Loc : Type*} [DecidableEq V] (G : MultiGraph V Loc)

/-- The edge `e` has `u` as an end. -/
def Inc (e : Loc) (u : V) : Prop := G.src e = u ∨ G.dst e = u

/-- The end of `e` other than `u` (the second end if `u` is the first one). -/
def other (u : V) (e : Loc) : V := if G.src e = u then G.dst e else G.src e

/-- The vertex reached from `u` along the edges of `l`. -/
def endpoint (u : V) (l : List Loc) : V := l.foldl G.other u

/-- The list of edges `l` is a walk starting at `u`: every edge has the current vertex as an
end. -/
def Valid : V → List Loc → Prop
  | _, [] => True
  | u, e :: l => G.Inc e u ∧ Valid (G.other u e) l

/-- The vertices visited by the walk `l` from `u`, in order, `u` included. -/
def verts : V → List Loc → List V
  | u, [] => [u]
  | u, e :: l => u :: verts (G.other u e) l

@[simp] theorem endpoint_nil (u : V) : G.endpoint u [] = u := rfl

@[simp] theorem endpoint_cons (u : V) (e : Loc) (l : List Loc) :
    G.endpoint u (e :: l) = G.endpoint (G.other u e) l := rfl

theorem endpoint_append (u : V) (l₁ l₂ : List Loc) :
    G.endpoint u (l₁ ++ l₂) = G.endpoint (G.endpoint u l₁) l₂ := by
  simp [endpoint, List.foldl_append]

@[simp] theorem valid_nil (u : V) : G.Valid u [] := trivial

@[simp] theorem valid_cons (u : V) (e : Loc) (l : List Loc) :
    G.Valid u (e :: l) ↔ G.Inc e u ∧ G.Valid (G.other u e) l := Iff.rfl

theorem valid_append (u : V) (l₁ l₂ : List Loc) :
    G.Valid u (l₁ ++ l₂) ↔ G.Valid u l₁ ∧ G.Valid (G.endpoint u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons e l ih => simp [ih, and_assoc]

/-- The other end of an edge is an end of it. -/
theorem inc_other (u : V) (e : Loc) : G.Inc e (G.other u e) := by
  unfold other Inc
  split_ifs <;> simp

/-- If `u` and `u'` are the two (distinct) ends of `e`, the other end of `e` from `u'` is `u`. -/
theorem other_other {u : V} {e : Loc} (he : G.Inc e u) (hne : u ≠ G.other u e) :
    G.other (G.other u e) e = u := by
  unfold other at *
  by_cases h : G.src e = u
  · rw [ite_eq_left h] at hne ⊢
    rw [ite_eq_right (fun h' => hne (h.symm.trans h'))]
    exact h
  · rw [ite_eq_right h] at hne ⊢
    rw [ite_eq_left rfl]
    rcases he with he | he
    · exact absurd he h
    · exact he

/-! ### Vertices and edges of a walk -/

theorem verts_eq_map (u : V) (l : List Loc) :
    G.verts u l = (List.range (l.length + 1)).map fun i => G.endpoint u (l.take i) := by
  induction l generalizing u with
  | nil => simp [verts]
  | cons e l ih =>
    rw [verts, ih, List.length_cons]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.take_zero, endpoint_nil]
    congr 1

theorem mem_verts_self (u : V) (l : List Loc) : u ∈ G.verts u l := by
  cases l <;> simp [verts]

/-- Every edge of a walk joins two vertices visited by the walk. -/
theorem exists_of_mem {u : V} {l : List Loc} (hl : G.Valid u l) {e : Loc} (he : e ∈ l) :
    ∃ x ∈ G.verts u l, G.Inc e x ∧ G.other x e ∈ G.verts u l := by
  induction l generalizing u with
  | nil => simp at he
  | cons f l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨u, by simp [verts], hl.1, by simp [verts, mem_verts_self]⟩
    · obtain ⟨x, hx, hxe, hxo⟩ := ih hl.2 he
      exact ⟨x, by simp [verts, hx], hxe, by simp [verts, hxo]⟩

/-- **A walk that visits no vertex twice uses no edge twice.** -/
theorem nodup_of_verts {u : V} {l : List Loc} (hl : G.Valid u l) (hv : (G.verts u l).Nodup) :
    l.Nodup := by
  induction l generalizing u with
  | nil => simp
  | cons e l ih =>
    rw [verts, List.nodup_cons] at hv
    refine List.nodup_cons.mpr ⟨fun he => ?_, ih hl.2 hv.2⟩
    set u' := G.other u e
    have hne : u ≠ u' := fun h => hv.1 (h ▸ G.mem_verts_self u' l)
    obtain ⟨x, hx, hxe, hxo⟩ := G.exists_of_mem hl.2 he
    -- the ends of `e` are `u` and `u'`, and `u` is not visited after the first step
    have hends : ∀ y, G.Inc e y → y = u ∨ y = u' := by
      intro y hy
      have hu := hl.1
      unfold Inc at hy hu
      unfold u' other
      by_cases h : G.src e = u
      · rw [ite_eq_left h]; rcases hy with hy | hy
        · exact Or.inl (hy.symm.trans h)
        · exact Or.inr hy.symm
      · rw [ite_eq_right h]; rcases hy with hy | hy
        · exact Or.inr hy.symm
        · rcases hu with hu | hu
          · exact absurd hu h
          · exact Or.inl (hy.symm.trans hu)
    have hxu : x = u' := (hends x hxe).resolve_left fun h => hv.1 (h ▸ hx)
    have hox : G.other x e = u := by
      rw [hxu]; exact G.other_other hl.1 hne
    exact hv.1 (hox ▸ hxo)

/-- **Loop erasure.** Every walk can be shortened to a walk with the same ends, made of some of
its edges, that visits no vertex twice. -/
theorem exists_verts_nodup {u : V} {l : List Loc} (hl : G.Valid u l) :
    ∃ l', G.Valid u l' ∧ G.endpoint u l' = G.endpoint u l ∧ (∀ e ∈ l', e ∈ l) ∧
      (G.verts u l').Nodup := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hv : (G.verts u l).Nodup
    · exact ⟨l, hl, rfl, fun _ h => h, hv⟩
    rw [verts_eq_map, List.nodup_map_iff_inj_on List.nodup_range] at hv
    push Not at hv
    obtain ⟨i, hi, j, hj, hij, hne⟩ := hv
    rw [List.mem_range] at hi hj
    -- without loss of generality `i < j`
    obtain ⟨i, j, hlt, hj, heq⟩ : ∃ i j, i < j ∧ j ≤ l.length ∧
        G.endpoint u (l.take i) = G.endpoint u (l.take j) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, by omega, hij⟩
      · exact ⟨j, i, h, by omega, hij.symm⟩
    set l₁ := l.take i ++ l.drop j
    have hsplit_i := G.valid_append u (l.take i) (l.drop i)
    have hsplit_j := G.valid_append u (l.take j) (l.drop j)
    rw [List.take_append_drop] at hsplit_i hsplit_j
    have hl₁ : G.Valid u l₁ := by
      rw [G.valid_append, heq]
      exact ⟨(hsplit_i.mp hl).1, (hsplit_j.mp hl).2⟩
    have hend : G.endpoint u l₁ = G.endpoint u l := by
      rw [G.endpoint_append, heq, ← G.endpoint_append, List.take_append_drop]
    have hlen : l₁.length < n := by
      simp only [l₁, List.length_append, List.length_take, List.length_drop]
      omega
    obtain ⟨l', hl', hend', hsub, hnd⟩ := ih _ hlen hl₁ rfl
    refine ⟨l', hl', hend'.trans hend, fun e he => ?_, hnd⟩
    rcases List.mem_append.mp (hsub e he) with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h

/-! ### Time -/

/-- Along an edge the time changes by at most one. -/
def TimeLipschitz (τ : V → ℤ) : Prop :=
  ∀ e, τ (G.dst e) ≤ τ (G.src e) + 1 ∧ τ (G.src e) ≤ τ (G.dst e) + 1

theorem time_other_le {τ : V → ℤ} (hτ : G.TimeLipschitz τ) {u : V} {e : Loc} (he : G.Inc e u) :
    τ (G.other u e) ≤ τ u + 1 := by
  have h := hτ e
  unfold other
  rcases he with he | he
  · rw [ite_eq_left he, ← he]; exact h.1
  · by_cases h' : G.src e = u
    · rw [ite_eq_left h', ← h']; exact h.1
    · rw [ite_eq_right h', ← he]; exact h.2

/-- An open walk of length `ℓ` goes at most `ℓ` steps forward in time. -/
theorem time_endpoint_le {τ : V → ℤ} (hτ : G.TimeLipschitz τ) {u : V} {l : List Loc}
    (hl : G.Valid u l) : τ (G.endpoint u l) ≤ τ u + l.length := by
  induction l generalizing u with
  | nil => simp
  | cons e l ih =>
    have h1 := G.time_other_le hτ hl.1
    have h2 := ih hl.2
    simp only [endpoint_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at h2 ⊢
    linarith

/-! ### Counting non-backtracking walks -/

variable [Fintype Loc] [DecidableEq Loc]

/-- The edges having `u` as an end. -/
def incSet (u : V) : Finset Loc := univ.filter fun e => G.src e = u ∨ G.dst e = u

omit [DecidableEq Loc] in
theorem mem_incSet {u : V} {e : Loc} : e ∈ G.incSet u ↔ G.Inc e u := by
  simp [incSet, Inc]

/-- The non-backtracking walks of length `n` from `u` whose first edge is not `prev`: at every
step the walk leaves the current vertex by an edge other than the one it arrived by. -/
def nbWalks : V → Option Loc → ℕ → Finset (List Loc)
  | _, _, 0 => {[]}
  | u, prev, n + 1 => ((G.incSet u).filter fun e => some e ≠ prev).biUnion
      fun e => (nbWalks (G.other u e) (some e) n).image (e :: ·)

/-- Every walk without repeated edges, not starting with `e₀` when `prev = some e₀`, is
non-backtracking. -/
theorem mem_nbWalks {u : V} {l : List Loc} (hl : G.Valid u l) (hnd : l.Nodup) {prev : Option Loc}
    (hprev : ∀ e₀, prev = some e₀ → e₀ ∉ l) : l ∈ G.nbWalks u prev l.length := by
  induction l generalizing u prev with
  | nil => simp [nbWalks]
  | cons e l ih =>
    rw [List.length_cons, nbWalks, mem_biUnion]
    refine ⟨e, mem_filter.mpr ⟨G.mem_incSet.mpr hl.1, fun h => hprev e h.symm (by simp)⟩, ?_⟩
    refine mem_image.mpr ⟨l, ih hl.2 (List.nodup_cons.mp hnd).2 ?_, rfl⟩
    rintro e₀ ⟨⟩
    exact (List.nodup_cons.mp hnd).1

/-- At most `(D - 1) ^ n` non-backtracking walks of length `n` leave a vertex of degree at most
`D` without using the edge `e₀` by which they arrived. -/
theorem card_nbWalks_some_le {D : ℕ} (hdeg : ∀ u, (G.incSet u).card ≤ D) :
    ∀ (n : ℕ) (u : V) (e₀ : Loc), G.Inc e₀ u → (G.nbWalks u (some e₀) n).card ≤ (D - 1) ^ n := by
  intro n
  induction n with
  | zero => intro u e₀ _; simp [nbWalks]
  | succ n ih =>
    intro u e₀ he₀
    rw [nbWalks]
    calc (((G.incSet u).filter fun e => some e ≠ some e₀).biUnion
          fun e => (G.nbWalks (G.other u e) (some e) n).image (e :: ·)).card
        ≤ ∑ e ∈ (G.incSet u).filter (fun e => some e ≠ some e₀),
            ((G.nbWalks (G.other u e) (some e) n).image (e :: ·)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ (G.incSet u).filter (fun e => some e ≠ some e₀), (D - 1) ^ n :=
          sum_le_sum fun e _ => card_image_le.trans (ih _ e (G.inc_other u e))
      _ = ((G.incSet u).filter fun e => some e ≠ some e₀).card * (D - 1) ^ n := by
          rw [sum_const, smul_eq_mul]
      _ ≤ (D - 1) * (D - 1) ^ n := by
          refine Nat.mul_le_mul_right _ ?_
          have hfilt : (G.incSet u).filter (fun e => some e ≠ some e₀) = (G.incSet u).erase e₀ := by
            ext e; simp [and_comm]
          rw [hfilt, card_erase_of_mem (G.mem_incSet.mpr he₀)]
          exact Nat.sub_le_sub_right (hdeg u) 1
      _ = (D - 1) ^ (n + 1) := by ring

/-- **At most `D (D - 1) ^ n` non-backtracking walks of length `n + 1` start at a vertex** of a
multigraph of maximum degree `D`. -/
theorem card_nbWalks_none_le {D : ℕ} (hdeg : ∀ u, (G.incSet u).card ≤ D) (n : ℕ) (u : V) :
    (G.nbWalks u none (n + 1)).card ≤ D * (D - 1) ^ n := by
  rw [nbWalks]
  calc (((G.incSet u).filter fun e => some e ≠ none).biUnion
        fun e => (G.nbWalks (G.other u e) (some e) n).image (e :: ·)).card
      ≤ ∑ e ∈ (G.incSet u).filter (fun e => some e ≠ none),
          ((G.nbWalks (G.other u e) (some e) n).image (e :: ·)).card := card_biUnion_le
    _ ≤ ∑ _e ∈ (G.incSet u).filter (fun e => some e ≠ none), (D - 1) ^ n :=
        sum_le_sum fun e _ =>
          card_image_le.trans (G.card_nbWalks_some_le hdeg n _ e (G.inc_other u e))
    _ = ((G.incSet u).filter fun e => some e ≠ none).card * (D - 1) ^ n := by
        rw [sum_const, smul_eq_mul]
    _ ≤ D * (D - 1) ^ n := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (hdeg u))

/-! ### The percolation bound -/

/-- The open cluster of `u` *reaches time `T`* in the configuration `Φ` of open edges: some walk
from `u` along open edges ends at a vertex of time at least `T`. -/
def ReachesTime (τ : V → ℤ) (u : V) (T : ℤ) (Φ : Finset Loc) : Prop :=
  ∃ l, G.Valid u l ∧ (∀ e ∈ l, e ∈ Φ) ∧ T ≤ τ (G.endpoint u l)

/-- A cluster reaching time `τ u + t` contains a non-backtracking walk of `t` distinct open
edges from `u`. -/
theorem exists_nbWalk_of_reachesTime {τ : V → ℤ} (hτ : G.TimeLipschitz τ) {u : V} {t : ℕ}
    {Φ : Finset Loc} (h : G.ReachesTime τ u (τ u + t) Φ) :
    ∃ l ∈ (G.nbWalks u none t).filter List.Nodup, l.toFinset ⊆ Φ := by
  obtain ⟨l, hl, hlΦ, hT⟩ := h
  obtain ⟨l', hl', hend, hsub, hnd⟩ := G.exists_verts_nodup hl
  have hlen : t ≤ l'.length := by
    have := G.time_endpoint_le hτ hl'
    rw [hend] at this
    omega
  have hnd' : l'.Nodup := G.nodup_of_verts hl' hnd
  set l'' := l'.take t
  have hval : G.Valid u l'' := by
    have := G.valid_append u l'' (l'.drop t)
    rw [List.take_append_drop] at this
    exact (this.mp hl').1
  have hnd'' : l''.Nodup := hnd'.sublist (List.take_sublist _ _)
  have hlen'' : l''.length = t := by simp [l'', hlen]
  refine ⟨l'', mem_filter.mpr ⟨?_, hnd''⟩, fun e he => hlΦ e (hsub e ?_)⟩
  · have := G.mem_nbWalks hval hnd'' (prev := none) (fun _ h => by cases h)
    rwa [hlen''] at this
  · exact List.mem_of_mem_take (List.mem_toFinset.mp he)

theorem length_of_mem_nbWalks {u : V} {prev : Option Loc} {n : ℕ} {l : List Loc}
    (hl : l ∈ G.nbWalks u prev n) : l.length = n := by
  induction n generalizing u prev l with
  | zero => simp [nbWalks] at hl; simp [hl]
  | succ n ih =>
    rw [nbWalks, mem_biUnion] at hl
    obtain ⟨e, _, hl⟩ := hl
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    simp [ih hl']

open scoped Classical in
/-- **The percolation bound.** In a multigraph whose open edges have a local stochastic law with
rate `a`, the probability that the open cluster of `u` reaches `t` steps forward in time is at
most `a ^ t` times the number of non-backtracking walks of length `t` from `u`. -/
theorem prob_reach_le_card {w : Finset Loc → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : IsLocalStochastic w fun _ => a) {τ : V → ℤ} (hτ : G.TimeLipschitz τ) (u : V) (t : ℕ) :
    ∑ Φ with G.ReachesTime τ u (τ u + t) Φ, w Φ ≤ ((G.nbWalks u none t).card : ℝ) * a ^ t := by
  set W := (G.nbWalks u none t).filter List.Nodup
  calc ∑ Φ with G.ReachesTime τ u (τ u + t) Φ, w Φ
      ≤ ∑ S ∈ W.image List.toFinset, ∏ _e ∈ S, a := by
        refine hw.sum_le_sum_of_exists_subset _ _ fun Φ hΦ => ?_
        obtain ⟨l, hl, hlΦ⟩ := G.exists_nbWalk_of_reachesTime hτ hΦ
        exact ⟨l.toFinset, mem_image_of_mem _ hl, hlΦ⟩
    _ ≤ ∑ l ∈ W, ∏ _e ∈ l.toFinset, a :=
        sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => ha
    _ = ∑ _l ∈ W, a ^ t := by
        refine sum_congr rfl fun l hl => ?_
        rw [prod_const, List.toFinset_card_of_nodup (mem_filter.mp hl).2,
          G.length_of_mem_nbWalks (mem_filter.mp hl).1]
    _ = (W.card : ℝ) * a ^ t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((G.nbWalks u none t).card : ℝ) * a ^ t := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ha t)
        exact_mod_cast card_filter_le _ _

open scoped Classical in
/-- **The cluster of a vertex dies out in time** (the note, Theorem 3.3): in a multigraph of
maximum degree `D` whose open edges have a local stochastic law with rate `a`, the open cluster
of `u` reaches time `τ u + (n + 1)` with probability at most `D (D - 1) ^ n a ^ (n + 1)`. -/
theorem prob_reach_le {w : Finset Loc → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : IsLocalStochastic w fun _ => a) {D : ℕ} (hdeg : ∀ u, (G.incSet u).card ≤ D)
    {τ : V → ℤ} (hτ : G.TimeLipschitz τ) (u : V) (n : ℕ) :
    ∑ Φ with G.ReachesTime τ u (τ u + (n + 1 : ℕ)) Φ, w Φ ≤
      (D : ℝ) * ((D : ℝ) - 1) ^ n * a ^ (n + 1) := by
  refine (G.prob_reach_le_card ha hw hτ u (n + 1)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ha _)
  have h := G.card_nbWalks_none_le hdeg n u
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    have h0 : (G.nbWalks u none (n + 1)).card = 0 := by simpa using h
    simp [h0]
  · have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.cast_sub hD]; simp
    calc ((G.nbWalks u none (n + 1)).card : ℝ) ≤ ((D * (D - 1) ^ n : ℕ) : ℝ) := by
          exact_mod_cast h
      _ = (D : ℝ) * ((D : ℝ) - 1) ^ n := by push_cast [hcast]; ring

open scoped Classical in
/-- The bound of `prob_reach_le` in the form `(D / (D - 1)) ((D - 1) a) ^ (n + 1)`: when
`(D - 1) a < 1` the probability decays exponentially in time. -/
theorem prob_reach_le_pow {w : Finset Loc → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : IsLocalStochastic w fun _ => a) {D : ℕ} (hD : 2 ≤ D)
    (hdeg : ∀ u, (G.incSet u).card ≤ D) {τ : V → ℤ} (hτ : G.TimeLipschitz τ) (u : V) (n : ℕ) :
    ∑ Φ with G.ReachesTime τ u (τ u + (n + 1 : ℕ)) Φ, w Φ ≤
      (D : ℝ) / ((D : ℝ) - 1) * (((D : ℝ) - 1) * a) ^ (n + 1) := by
  refine (G.prob_reach_le ha hw hdeg hτ u n).trans (le_of_eq ?_)
  have hD1 : (D : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  rw [mul_pow, pow_succ ((D : ℝ) - 1)]
  field_simp

open scoped Classical in
/-- **Several inputs.** The probability that the open cluster of some vertex of `U` (all at the
same time `T₀`) reaches time `T₀ + n + 1` is at most `|U| D (D - 1) ^ n a ^ (n + 1)`: an input
encoded in `|U|` qubits survives only for a time logarithmic in `|U|`. -/
theorem prob_reach_set_le {w : Finset Loc → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : IsLocalStochastic w fun _ => a) {D : ℕ} (hdeg : ∀ u, (G.incSet u).card ≤ D)
    {τ : V → ℤ} (hτ : G.TimeLipschitz τ) (U : Finset V) {T₀ : ℤ} (hU : ∀ u ∈ U, τ u = T₀)
    (n : ℕ) :
    ∑ Φ with (∃ u ∈ U, G.ReachesTime τ u (T₀ + (n + 1 : ℕ)) Φ), w Φ ≤
      U.card * ((D : ℝ) * ((D : ℝ) - 1) ^ n * a ^ (n + 1)) := by
  calc ∑ Φ with (∃ u ∈ U, G.ReachesTime τ u (T₀ + (n + 1 : ℕ)) Φ), w Φ
      ≤ ∑ u ∈ U, ∑ Φ with G.ReachesTime τ u (τ u + (n + 1 : ℕ)) Φ, w Φ := by
        refine le_trans ?_ (sum_biUnion_le_sum_of_nonneg U
          (fun u => univ.filter fun Φ => G.ReachesTime τ u (τ u + (n + 1 : ℕ)) Φ) w hw.nonneg)
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ
        obtain ⟨u, hu, h⟩ := (mem_filter.mp hΦ).2
        exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, by rw [hU u hu]; exact h⟩⟩
    _ ≤ ∑ _u ∈ U, (D : ℝ) * ((D : ℝ) - 1) ^ n * a ^ (n + 1) :=
        sum_le_sum fun u _ => G.prob_reach_le ha hw hdeg hτ u n
    _ = U.card * ((D : ℝ) * ((D : ℝ) - 1) ^ n * a ^ (n + 1)) := by rw [sum_const, nsmul_eq_mul]

end MultiGraph

end PercolationUpperBound
