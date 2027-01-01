/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Growth
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# A cellular automaton that finds the parity of clusters

A finite graph with open vertices, a set `X` of its edges and a syndrome `σ`. One processor sits on
every vertex. Its state (`Cell`) is a label, a pointer to an incident edge and two bits. In one step
(`comm`) a processor reads the states at the other ends of its edges in `X`:

* `lab v` becomes the minimum of the identity number `base v` and of `lab u + 1` over the
  neighbours `u`; open vertices have label `0`;
* `par v` points to a neighbour whose label is smaller by one, if `lab v ≠ base v`;
* `par`-children send their bit `y`, and `y v` becomes `σ v` plus these bits;
* `act v` is copied from the neighbour that `par v` points to, and equals `y v` at a root.

Identity numbers are multiples of `|V| + 1`, so that the smallest label in a cluster belongs to one
vertex, its *root*, and the labels encode the distance to the root.

## Main results

The *depth* `dep v` is the distance from `v` to the root of its cluster, or to the nearest open
vertex of its cluster.

* `iterate_comm`: if all depths are at most `R`, then `3R + 4` steps lead from every sound state to
  one and the same state `fix`.
* `fix_act_iff`: in this state `act v = 1` if and only if the cluster of `v` is active, that is,
  contains no open vertex and an odd number of vertices of the syndrome.
* `isForest_tree`, `spans_tree`: the pointers form a relative forest which spans `X`.
* `relBd_treeCorr`: if no cluster is active, the edges `par v` with `y v = 1` form a correction
  of `σ`.
-/

open Finset Peeling

namespace ClusterAutomaton

open UnionFind

variable {V E : Type*}

/-- The states of all processors. -/
@[ext] structure Cell (V E : Type*) where
  /-- the label -/
  lab : V → ℕ
  /-- the pointer: a half-edge at the vertex -/
  par : V → Option (E × Bool)
  /-- the parity of the subtree -/
  y : V → F2
  /-- the parity of the cluster -/
  act : V → F2

/-- The other half of an edge. -/
def mirror (h : E × Bool) : E × Bool := (h.1, !h.2)

@[simp] theorem mirror_mirror (h : E × Bool) : mirror (mirror h) = h := by simp [mirror]

@[simp] theorem mirror_fst (h : E × Bool) : (mirror h).1 = h.1 := rfl

/-- A fixed rule to choose an element of a finite set. -/
noncomputable def pick {α : Type*} (S : Finset α) : Option α :=
  open Classical in if h : S.Nonempty then some h.choose else none

theorem pick_mem {α : Type*} {S : Finset α} {a : α} (h : pick S = some a) : a ∈ S := by
  unfold pick at h
  split_ifs at h with hS
  exact Option.some.inj h ▸ hS.choose_spec

theorem pick_eq_none {α : Type*} {S : Finset α} : pick S = none ↔ S = ∅ := by
  unfold pick
  split_ifs with hS
  · simp [hS.ne_empty]
  · simpa using hS

section Rule

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O] (num : V → ℕ)

/-- The identity number of a vertex; open vertices have number `0`. -/
def base (v : V) : ℕ := if O v then 0 else (num v + 1) * (Fintype.card V + 1)

/-- The half-edges at `v` of the edges in `X`. -/
def links (X : Finset E) (v : V) : Finset (E × Bool) :=
  univ.filter fun h => h.1 ∈ X ∧ endOf ends h = v

/-- The new label. -/
def newLab (X : Finset E) (lab : V → ℕ) (v : V) : ℕ :=
  (insert (base O num v) ((links ends X v).image fun h => lab (endOf ends (mirror h)) + 1)).min'
    (insert_nonempty _ _)

/-- The new pointer. -/
noncomputable def newPar (X : Finset E) (lab : V → ℕ) (v : V) : Option (E × Bool) :=
  if lab v = base O num v then none
  else pick ((links ends X v).filter fun h => lab (endOf ends (mirror h)) + 1 = lab v)

/-- The new subtree parity. -/
def newY (σ : V → F2) (par : V → Option (E × Bool)) (y : V → F2) (v : V) : F2 :=
  if O v then 0 else
    σ v + ∑ h with endOf ends h = v ∧ par (endOf ends (mirror h)) = some (mirror h),
      y (endOf ends (mirror h))

/-- The new cluster parity. -/
def newAct (par : V → Option (E × Bool)) (y act : V → F2) (v : V) : F2 :=
  if O v then 0 else
    match par v with
    | none => y v
    | some h => act (endOf ends (mirror h))

/-- **One step of the automaton** on the edges `X` with the syndrome `σ`. -/
noncomputable def comm (X : Finset E) (σ : V → F2) (s : Cell V E) : Cell V E where
  lab := newLab ends O num X s.lab
  par := newPar ends O num X s.lab
  y := newY ends O σ s.par s.y
  act := newAct ends O s.par s.y s.act

variable {ends O num}

omit [Fintype V] in
theorem mem_links {X : Finset E} {v : V} {h : E × Bool} :
    h ∈ links ends X v ↔ h.1 ∈ X ∧ endOf ends h = v := by simp [links]

theorem newLab_le_base (X : Finset E) (lab : V → ℕ) (v : V) :
    newLab ends O num X lab v ≤ base O num v := min'_le _ _ (mem_insert_self _ _)

theorem newLab_le {X : Finset E} (lab : V → ℕ) {h : E × Bool} (hh : h.1 ∈ X) :
    newLab ends O num X lab (endOf ends h) ≤ lab (endOf ends (mirror h)) + 1 :=
  min'_le _ _ (mem_insert_of_mem (mem_image.2 ⟨h, mem_links.2 ⟨hh, rfl⟩, rfl⟩))

theorem newLab_cases (X : Finset E) (lab : V → ℕ) (v : V) :
    newLab ends O num X lab v = base O num v ∨ ∃ h ∈ links ends X v,
      newLab ends O num X lab v = lab (endOf ends (mirror h)) + 1 := by
  have h := min'_mem (insert (base O num v)
    ((links ends X v).image fun h => lab (endOf ends (mirror h)) + 1)) (insert_nonempty _ _)
  rcases mem_insert.1 h with h | h
  · exact Or.inl h
  · obtain ⟨g, hg, h⟩ := mem_image.1 h
    exact Or.inr ⟨g, hg, h.symm⟩

end Rule

/-! ### The potential -/

section Potential

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O] (num : V → ℕ)

/-- The limit of the labels: the least `base u + dist u v` over the cluster of `v`. -/
noncomputable def pot (X : Finset E) (v : V) : ℕ :=
  (cluster ends X v).inf' ⟨v, self_mem_cluster X v⟩
    fun u => base O num u + (LabelledCycles.graph ends X).dist u v

/-- The **depth** of `v`: the distance to the root of its cluster or to the nearest open vertex. -/
noncomputable def dep (X : Finset E) (v : V) : ℕ := pot ends O num X v % (Fintype.card V + 1)

variable {ends O num} {X : Finset E}

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem dist_lt_card {u v : V} (h : (LabelledCycles.graph ends X).Reachable u v) :
    (LabelledCycles.graph ends X).dist u v < Fintype.card V := by
  classical
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  exact lt_of_le_of_lt (SimpleGraph.dist_le p.toPath.val) p.toPath.property.length_lt

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem pot_le {u v : V} (h : (LabelledCycles.graph ends X).Reachable u v) :
    pot ends O num X v ≤ base O num u + (LabelledCycles.graph ends X).dist u v :=
  inf'_le _ (mem_cluster.2 h.symm)

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem exists_pot_eq (v : V) : ∃ u, (LabelledCycles.graph ends X).Reachable u v ∧
    pot ends O num X v = base O num u + (LabelledCycles.graph ends X).dist u v := by
  obtain ⟨u, hu, h⟩ := exists_mem_eq_inf' ⟨v, self_mem_cluster X v⟩
    fun u => base O num u + (LabelledCycles.graph ends X).dist u v
  exact ⟨u, (mem_cluster.1 hu).symm, h⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem pot_le_base (v : V) : pot ends O num X v ≤ base O num v := by
  simpa using pot_le (O := O) (num := num) (X := X) (SimpleGraph.Reachable.refl (u := v))

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem dvd_base (v : V) : Fintype.card V + 1 ∣ base O num v := by
  unfold base; split_ifs
  · exact dvd_zero _
  · exact dvd_mul_left _ _

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- The depth is a distance to a vertex `u` which is open, or the only candidate if the cluster has
no open vertex. -/
theorem exists_dep_eq (v : V) : ∃ u, (LabelledCycles.graph ends X).Reachable u v ∧
    dep ends O num X v = (LabelledCycles.graph ends X).dist u v ∧
    pot ends O num X v = base O num u + (LabelledCycles.graph ends X).dist u v := by
  obtain ⟨u, hu, h⟩ := exists_pot_eq (O := O) (num := num) (X := X) v
  refine ⟨u, hu, ?_, h⟩
  obtain ⟨k, hk⟩ := dvd_base (O := O) (num := num) u
  rw [dep, h, hk, Nat.mul_add_mod, Nat.mod_eq_of_lt ((dist_lt_card hu).trans (Nat.lt_succ_self _))]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem dep_lt (v : V) : dep ends O num X v < Fintype.card V := by
  obtain ⟨u, hu, h, -⟩ := exists_dep_eq (O := O) (num := num) (X := X) v
  exact h ▸ dist_lt_card hu

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem endOf_reachable {h : E × Bool} (hh : h.1 ∈ X) :
    (LabelledCycles.graph ends X).Reachable (endOf ends h) (endOf ends (mirror h)) := by
  obtain ⟨e, b⟩ := h
  cases b
  · exact reachable_ends hh
  · exact (reachable_ends hh).symm

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem exists_half_of_adj {u v : V} (h : (LabelledCycles.graph ends X).Adj u v) :
    ∃ h : E × Bool, h.1 ∈ X ∧ endOf ends h = v ∧ endOf ends (mirror h) = u := by
  obtain ⟨-, e, he, h⟩ := h
  rcases Sym2.eq_iff.1 (h : s((ends e).1, (ends e).2) = s(u, v)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(e, true), he, by simpa [endOf] using h2, by simpa [endOf, mirror] using h1⟩
  · exact ⟨(e, false), he, by simpa [endOf] using h1, by simpa [endOf, mirror] using h2⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem pot_le_succ {h : E × Bool} (hh : h.1 ∈ X) :
    pot ends O num X (endOf ends h) ≤ pot ends O num X (endOf ends (mirror h)) + 1 := by
  obtain ⟨u, hu, hpot⟩ := exists_pot_eq (O := O) (num := num) (X := X) (endOf ends (mirror h))
  have hr := (endOf_reachable (ends := ends) hh).symm
  refine (pot_le (hu.trans hr)).trans ?_
  rw [hpot, add_assoc]
  refine Nat.add_le_add_left ?_ _
  by_cases heq : endOf ends (mirror h) = endOf ends h
  · rw [heq]; exact Nat.le_succ _
  · obtain ⟨p, hp⟩ := hu.exists_walk_length_eq_dist
    have hadj : (LabelledCycles.graph ends X).Adj (endOf ends (mirror h)) (endOf ends h) := by
      refine ⟨heq, h.1, hh, ?_⟩
      obtain ⟨e, b⟩ := h
      cases b
      · exact Sym2.eq_swap
      · rfl
    refine (SimpleGraph.dist_le (p.concat hadj)).trans ?_
    rw [SimpleGraph.Walk.length_concat, hp]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- A vertex that is not a root has a neighbour whose potential is smaller by one. -/
theorem exists_pred {v : V} (hv : pot ends O num X v ≠ base O num v) :
    ∃ h : E × Bool, h.1 ∈ X ∧ endOf ends h = v ∧
      pot ends O num X (endOf ends (mirror h)) + 1 = pot ends O num X v := by
  obtain ⟨u, hu, hpot⟩ := exists_pot_eq (ends := ends) (O := O) (num := num) (X := X) v
  obtain ⟨p, hp⟩ := hu.symm.exists_walk_length_eq_dist
  cases p with
  | nil => simp [hpot] at hv
  | @cons _ x _ hadj q =>
    obtain ⟨h, hX, h1, h2⟩ := exists_half_of_adj hadj.symm
    refine ⟨h, hX, h1, le_antisymm ?_ (h1 ▸ pot_le_succ hX)⟩
    have h3 := pot_le (O := O) (num := num) (X := X) q.reverse.reachable
    have h4 := SimpleGraph.dist_le q.reverse
    rw [SimpleGraph.Walk.length_reverse] at h4
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
    rw [h2, hpot]
    omega

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem dep_of_succ {u v : V} (h : pot ends O num X u + 1 = pot ends O num X v) :
    dep ends O num X u + 1 = dep ends O num X v := by
  have h1 := dep_lt (ends := ends) (O := O) (num := num) (X := X) u
  unfold dep at h1 ⊢
  rw [← h, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < Fintype.card V + 1 by omega),
    Nat.mod_eq_of_lt (show pot ends O num X u % (Fintype.card V + 1) + 1 < _ by omega)]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem pot_open {v : V} (hv : O v) : pot ends O num X v = 0 := by
  have := pot_le_base (ends := ends) (O := O) (num := num) (X := X) v
  simpa [base, hv] using this

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- Growing edges lower the potential. -/
theorem pot_anti {Y : Finset E} (h : X ⊆ Y) (v : V) :
    pot ends O num Y v ≤ pot ends O num X v := by
  obtain ⟨u, hu, hpot⟩ := exists_pot_eq (O := O) (num := num) (X := X) v
  obtain ⟨p, hp⟩ := hu.exists_walk_length_eq_dist
  rw [hpot]
  refine (pot_le (hu.mono (graph_mono h))).trans (Nat.add_le_add_left ?_ _)
  rw [← hp, ← SimpleGraph.Walk.length_map (SimpleGraph.Hom.ofLE (graph_mono h)) p]
  exact SimpleGraph.dist_le _

end Potential

/-! ### Convergence -/

section Convergence

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O] (num : V → ℕ)

/-- The state in which every processor knows only its identity number. -/
def start : Cell V E := ⟨base O num, fun _ => none, 0, 0⟩

/-- The labels are at least their limits. -/
def Sound (X : Finset E) (s : Cell V E) : Prop := ∀ v, pot ends O num X v ≤ s.lab v

variable {ends O num} {X : Finset E} {σ : V → F2}

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem sound_start : Sound ends O num X (start O num) := pot_le_base

theorem Sound.comm {s : Cell V E} (hs : Sound ends O num X s) :
    Sound ends O num X (comm ends O num X σ s) := fun v => by
  change _ ≤ newLab ends O num X s.lab v
  rcases newLab_cases (O := O) (num := num) X s.lab v with h | ⟨h, hh, h'⟩
  · rw [h]; exact pot_le_base v
  · obtain ⟨hX, rfl⟩ := mem_links.1 hh
    rw [h']
    exact (pot_le_succ hX).trans (Nat.succ_le_succ (hs _))

theorem Sound.iterate {s : Cell V E} (hs : Sound ends O num X s) (k : ℕ) :
    Sound ends O num X ((ClusterAutomaton.comm ends O num X σ)^[k] s) := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.comm

theorem lab_iterate {s : Cell V E} (hs : Sound ends O num X s) (k : ℕ) :
    ∀ v, dep ends O num X v < k →
      ((comm ends O num X σ)^[k] s).lab v = pot ends O num X v := by
  induction k with
  | zero => intro v hv; omega
  | succ k ih =>
    intro v hv
    refine le_antisymm ?_ (hs.iterate _ _)
    rw [Function.iterate_succ_apply']
    change newLab ends O num X _ v ≤ _
    by_cases hb : pot ends O num X v = base O num v
    · rw [hb]; exact newLab_le_base _ _ _
    · obtain ⟨h, hX, rfl, hpot⟩ := exists_pred hb
      have h1 := dep_of_succ hpot
      refine (newLab_le _ hX).trans ?_
      rw [ih _ (by omega), hpot]

variable (ends O num X) in
/-- The limit of the pointers: a breadth-first tree in every cluster. -/
noncomputable def tpar : V → Option (E × Bool) := newPar ends O num X (pot ends O num X)

theorem tpar_some {v : V} {h : E × Bool} (hh : tpar ends O num X v = some h) :
    h.1 ∈ X ∧ endOf ends h = v ∧
      pot ends O num X (endOf ends (mirror h)) + 1 = pot ends O num X v := by
  unfold tpar newPar at hh
  split_ifs at hh with hb
  obtain ⟨h1, h2⟩ := mem_filter.1 (pick_mem hh)
  exact ⟨(mem_links.1 h1).1, (mem_links.1 h1).2, h2⟩

theorem tpar_eq_none {v : V} :
    tpar ends O num X v = none ↔ pot ends O num X v = base O num v := by
  refine ⟨fun h => ?_, fun h => by simp [tpar, newPar, h]⟩
  by_contra hb
  obtain ⟨g, hX, hv, hpot⟩ := exists_pred hb
  unfold tpar newPar at h
  rw [ite_eq_right hb, pick_eq_none] at h
  exact notMem_empty g (h ▸ mem_filter.2 ⟨mem_links.2 ⟨hX, hv⟩, hpot⟩)

theorem tpar_open {v : V} (hv : O v) : tpar ends O num X v = none :=
  tpar_eq_none.2 (by rw [pot_open hv]; simp [base, hv])

/-- Two sound states become equal after `3R + 4` steps. -/
theorem iterate_comm_eq {R : ℕ} (hR : ∀ v, dep ends O num X v ≤ R) {s s' : Cell V E}
    (hs : Sound ends O num X s) (hs' : Sound ends O num X s') :
    (comm ends O num X σ)^[3 * R + 4] s = (comm ends O num X σ)^[3 * R + 4] s' := by
  set f := comm ends O num X σ with hf
  have hlab : ∀ {s : Cell V E}, Sound ends O num X s → ∀ k, R < k →
      (f^[k] s).lab = pot ends O num X := fun hs k hk =>
    funext fun v => lab_iterate hs k v (lt_of_le_of_lt (hR v) hk)
  have hpar : ∀ {s : Cell V E}, Sound ends O num X s → ∀ k, R + 1 < k →
      (f^[k] s).par = tpar ends O num X := fun {s} hs k hk => by
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    change newPar ends O num X (f^[k] s).lab = _
    rw [hlab hs k (by omega)]; rfl
  have hy : ∀ j v, R < dep ends O num X v + j →
      (f^[R + 2 + j] s).y v = (f^[R + 2 + j] s').y v := by
    intro j
    induction j with
    | zero => intro v hv; have := hR v; omega
    | succ j ih =>
      intro v hv
      rw [← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply']
      change newY ends O σ (f^[R + 2 + j] s).par _ v = newY ends O σ (f^[R + 2 + j] s').par _ v
      rw [hpar hs _ (by omega), hpar hs' _ (by omega)]
      unfold newY
      split_ifs
      · rfl
      · refine congrArg _ (sum_congr rfl fun h hh => ih _ ?_)
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hh
        have h3 := dep_of_succ (tpar_some h2).2.2
        rw [mirror_mirror, h1] at h3
        omega
  have hact : ∀ j v, dep ends O num X v < j →
      (f^[2 * R + 3 + j] s).act v = (f^[2 * R + 3 + j] s').act v := by
    intro j
    induction j with
    | zero => intro v hv; omega
    | succ j ih =>
      intro v hv
      have hyv := hy (R + 1 + j) v (by omega)
      rw [show R + 2 + (R + 1 + j) = 2 * R + 3 + j by ring] at hyv
      rw [← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply']
      change newAct ends O (f^[2 * R + 3 + j] s).par _ _ v =
        newAct ends O (f^[2 * R + 3 + j] s').par _ _ v
      rw [hpar hs _ (by omega), hpar hs' _ (by omega)]
      unfold newAct
      split_ifs
      · rfl
      · cases hp : tpar ends O num X v with
        | none => exact hyv
        | some h =>
          refine ih _ ?_
          have := dep_of_succ (tpar_some hp).2.2
          omega
  refine Cell.ext ?_ ?_ (funext fun v => ?_) (funext fun v => ?_)
  · rw [hlab hs _ (by omega), hlab hs' _ (by omega)]
  · rw [hpar hs _ (by omega), hpar hs' _ (by omega)]
  · have := hy (2 * R + 2) v (by omega)
    rwa [show R + 2 + (2 * R + 2) = 3 * R + 4 by ring] at this
  · have := hact (R + 1) v (by have := hR v; omega)
    rwa [show 2 * R + 3 + (R + 1) = 3 * R + 4 by ring] at this

variable (ends O num X σ) in
/-- The limit state. -/
noncomputable def fix : Cell V E :=
  (comm ends O num X σ)^[3 * Fintype.card V + 4] (start O num)

theorem comm_fix : comm ends O num X σ (fix ends O num X σ) = fix ends O num X σ := by
  unfold fix
  rw [← Function.iterate_succ_apply' (ClusterAutomaton.comm ends O num X σ),
    Function.iterate_succ_apply]
  exact iterate_comm_eq (fun v => (dep_lt v).le) sound_start.comm sound_start

/-- **Convergence**: if all depths are at most `R`, every sound state reaches the limit state after
`3R + 4` steps. -/
theorem iterate_comm {R : ℕ} (hR : ∀ v, dep ends O num X v ≤ R) {s : Cell V E}
    (hs : Sound ends O num X s) :
    (comm ends O num X σ)^[3 * R + 4] s = fix ends O num X σ := by
  have h1 : Sound ends O num X (fix ends O num X σ) := sound_start.iterate _
  rw [iterate_comm_eq hR hs h1]
  exact Function.iterate_fixed comm_fix _

theorem fix_lab : (fix ends O num X σ).lab = pot ends O num X :=
  funext fun v => lab_iterate sound_start _ v
    ((dep_lt (ends := ends) (O := O) (num := num) (X := X) v).trans (by omega))

theorem fix_par : (fix ends O num X σ).par = tpar ends O num X := by
  rw [← comm_fix]
  change newPar ends O num X (fix ends O num X σ).lab = _
  rw [fix_lab]; rfl

theorem fix_y {v : V} (hv : ¬ O v) : (fix ends O num X σ).y v =
    σ v + ∑ h with endOf ends h = v ∧ tpar ends O num X (endOf ends (mirror h)) = some (mirror h),
      (fix ends O num X σ).y (endOf ends (mirror h)) := by
  conv_lhs => rw [← comm_fix]
  change newY ends O σ (fix ends O num X σ).par _ v = _
  rw [newY, ite_eq_right hv, fix_par]

theorem fix_act_open {v : V} (hv : O v) : (fix ends O num X σ).act v = 0 := by
  rw [← comm_fix]; exact ite_eq_left hv

theorem fix_act_none {v : V} (hv : ¬ O v) (h : tpar ends O num X v = none) :
    (fix ends O num X σ).act v = (fix ends O num X σ).y v := by
  conv_lhs => rw [← comm_fix]
  change newAct ends O (fix ends O num X σ).par _ _ v = _
  rw [newAct, ite_eq_right hv, fix_par, h]

theorem fix_act_some {v : V} (hv : ¬ O v) {h : E × Bool} (hh : tpar ends O num X v = some h) :
    (fix ends O num X σ).act v = (fix ends O num X σ).act (endOf ends (mirror h)) := by
  conv_lhs => rw [← comm_fix]
  change newAct ends O (fix ends O num X σ).par _ _ v = _
  rw [newAct, ite_eq_right hv, fix_par, hh]

end Convergence

/-! ### The tree, the correction and the parity -/

section Tree

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O] (num : V → ℕ)

/-- The correction written on the pointers: the edge `par v` carries the bit `y v`. -/
def corr (s : Cell V E) : E → F2 := fun e =>
  ∑ b, if s.par (endOf ends (e, b)) = some (e, b) then s.y (endOf ends (e, b)) else 0

/-- The edges of the breadth-first trees. -/
noncomputable def tree (X : Finset E) : Finset E :=
  univ.filter fun e => ∃ b, tpar ends O num X (endOf ends (e, b)) = some (e, b)

variable {ends O num} {X : Finset E} {σ : V → F2}

theorem tree_subset : tree ends O num X ⊆ X := fun e he => by
  obtain ⟨b, hb⟩ := (mem_filter.1 he).2
  exact (tpar_some hb).1

theorem corr_fix_mem : corr ends (fix ends O num X σ) ∈ supp (tree ends O num X) := by
  intro e he
  refine sum_eq_zero fun b _ => ite_eq_right fun h => he (mem_filter.2 ⟨mem_univ _, b, ?_⟩)
  rwa [fix_par] at h

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem mark_eq (h : E × Bool) (v : V) :
    EndpointPairing.mark (ends h.1).1 (ends h.1).2 v =
      (if endOf ends h = v then 1 else 0) + if endOf ends (mirror h) = v then 1 else 0 := by
  obtain ⟨e, b⟩ := h
  cases b <;>
    simp [EndpointPairing.mark, Pi.single_apply, endOf, mirror, eq_comm, add_comm]

/-- **The boundary of the correction** is the syndrome, up to the parity bits of the roots. -/
theorem relBd_corr {v : V} (hv : ¬ O v) : relBd ends O (corr ends (fix ends O num X σ)) v =
    σ v + if tpar ends O num X v = none then (fix ends O num X σ).y v else 0 := by
  set f := fix ends O num X σ with hf
  have hpar : f.par = tpar ends O num X := fix_par
  rw [relBd_apply, ite_eq_right hv]
  have h1 : ∑ e, corr ends f e * EndpointPairing.mark (ends e).1 (ends e).2 v =
      ∑ h : E × Bool, (if tpar ends O num X (endOf ends h) = some h then f.y (endOf ends h)
        else 0) * ((if endOf ends h = v then 1 else 0) +
          if endOf ends (mirror h) = v then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [corr, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [hpar, ← mark_eq (ends := ends) (e, b) v]
  rw [h1]
  simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
  have h2 : ∑ h : E × Bool, (if endOf ends h = v then
      (if tpar ends O num X (endOf ends h) = some h then f.y (endOf ends h) else 0) else 0) =
      if tpar ends O num X v = none then 0 else f.y v := by
    cases hp : tpar ends O num X v with
    | none =>
      rw [ite_eq_left rfl]
      refine sum_eq_zero fun h _ => ?_
      split_ifs with h1 h2
      · rw [h1, hp] at h2; exact absurd h2 (by simp)
      · rfl
      · rfl
    | some g =>
      rw [ite_eq_right (by simp), sum_eq_single_of_mem g (mem_univ _) fun h _ hne => ?_]
      · have := (tpar_some hp).2.1
        simp [this, hp]
      · split_ifs with h1 h2
        · rw [h1, hp] at h2; exact absurd (Option.some.inj h2).symm hne
        · rfl
        · rfl
  have h3 : ∑ h : E × Bool, (if endOf ends (mirror h) = v then
      (if tpar ends O num X (endOf ends h) = some h then f.y (endOf ends h) else 0) else 0) =
      ∑ h with endOf ends h = v ∧ tpar ends O num X (endOf ends (mirror h)) = some (mirror h),
        f.y (endOf ends (mirror h)) := by
    rw [sum_filter]
    refine Fintype.sum_equiv ⟨mirror, mirror, mirror_mirror, mirror_mirror⟩ _ _ fun h => ?_
    simp only [Equiv.coe_fn_mk, mirror_mirror, ite_and]
  have h4 := fix_y (ends := ends) (O := O) (num := num) (X := X) (σ := σ) hv
  rw [← hf] at h4
  rw [h2, h3]
  set S := ∑ h with endOf ends h = v ∧ tpar ends O num X (endOf ends (mirror h)) = some (mirror h),
        f.y (endOf ends (mirror h))
  have h5 : S = f.y v + σ v := by rw [h4, add_comm (σ v), add_assoc, F2.add_self, add_zero]
  rw [h5]
  split_ifs
  · rw [zero_add, add_comm]
  · rw [← add_assoc, F2.add_self, zero_add, add_zero]

/-- The pointers form a relative forest. -/
theorem isForest_tree : IsForest ends O (tree ends O num X) := by
  intro w hw hbd
  by_contra hne
  -- a vertex of largest potential whose tree edge is used
  set S := univ.filter fun v => ∃ h, tpar ends O num X v = some h ∧ w h.1 ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨e, he⟩ := Function.ne_iff.1 hne
    have het : e ∈ tree ends O num X := by
      by_contra h; exact he (hw e h)
    obtain ⟨b, hb⟩ := (mem_filter.1 het).2
    exact ⟨_, mem_filter.2 ⟨mem_univ _, _, hb, he⟩⟩
  obtain ⟨v, hvS, hmax⟩ := exists_max_image S (pot ends O num X) hS
  obtain ⟨h, hh, hwh⟩ := (mem_filter.1 hvS).2
  obtain ⟨-, hhv, hpot⟩ := tpar_some hh
  have hvO : ¬ O v := fun hO => by rw [tpar_open hO] at hh; exact absurd hh (by simp)
  have h0 := congrFun hbd v
  rw [relBd_apply, ite_eq_right hvO, sum_eq_single_of_mem h.1 (mem_univ _) fun e _ hne' => ?_] at h0
  · refine hwh ?_
    have hv' : endOf ends (mirror h) ≠ v := fun h' => by rw [h'] at hpot; omega
    rwa [mark_eq h v, ite_eq_left hhv, ite_eq_right hv', add_zero, mul_one] at h0
  · -- any other edge at `v` is the tree edge of a neighbour of larger potential
    by_contra hprod
    have hwe : w e ≠ 0 := left_ne_zero_of_mul hprod
    have het : e ∈ tree ends O num X := by
      by_contra h; exact hwe (hw e h)
    obtain ⟨b, hb⟩ := (mem_filter.1 het).2
    have h2 := (tpar_some hb).2.2
    have hm := right_ne_zero_of_mul hprod
    rw [mark_eq (e, b) v] at hm
    by_cases h3 : endOf ends (e, b) = v
    · rw [h3, hh] at hb
      exact hne' (congrArg Prod.fst (Option.some.inj hb)).symm
    · by_cases h4 : endOf ends (mirror (e, b)) = v
      · have := hmax _ (mem_filter.2 ⟨mem_univ _, _, hb, hwe⟩)
        rw [h4] at h2
        omega
      · simp [h3, h4] at hm

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- A root that is not open lies in a cluster without open vertices, and is its only root. -/
theorem root_unique (hnum : Function.Injective num) {r w : V} (hr : ¬ O r)
    (h : pot ends O num X r = base O num r) (hw : w ∈ cluster ends X r) :
    ¬ O w ∧ (pot ends O num X w = base O num w → w = r) := by
  have hrw := mem_cluster.1 hw
  have hd := dist_lt_card hrw
  have hd' := dist_lt_card hrw.symm
  have h1 := pot_le (O := O) (num := num) hrw.symm
  rw [h] at h1
  have hwO : ¬ O w := fun hO => by
    simp only [base, hr, hO, ite_true, ite_false, zero_add] at h1
    have : Fintype.card V + 1 ≤ (num r + 1) * (Fintype.card V + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  refine ⟨hwO, fun h' => hnum ?_⟩
  have h2 := pot_le (O := O) (num := num) hrw
  rw [h'] at h2
  simp only [base, hr, hwO, ite_false] at h1 h2
  have aux : ∀ a b d : ℕ, d < Fintype.card V →
      (a + 1) * (Fintype.card V + 1) ≤ (b + 1) * (Fintype.card V + 1) + d → a ≤ b := by
    intro a b d hd h
    by_contra hab
    have : (b + 1 + 1) * (Fintype.card V + 1) ≤ (a + 1) * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [add_mul (b + 1)] at this
    omega
  exact le_antisymm (aux _ _ _ hd h2) (aux _ _ _ hd' h1)

/-- The bit `y` of a root is the parity of the syndrome in its cluster. -/
theorem fix_y_root (hnum : Function.Injective num) {r : V} (hr : ¬ O r)
    (h : tpar ends O num X r = none) :
    (fix ends O num X σ).y r = ∑ w ∈ cluster ends X r, σ w := by
  have hroot := fun {w} => root_unique (ends := ends) (X := X) (w := w) hnum hr (tpar_eq_none.1 h)
  have h1 : ∑ w ∈ cluster ends X r, relBd ends O (corr ends (fix ends O num X σ)) w = 0 := by
    have := components_of_realisable (ends := ends) (O := O)
      (supp_mono tree_subset (corr_fix_mem (ends := ends) (O := O) (num := num) (X := X)
        (σ := σ))) r fun w hw => (hroot (mem_cluster.2 hw)).1
    convert this using 2
    ext w; simp [mem_cluster]
  rw [sum_congr rfl fun w hw => relBd_corr (hroot hw).1, sum_add_distrib,
    sum_eq_single_of_mem r (self_mem_cluster X r) fun w hw hne =>
      ite_eq_right fun hn => hne ((hroot hw).2 (tpar_eq_none.1 hn)), ite_eq_left h] at h1
  have h2 := congrArg (· + (fix ends O num X σ).y r) h1
  simp only [add_assoc, F2.add_self, add_zero, zero_add] at h2
  exact h2.symm

/-- **The automaton finds the active clusters.** -/
theorem fix_act_iff (hnum : Function.Injective num) (v : V) :
    (fix ends O num X σ).act v = 1 ↔ IsActive O σ (cluster ends X v) := by
  induction hn : pot ends O num X v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hO : O v
    · rw [fix_act_open hO]
      exact ⟨fun h => absurd h (by decide), fun h => absurd hO (h.1 v (self_mem_cluster X v))⟩
    cases hp : tpar ends O num X v with
    | none =>
      rw [fix_act_none hO hp, fix_y_root hnum hO hp]
      exact ⟨fun h => ⟨fun w hw => (root_unique hnum hO (tpar_eq_none.1 hp) hw).1, h⟩,
        fun h => h.2⟩
    | some h =>
      obtain ⟨hX, hv, hpot⟩ := tpar_some hp
      rw [fix_act_some hO hp, ih _ (by omega) _ rfl]
      have h1 : endOf ends (mirror h) ∈ cluster ends X v :=
        mem_cluster.2 (hv ▸ endOf_reachable hX)
      rw [cluster_eq_of_mem h1]

/-- If no cluster is active, the automaton writes a correction of the syndrome. -/
theorem relBd_corr_eq (hnum : Function.Injective num) (hσ : ∀ v, O v → σ v = 0)
    (h : ∀ v, ¬ IsActive O σ (cluster ends X v)) :
    relBd ends O (corr ends (fix ends O num X σ)) = σ := by
  funext v
  by_cases hO : O v
  · rw [relBd_apply_of_open _ _ _ hO, hσ v hO]
  rw [relBd_corr hO]
  split_ifs with hp
  · have h1 := (fix_act_iff (ends := ends) (X := X) (σ := σ) hnum v).not.2 (h v)
    rw [fix_act_none hO hp] at h1
    rw [show (fix ends O num X σ).y v = 0 by revert h1; generalize (fix ends O num X σ).y v = a
                                             revert a; decide, add_zero]
  · exact add_zero _

/-- The pointers span the edges `X`. -/
theorem spans_tree (hnum : Function.Injective num) :
    Spans ends O X (tree ends O num X) := by
  refine ⟨tree_subset, fun z hz => ⟨_, corr_fix_mem (num := num) (σ := relBd ends O z),
    relBd_corr_eq hnum (fun v hv => relBd_apply_of_open _ _ _ hv) fun v hact => ?_⟩⟩
  have := components_of_realisable (ends := ends) (O := O) hz v
    fun w hw => hact.1 w (mem_cluster.2 hw)
  refine zero_ne_one (this.symm.trans ?_)
  convert hact.2 using 2
  ext w; simp [mem_cluster]

end Tree

end ClusterAutomaton
