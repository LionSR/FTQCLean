/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomImpl.Augment
import FTQCLean.Binary.BlossomImpl.Grow
import FTQCLean.Binary.BlossomImpl.Reroot
import FTQCLean.Binary.BlossomImpl.Shrink
import FTQCLean.Binary.BlossomPotential
import FTQCLean.ForMathlib.Computability.Costed

/-!
# Edmonds' algorithm in a cubic number of elementary operations

Gottesman L16911–16912 states without proof that Edmonds' algorithm runs in polynomial time,
`O(m³)` for `m` defects in its best general version. The algorithm is Algorithm 17.6 of the book,
formalized as the step relation `Edmonds.Blossom.Step`. This file runs it as a computable
function on explicit data structures (`Edmonds.Blossom.Impl.Conc`: a partner array, vertex and
blossom weights, blossom stacks, parent edges, and the least-slack arrays of the standard `O(n³)`
primal-dual implementation, Lawler, *Combinatorial Optimization*, §6.10, and Gabow's thesis), and
counts its elementary operations.

`Edmonds.Blossom.Impl.cstep` performs one step: it tests the root, scans the vertices for the
four events of Subroutine 17.4 in the slack arrays, and performs the step found
(`Edmonds.Blossom.Impl.augment1`, `augment2`, `grow`, `shrink`, `expand`, `adjust`, or a new tree
`reroot`), returning the new arrays and the operations charged.
`Edmonds.Blossom.Impl.run` iterates it from step 1 of Algorithm 17.6.

## Cost model

A unit-cost random-access machine on `n` vertices, given the vertex list and an adjacency test.
One operation is charged for each array read or write, each arithmetic operation or comparison of
weights (rational numbers), each test of an edge, of the membership of a vertex in a node, or of
the equality of two nodes (a node is named by an identifier, its blossom or its vertex), and each
membership test of an edge in the new matching, which is written into an `n × n` array. Arrays,
written as functions, are updated in place: an entry that keeps its value is not charged, and an
entry that is computed is charged the operations computing it from the arrays before the step.
The charges of every step are stated with its definition (`Edmonds.Blossom.Impl.scanCost`,
`augmentCost`, `growCost`, `shrinkCost`, `expandCost`, `adjustCost`, `rerootCost`, and
`outerCost` for the update of the slack arrays) and bound the operations of the step from above.

## Main statements

* `Edmonds.Blossom.Impl.run_isMaxWeight`: the matching computed has maximum weight.
* `Edmonds.Blossom.Impl.run_cost_le`: the computation takes at most `5000 n³` operations on `n`
  vertices.

The bound comes from a potential: a tree step (grow, shrink, expand, adjust) costs `O(n (1 + u))`
when `u` vertices become outer, an augmentation or a new tree `O(n²)`, and
`128 n (φ + o) + 256 n² (2 |U| + ρ)` pays for every step, with `φ`, `o`, `U`, `ρ` the quantities
of `FTQCLean.Binary.BlossomPotential`.
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ)
  (vs : List V)

/-- The operations charged in every step with an admissible tree: the test of the root (`2`), and
at most `48` operations a vertex for the four scans for events and the scan for a matched edge
leaving a node (a vertex costs at most `5`, `10`, `9` and `5` operations in the scans `find1` to
`find4`, `5` in `findMate`, and one to move along the list in each of the five scans). -/
def scanCost (n : ℕ) : ℕ := 48 * n + 2

/-- Step 6(a) or 6(b) at event `Δ₂`, found at the unlabelled vertex `v`: augment when no matched
edge leaves its node, grow the tree otherwise. -/
def stepGrow (c : Conc V) (v : V) : Option (Costed (Conc V)) :=
  match c.best2 v with
  | none => none
  | some u =>
    match findMate vs c (c.top v) with
    | none => some ⟨augment2 vs c u v, scanCost vs.length + augmentCost vs.length⟩
    | some c0 =>
      match c.mate c0 with
      | none => none
      | some d => some ⟨grow E w vs c u v c0 d,
          scanCost vs.length + growCost vs.length (growU vs c d).length⟩

/-- Steps 6(c), 6(d) and the weight adjustment: shrink at event `Δ₃`, expand at event `Δ₄`,
adjust otherwise. -/
def stepBlossom (c : Conc V) : Option (Costed (Conc V)) :=
  match find3 w vs c with
  | some a =>
    match c.best3 (c.top a) with
    | none => none
    | some p => some ⟨shrink E w vs c p.1 p.2, scanCost vs.length +
        shrinkCost vs.length (shrinkCyc c vs.length p.1 p.2).n
          (shrinkU vs c (shrinkCyc c vs.length p.1 p.2)).length⟩
  | none =>
    match find4 vs c with
    | some v => some ⟨expand E w vs c (c.top v),
        scanCost vs.length + expandCost vs.length (expandU vs c (c.top v)).length⟩
    | none => some ⟨adjust w vs c, scanCost vs.length + adjustCost vs.length⟩

/-- One step with an admissible tree: augment at event `Δ₁`, otherwise as `stepGrow` or
`stepBlossom`. -/
def stepTree (c : Conc V) : Option (Costed (Conc V)) :=
  match find1 vs c with
  | some y => some ⟨augment1 vs c y, scanCost vs.length + augmentCost vs.length⟩
  | none =>
    match find2 w vs c with
    | some v => stepGrow E w vs c v
    | none => stepBlossom E w vs c

/-- One step of Algorithm 17.6 on the arrays with the operations charged, or `none` when the
algorithm stops: the tree is not admissible and no unmatched vertex has positive weight. -/
def cstep (c : Conc V) : Option (Costed (Conc V)) :=
  if c.top c.r ∈ c.O ∧ 0 < c.x c.r then stepTree E w vs c
  else (findRoot vs c).map fun v => ⟨reroot E w vs c v, rerootCost vs.length + 2⟩

/-- At most `f` steps from `c`: the final arrays and the operations charged, including the final
test (`3 n + 2`). -/
def runC : ℕ → Conc V → Costed (Conc V)
  | 0, c => pure c
  | f + 1, c =>
    match cstep E w vs c with
    | some p => p >>= runC f
    | none => ⟨c, 3 * vs.length + 2⟩

/-- The arrays at step 1 of Algorithm 17.6: the empty matching, vertex weights half the largest
weight of an incident edge, no blossoms and no tree. -/
def initC (r : V) : Conc V where
  mate _ := none
  x v := (E.filter (v ∈ ·)).fold max 0 w / 2
  Ω := ∅
  z _ := 0
  cyc _ := ⟨0, fun _ => ∅, fun _ => r, fun _ => r⟩
  S := univ.image singleton
  r := r
  O := ∅
  I := ∅
  stk _ := []
  par _ := (r, r)
  best2 _ := none
  row _ _ := none
  best3 _ := none

/-- The operations charged for step 1 on `n` vertices and `m` edges: two passes over the edges
for the weight of each vertex, the `n²` entries of the array indexed by node and vertex, and six
arrays indexed by vertices. -/
def initCost (n m : ℕ) : ℕ := 2 * n * m + n * n + 6 * n

/-- **Edmonds' algorithm** (Algorithm 17.6) from step 1 with root `r`, with enough iterations:
the final arrays and the number of operations charged. -/
def run (r : V) : Costed (Conc V) := do
  Costed.tick (initCost vs.length E.card)
  runC E w vs (12 * vs.length ^ 2 + 16 * vs.length + 4) (initC E w r)

section Spec

variable {E w vs}

theorem stepTree_ne_none (c : Conc V) : stepTree E w vs c ≠ none := by
  unfold stepTree
  cases h1 : find1 vs c with
  | some y => simp
  | none =>
    cases h2 : find2 w vs c with
    | some v =>
      have h := List.find?_some h2
      simp only [tight2, Bool.and_eq_true] at h
      obtain ⟨u, hu, -⟩ := (Option.any_eq_true _ _).mp h.2
      simp only [stepGrow, hu]
      cases hm : findMate vs c (c.top v) with
      | none => simp
      | some c0 =>
        have h' := List.find?_some hm
        simp only [Bool.and_eq_true] at h'
        obtain ⟨d, hd, -⟩ := (Option.any_eq_true _ _).mp h'.2
        simp [hd]
    | none =>
      simp only [stepBlossom]
      cases h3 : find3 w vs c with
      | some a =>
        have h := List.find?_some h3
        simp only [tight3, Bool.and_eq_true] at h
        obtain ⟨p, hp, -⟩ := (Option.any_eq_true _ _).mp h.2
        simp [hp]
      | none => cases find4 vs c <;> simp

omit [DecidableEq V] in
theorem length_eq_card (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) : vs.length = Fintype.card V := by
  classical
  rw [← List.toFinset_card_of_nodup hnd, ← card_univ]
  congr 1
  exact eq_univ_of_forall fun v => List.mem_toFinset.mpr (hvs v)

omit [Fintype V] in
theorem not_valid_of_O {σ : State V} (h : σ.O = ∅) : ¬ Valid σ := fun hv => by
  obtain ⟨X, hX, -⟩ := State.mem_Overt.mp hv.1
  rw [h] at hX
  exact notMem_empty X hX

variable (E w vs) in
/-- The conclusion for one step from `c` to `c'` charged `k` operations: the invariants are kept,
the step is one of Algorithm 17.6, and either `u` vertices become outer and the step is charged
at most `128 n (1 + u)`, or the step is charged at most `128 n²` and the tree is abandoned or
started. -/
def StepOK (c c' : Conc V) (k : ℕ) : Prop :=
  Rel E w c' ∧ Step E w c.abs c'.abs ∧
    ((∃ u, k ≤ 128 * (vs.length + vs.length * u) ∧ outN c'.abs + u = outN c.abs) ∨
      (k ≤ 128 * (vs.length * vs.length) ∧ ¬ (Valid c.abs ∧ Valid c'.abs)))

theorem augment_cost_le {n : ℕ} (hn : 1 ≤ n) :
    scanCost n + augmentCost n ≤ 128 * (n * n) := by
  have h1 : n ≤ n * n := Nat.le_mul_self n
  have h2 : 4 * n * n = 4 * (n * n) := by ring
  unfold scanCost augmentCost
  omega

theorem stepGrow_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {v : V}
    (hv2 : tight2 w c v = true) {c' : Conc V} {k : ℕ} (h : stepGrow E w vs c v = some ⟨c', k⟩) :
    StepOK E w vs c c' k := by
  have hn : 1 ≤ vs.length := List.length_pos_of_mem (hvs c.r)
  simp only [tight2, Bool.and_eq_true, decide_eq_true_eq] at hv2
  obtain ⟨⟨hvO, hvI⟩, hany⟩ := hv2
  unfold stepGrow at h
  split at h
  · cases h
  · rename_i u hb
    rw [hb] at hany
    simp only [Option.any_some, decide_eq_true_eq] at hany
    split at h
    · rename_i hm
      simp only [Option.some.injEq, Costed.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := augment2_spec hE hvs hR hr hxr hvO hvI hb hany hm
      exact ⟨h1, h2, Or.inr ⟨augment_cost_le hn, fun hv => not_valid_of_O rfl hv.2⟩⟩
    · rename_i c0 hm
      have hc0 := List.find?_some hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
      split at h
      · cases h
      · rename_i d hd
        rw [hd] at hc0
        simp only [Option.any_some, decide_eq_true_eq] at hc0
        simp only [Option.some.injEq, Costed.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := grow_spec hE hvs hnd hR hr hxr hvO hvI hb hany hc0.1 hd hc0.2
        refine ⟨h1, h2, Or.inl ⟨_, ?_, h3⟩⟩
        have : 48 * vs.length * ((growU vs c d).length + 1) =
          48 * (vs.length * (growU vs c d).length) + 48 * vs.length := by ring
        unfold scanCost growCost outerCost
        omega

theorem stepBlossom_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) (h1 : ¬ Ev1 c.abs)
    (h2 : ¬ Ev2 E w c.abs) {c' : Conc V} {k : ℕ} (h : stepBlossom E w vs c = some ⟨c', k⟩) :
    StepOK E w vs c c' k := by
  have hn : 1 ≤ vs.length := List.length_pos_of_mem (hvs c.r)
  have hO : c.O.Nonempty := ⟨_, hr⟩
  unfold stepBlossom at h
  split at h
  · rename_i a h3
    have ha := List.find?_some h3
    simp only [tight3, Bool.and_eq_true, decide_eq_true_eq] at ha
    split at h
    · cases h
    · rename_i p hp
      rw [hp] at ha
      simp only [Option.any_some, decide_eq_true_eq] at ha
      simp only [Option.some.injEq, Costed.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, hp1, -, -⟩ := ((hR.slack hO).best3 _ ha.1).mem hp
      have hb3 : c.best3 (c.top p.1) = some (p.1, p.2) := by rw [hp1, hp]
      obtain ⟨h1, h2, h3, h4⟩ :=
        shrink_spec hE hvs hnd hR hr hxr (by rw [hp1]; exact ha.1) hb3 ha.2
      refine ⟨h1, h2, Or.inl ⟨_, ?_, h3⟩⟩
      set u := (shrinkU vs c (shrinkCyc c vs.length p.1 p.2)).length
      set nc := (shrinkCyc c vs.length p.1 p.2).n
      have e1 : 48 * vs.length * (u + 1) = 48 * (vs.length * u) + 48 * vs.length := by ring
      have e2 := Nat.mul_le_mul_left (8 * vs.length) h4
      have e3 : 8 * vs.length * (2 * u + 1) = 16 * (vs.length * u) + 8 * vs.length := by ring
      unfold scanCost shrinkCost outerCost
      omega
  · rename_i h3
    have h3' := no_ev3 hvs hR hO h3
    split at h
    · rename_i v h4
      have hv := List.find?_some h4
      simp only [decide_eq_true_eq] at hv
      simp only [Option.some.injEq, Costed.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := expand_spec hE hvs hnd hR hr hxr hv.2.1 hv.1 hv.2.2
      refine ⟨h1, h2, Or.inl ⟨_, ?_, h3⟩⟩
      have : 48 * vs.length * ((expandU vs c (c.top v)).length + 1) =
        48 * (vs.length * (expandU vs c (c.top v)).length) + 48 * vs.length := by ring
      unfold scanCost expandCost outerCost
      omega
    · rename_i h4
      simp only [Option.some.injEq, Costed.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hR', hs⟩ := adjust_spec hE hvs hR hr hxr h1 h2 h3' (no_ev4 hvs hR h4)
      refine ⟨hR', hs, ?_⟩
      have hle : scanCost vs.length + adjustCost vs.length ≤ 128 * vs.length := by
        unfold scanCost adjustCost; omega
      by_cases hv : Valid (adjust w vs c).abs
      · exact Or.inl ⟨0, by omega, rfl⟩
      · exact Or.inr ⟨hle.trans (Nat.mul_le_mul_left _ (Nat.le_mul_self _)), fun h => hv h.2⟩

theorem cstep_some (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) {c' : Conc V} {k : ℕ} (h : cstep E w vs c = some ⟨c', k⟩) :
    StepOK E w vs c c' k := by
  have hn : 1 ≤ vs.length := List.length_pos_of_mem (hvs c.r)
  unfold cstep at h
  split_ifs at h with hv
  · obtain ⟨hr, hxr⟩ := hv
    have hO : c.O.Nonempty := ⟨_, hr⟩
    unfold stepTree at h
    split at h
    · rename_i y h1
      simp only [Option.some.injEq, Costed.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hR', hs⟩ := augment1_spec hE hvs hR hr hxr h1
      exact ⟨hR', hs, Or.inr ⟨augment_cost_le hn, fun hv => not_valid_of_O rfl hv.2⟩⟩
    · rename_i h1
      split at h
      · rename_i v h2
        exact stepGrow_spec hE hvs hnd hR hr hxr (List.find?_some h2) h
      · rename_i h2
        exact stepBlossom_spec hE hvs hnd hR hr hxr (no_ev1 hvs hR h1) (no_ev2 hvs hR hO h2) h
  · obtain ⟨v, hv', hk⟩ := Option.map_eq_some_iff.mp h
    simp only [Costed.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have hval : ¬ Valid c.abs := fun h' => hv ⟨hR.mem_Overt.mp h'.1, h'.2⟩
    obtain ⟨hR', hs, -⟩ := reroot_spec hE hvs hR hval hv'
    refine ⟨hR', hs, Or.inr ⟨?_, fun h => hval h.1⟩⟩
    have : 48 * vs.length * (vs.length + 1) = 48 * (vs.length * vs.length) + 48 * vs.length := by
      ring
    have h1 : vs.length ≤ vs.length * vs.length := Nat.le_mul_self _
    unfold rerootCost outerCost
    omega

theorem cstep_none (hE : Loopless E) (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c)
    (h : cstep E w vs c = none) : IsMaxWeight E w c.abs.M := by
  unfold cstep at h
  split_ifs at h with hv
  · exact absurd h (stepTree_ne_none c)
  · exact isMaxWeight_of_findRoot hE hvs hR (Option.map_eq_none_iff.mp h)

variable (E w vs) in
/-- The potential that pays for the operations: `128 n (φ + o) + 256 n² (2 |U| + ρ)`. -/
noncomputable def pot (σ : State V) : ℕ :=
  128 * (vs.length * phi E w σ) + 128 * (vs.length * outN σ) +
    256 * (vs.length * vs.length * rank2 σ)

theorem pay (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c c' : Conc V} {k : ℕ}
    (hR : Rel E w c) (h : StepOK E w vs c c' k) :
    k + pot E w vs c'.abs ≤ pot E w vs c.abs ∧ phi E w c'.abs < phi E w c.abs := by
  obtain ⟨-, hstep, hk⟩ := h
  obtain ⟨hphi, hrk, hrk', -⟩ := potential_step hE hR.inv hstep
  have hlen := length_eq_card hvs hnd
  have h1 := Nat.mul_le_mul_left vs.length hphi
  rw [Nat.mul_add, Nat.mul_one] at h1
  have h3 := Nat.mul_le_mul_left (vs.length * vs.length) hrk
  unfold pot
  refine ⟨?_, by omega⟩
  rcases hk with ⟨u, hku, hout⟩ | ⟨hkn, hnv⟩
  · have h2 : vs.length * outN c'.abs + vs.length * u = vs.length * outN c.abs := by
      rw [← Nat.mul_add, hout]
    omega
  · have h4 := Nat.mul_le_mul_left (vs.length * vs.length) (hrk' hnv)
    rw [Nat.mul_add, Nat.mul_one] at h4
    have h5 : vs.length * outN c'.abs ≤ vs.length * vs.length :=
      Nat.mul_le_mul_left _ (hlen ▸ outN_le_card _)
    omega

theorem runC_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) :
    ∀ f (c : Conc V), Rel E w c → phi E w c.abs < f →
      IsMaxWeight E w (runC E w vs f c).val.abs.M ∧
        (runC E w vs f c).cost ≤ pot E w vs c.abs + (3 * vs.length + 2) := by
  intro f
  induction f with
  | zero => intro c _ h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro c hR hf
    cases hc : cstep E w vs c with
    | none =>
      simp only [runC, hc]
      exact ⟨cstep_none hE hvs hR hc, by omega⟩
    | some p =>
      obtain ⟨c', k⟩ := p
      have hok := cstep_some hE hvs hnd hR hc
      obtain ⟨hpay, hlt⟩ := pay hE hvs hnd hR hok
      obtain ⟨hmax, hcost⟩ := ih c' hok.1 (by omega)
      simp only [runC, hc, Costed.bind_val, Costed.bind_cost]
      exact ⟨hmax, by omega⟩

omit [DecidableEq V] in
theorem card_edges_le (E : Finset (Sym2 V)) : E.card ≤ Fintype.card V * Fintype.card V := by
  have h := card_le_univ E
  rw [Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel] at h
  have h2 : (Fintype.card V + 1) * Fintype.card V ≤ 2 * (Fintype.card V * Fintype.card V) := by
    have := Nat.le_mul_self (Fintype.card V)
    have e : (Fintype.card V + 1) * Fintype.card V =
      Fintype.card V * Fintype.card V + Fintype.card V := by ring
    omega
  exact h.trans (Nat.div_le_of_le_mul h2)

theorem initC_abs (r : V) : (initC E w r).abs = init E w r := by
  have hM : Conc.Medges (fun _ : V => (none : Option V)) = ∅ := by
    ext e; simp [Conc.Medges]
  change State.mk (Conc.Medges fun _ => none) _ _ _ _ _ _ _ _ = _
  rw [hM]
  rfl

theorem rel_initC (hE : Loopless E) (r : V) : Rel E w (initC E w r) where
  inv := by rw [initC_abs]; exact inv_init hE r
  mate_symm _ _ h := by cases h
  stack := ⟨fun v B => by simp [initC], fun _ => List.Pairwise.nil⟩
  tree h := absurd h (by simp [initC])
  slack h := absurd h (by simp [initC])

/-- **Edmonds' algorithm returns a maximum-weight matching** (Algorithm 17.6, Gottesman
L16911–16912): for every loopless graph `E` with rational weights `w` on vertices listed by `vs`
without repetition, and every root `r`, the matching computed by `run` has maximum weight. -/
theorem run_isMaxWeight (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) (r : V) :
    IsMaxWeight E w (run E w vs r).val.abs.M := by
  have hlen := length_eq_card hvs hnd
  have hR := rel_initC (w := w) hE r
  have hphi := phi_le hE hR.inv
  exact (runC_spec hE hvs hnd (12 * vs.length ^ 2 + 16 * vs.length + 4) _ hR
    (by rw [hlen]; omega)).1

/-- **Edmonds' algorithm takes `O(n³)` elementary operations** (Gottesman L16911–16912): under
the cost model of this file, `run` performs at most `5000 n³` operations on `n` vertices. -/
theorem run_cost_le (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) (r : V) :
    (run E w vs r).cost ≤ 5000 * Fintype.card V ^ 3 := by
  have hlen := length_eq_card hvs hnd
  have hR := rel_initC (w := w) hE r
  have hphi := phi_le hE hR.inv
  have hout := outN_le_card (initC E w r).abs
  have hrk := rank2_le (initC E w r).abs
  have hcost := (runC_spec hE hvs hnd (12 * vs.length ^ 2 + 16 * vs.length + 4) _ hR
    (by rw [hlen]; omega)).2
  have hEc := card_edges_le E
  simp only [run, Costed.bind_cost, Costed.tick_cost]
  unfold pot at hcost
  rw [hlen] at hcost ⊢
  set n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨r⟩
  have a1 := Nat.mul_le_mul_left n hphi
  have a2 := Nat.mul_le_mul_left n hout
  have a3 := Nat.mul_le_mul_left (n * n) hrk
  have a4 := Nat.mul_le_mul_left n hEc
  have a5 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn
  have a6 : n ≤ n * n := Nat.le_mul_self n
  have e1 : n * (12 * n ^ 2 + 16 * n + 3) = 12 * (n * n * n) + 16 * (n * n) + 3 * n := by ring
  have e2 : n * n * (2 * n + 1) = 2 * (n * n * n) + n * n := by ring
  have e3 : n * (n * n) = n * n * n := by ring
  have e4 : 2 * n * E.card = 2 * (n * E.card) := by ring
  have e5 : n ^ 3 = n * n * n := by ring
  unfold initCost
  omega

end Spec

end Impl

end Blossom

end Edmonds
