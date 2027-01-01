/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BlossomImpl.Augment
import FTQCLean.Binary.Matching.BlossomImpl.Grow
import FTQCLean.Binary.Matching.BlossomImpl.Reroot
import FTQCLean.Binary.Matching.BlossomImpl.Shrink
import FTQCLean.Binary.Matching.Blossom.Potential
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

`Edmonds.Blossom.Impl.cstepC` performs one step: it tests the root, scans the vertices for the
four events of Subroutine 17.4 in the slack arrays, and performs the step found
(`Edmonds.Blossom.Impl.augment1C`, `augment2C`, `growC`, `shrinkC`, `expandC`, `adjustC`, or a
new tree `rerootC`). `Edmonds.Blossom.Impl.run` sets up the arrays of step 1 of Algorithm 17.6
(`Edmonds.Blossom.Impl.initCC`) and iterates the step.

## Cost model

A unit-cost random-access machine on `n` vertices, given the vertex list and an adjacency test.
Every step is written in the monad `Costed`, in which each primitive charges itself: one
operation for each array read or write, each arithmetic operation or comparison of weights
(rational numbers), each test of an edge, of the membership of a vertex in a node, or of the
equality of two nodes (a node is named by an identifier, its blossom or its vertex), and each
membership test of an edge in the new matching, which is written into an `n × n` array. A pass
over a list (`Costed.foldlC`, `Costed.findC`, `Costed.filterC`, `Costed.tab`) costs one operation
for each element visited besides the work done on it; a finite set stored as a membership array
is updated at one operation for each element added or removed (`Costed.union`, `Costed.sdiff`)
and tested by a scan of its elements (`Costed.mem`). Arrays, written as functions, are updated in
place (`Costed.patch`): an entry that keeps its value is not charged. An array filled by
`Costed.tab` is charged at the slots listed (the vertices, or the nodes); the arrays indexed by
blossoms are empty at step 1 and are not charged; the initial vertex weights take one operation
for each edge (`Costed.foldFilterC`). The operation count of a run is the count the code
produces: `(run E w vs r).cost`.

## Main statements

* `Edmonds.Blossom.Impl.run_isMaxWeight`: the matching computed has maximum weight.
* `Edmonds.Blossom.Impl.run_cost_le`: the computation takes at most `20000 n³` operations on `n`
  vertices.

The bound comes from a potential. The cost of each step is bounded from its code: a tree step
(grow, shrink, expand, adjust) costs at most `450 n (1 + u)` when `u` vertices become outer, an
augmentation or a new tree at most `450 n²` (`Edmonds.Blossom.Impl.cstepC_some`), and
`450 n (φ + o) + 900 n² (2 |U| + ρ)` pays for every step, with `φ`, `o`, `U`, `ρ` the quantities
of `FTQCLean.Binary.Matching.Blossom.Potential`.
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset Costed

variable {V : Type} [DecidableEq V] [Fintype V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ)
  (vs : List V)

/-- Step 6(a) or 6(b) at event `Δ₂`, found at the unlabelled vertex `v`, with its operation
count: a read of the outer end `u` of its least-slack edge; augment when no matched edge leaves
the node of `v` (a scan `findMateC`), grow the tree otherwise. -/
def stepGrowC (c : Conc V) (v : V) : Costed (Option (Conc V)) := do
  let o ← op (c.best2 v)
  o.elim (pure none) fun u => do
    let Y ← op (c.top v)
    let m ← findMateC vs c Y
    m.elim (some <$> augment2C vs c u v) fun c0 => do
      let od ← op (c.mate c0)
      od.elim (pure none) fun d => some <$> growC E w vs c u v c0 d

/-- Steps 6(c), 6(d) and the weight adjustment with their operation count: shrink at event `Δ₃`
(a scan `find3`), expand at event `Δ₄` (a scan `find4`), adjust otherwise. -/
def stepBlossomC (c : Conc V) : Costed (Option (Conc V)) := do
  let o3 ← findC (tight3C w c) vs
  o3.elim (do
      let o4 ← findC (test4C c) vs
      o4.elim (some <$> adjustC w vs c) fun v => do
        let B ← op (c.top v)
        some <$> expandC E w vs c B)
    fun a => do
      let t ← op (c.top a)
      let p ← op (c.best3 t)
      p.elim (pure none) fun p => some <$> shrinkC E w vs c p.1 p.2

/-- One step with an admissible tree with its operation count: augment at event `Δ₁` (a scan
`find1`), otherwise a scan `find2` and `stepGrowC` or `stepBlossomC`. -/
def stepTreeC (c : Conc V) : Costed (Option (Conc V)) := do
  let o1 ← findC (test1C c) vs
  o1.elim (do
      let o2 ← findC (tight2C w c) vs
      o2.elim (stepBlossomC E w vs c) (stepGrowC E w vs c))
    fun y => some <$> augment1C vs c y

/-- The test of the root: a read of its node and of its weight, two comparisons and their
conjunction. -/
def rootTestC (c : Conc V) : Costed Bool := do
  let t ← op (c.top c.r)
  let b1 ← op (decide (t ∈ c.O))
  let x ← op (c.x c.r)
  let b2 ← op (decide (0 < x))
  op (b1 && b2)

/-- One step of Algorithm 17.6 on the arrays with its operation count, or `none` when the
algorithm stops: the tree is not admissible and no unmatched vertex has positive weight (a scan
for a new root). -/
def cstepC (c : Conc V) : Costed (Option (Conc V)) := do
  let b ← rootTestC c
  bif b then stepTreeC E w vs c
  else do
    let o ← findC (testRootC c) vs
    o.elim (pure none) fun v => some <$> rerootC E w vs c v

/-- At most `f` steps from `c`. -/
def runC : ℕ → Conc V → Costed (Conc V)
  | 0, c => pure c
  | f + 1, c => do
    let o ← cstepC E w vs c
    o.elim (pure c) (runC f)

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

/-- The nodes at step 1: the single vertices. -/
def singleNodes : List (Finset V) := vs.map fun v => {v}

/-- The weight of a vertex at step 1 with its operation count: a pass over the edges for the
largest weight of an incident edge, and a division. -/
def initWeightC (v : V) : Costed ℚ := do
  let m ← foldFilterC E (v ∈ ·) max 0 w
  op (m / 2)

/-- `initC` with its operation count: the partner array, the vertex weights (a pass over the
edges for each vertex), the nodes (the single vertices, one write each), the stacks, the parent
edges, and the least-slack arrays (the array indexed by node and vertex has a column of `n`
entries for each vertex). There are no blossoms yet: the arrays indexed by blossoms are empty. -/
def initCC (r : V) : Costed (Conc V) := do
  let mate ← tab vs fun _ => op (none : Option V)
  let x ← tab vs (initWeightC E w)
  let S ← foldlC (fun S v => Costed.union S {{v}}) vs ∅
  let stk ← tab vs fun _ => op ([] : List (Finset V))
  let par ← tab (singleNodes vs) fun _ => op (r, r)
  let b2 ← tab vs fun _ => op (none : Option V)
  let cols ← tab vs fun _ => tab (singleNodes vs) fun _ => op (none : Option V)
  let b3 ← tab (singleNodes vs) fun _ => op (none : Option (V × V))
  pure
    { mate := mate, x := x, Ω := ∅, z := fun _ => 0,
      cyc := fun _ => ⟨0, fun _ => ∅, fun _ => r, fun _ => r⟩, S := S, r := r, O := ∅, I := ∅,
      stk := stk, par := par, best2 := b2, row := fun X v => cols v X, best3 := b3 }

/-- **Edmonds' algorithm** (Algorithm 17.6) from step 1 with root `r`, with enough iterations:
the final arrays, with the number of operations performed. -/
def run (r : V) : Costed (Conc V) := do
  let c ← initCC E w vs r
  runC E w vs (12 * vs.length ^ 2 + 16 * vs.length + 4) c

section Spec

variable {E w vs}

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
/-- The conclusion for one step from `c` to `c'` that performs `k` operations: the invariants
are kept, the step is one of Algorithm 17.6, and either `u` vertices become outer and
`k ≤ K n (1 + u)`, or `k ≤ K n²` and the tree is abandoned or started. -/
def StepOK (K : ℕ) (c c' : Conc V) (k : ℕ) : Prop :=
  Rel E w c' ∧ Step E w c.abs c'.abs ∧
    ((∃ u, k ≤ K * (vs.length + vs.length * u) ∧ outN c'.abs + u = outN c.abs) ∨
      (k ≤ K * (vs.length * vs.length) ∧ ¬ (Valid c.abs ∧ Valid c'.abs)))

/-- A step that performs at most `J n` operations more, with a larger constant. -/
theorem StepOK.mono {K K' J : ℕ} {c c' : Conc V} {k k' : ℕ} (hn : 1 ≤ vs.length)
    (h : StepOK E w vs K c c' k) (hk : k' ≤ k + J * vs.length) (hK : K + J ≤ K') :
    StepOK E w vs K' c c' k' := by
  obtain ⟨h1, h2, ⟨u, hku, hu⟩ | ⟨hkn, hv⟩⟩ := h
  · refine ⟨h1, h2, Or.inl ⟨u, ?_, hu⟩⟩
    have e1 : J * vs.length ≤ J * (vs.length + vs.length * u) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have e2 : (K + J) * (vs.length + vs.length * u) ≤ K' * (vs.length + vs.length * u) :=
      Nat.mul_le_mul_right _ hK
    rw [Nat.add_mul] at e2
    omega
  · refine ⟨h1, h2, Or.inr ⟨?_, hv⟩⟩
    have e1 : J * vs.length ≤ J * (vs.length * vs.length) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    have e2 : (K + J) * (vs.length * vs.length) ≤ K' * (vs.length * vs.length) :=
      Nat.mul_le_mul_right _ hK
    rw [Nat.add_mul] at e2
    omega

theorem stepGrowC_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {v : V}
    (hv2 : tight2 w c v = true) {c' : Conc V} (h : (stepGrowC E w vs c v).val = some c') :
    StepOK E w vs 210 c c' (stepGrowC E w vs c v).cost := by
  have hn : 1 ≤ vs.length := List.length_pos_of_mem (hvs c.r)
  have hO : c.O.Nonempty := ⟨_, hr⟩
  have hOc := hR.card_O_le hvs
  simp only [tight2, Bool.and_eq_true, decide_eq_true_eq] at hv2
  obtain ⟨⟨hvO, hvI⟩, hany⟩ := hv2
  have e1 := findMateC_cost_le vs c (c.top v)
  simp only [stepGrowC, bind_val, bind_cost, op_val, op_cost] at h ⊢
  cases hb : c.best2 v with
  | none => simp [hb] at h
  | some u =>
    rw [hb] at hany h
    simp only [Option.any_some, decide_eq_true_eq] at hany
    simp only [Option.elim_some, bind_val, bind_cost, op_val, op_cost] at h ⊢
    rw [findMateC_val] at h ⊢
    cases hm : findMate vs c (c.top v) with
    | none =>
      rw [hm] at h
      simp only [Option.elim_none, Costed.map_val, Costed.map_cost, Option.some.injEq] at h ⊢
      rw [augment2C_val vs hvs] at h
      subst h
      obtain ⟨-, huO⟩ := ((hR.slack hO).best2 v hvO).mem hb
      obtain ⟨h1, h2⟩ := augment2_spec hE hvs hR hr hxr hvO hvI hb hany hm
      have e2 := augment2C_cost_le vs hvs hR huO hvO hvI
      refine ⟨h1, h2, Or.inr ⟨?_, fun hv => not_valid_of_O rfl hv.2⟩⟩
      have f1 : vs.length ≤ vs.length * vs.length := Nat.le_mul_self _
      omega
    | some c0 =>
      have hc0 := List.find?_some hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
      rw [hm] at h
      simp only [Option.elim_some, bind_val, bind_cost, op_val, op_cost] at h ⊢
      cases hd : c.mate c0 with
      | none => simp [hd] at h
      | some d =>
        rw [hd] at h hc0
        simp only [Option.any_some, decide_eq_true_eq] at hc0
        simp only [Option.elim_some, Costed.map_val, Costed.map_cost, Option.some.injEq] at h ⊢
        rw [growC_val (top_notMem_O_of_mate hR hvI hc0.1 hd hc0.2)] at h
        subst h
        obtain ⟨h1, h2, h3⟩ := grow_spec hE hvs hnd hR hr hxr hvO hvI hb hany hc0.1 hd hc0.2
        have e2 := growC_cost_le (E := E) (w := w) (c := c) (u := u) (v := v) (c0 := c0)
          (d := d) (vs := vs) rfl hn hOc
        refine ⟨h1, h2, Or.inl ⟨_, ?_, h3⟩⟩
        have := Nat.zero_le (vs.length * (growU vs c d).length)
        linarith

theorem stepBlossomC_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) (h1 : ¬ Ev1 c.abs)
    (h2 : ¬ Ev2 E w c.abs) {c' : Conc V} (h : (stepBlossomC E w vs c).val = some c') :
    StepOK E w vs 420 c c' (stepBlossomC E w vs c).cost := by
  have hn : 1 ≤ vs.length := List.length_pos_of_mem (hvs c.r)
  have hO : c.O.Nonempty := ⟨_, hr⟩
  have e3 := findC_cost_le (tight3C w c) (l := vs) (k := 9) fun a _ => tight3C_cost_le w c a
  simp only [stepBlossomC, bind_val, bind_cost, find3_eq] at h ⊢
  cases h3 : find3 w vs c with
  | some a =>
    have ha := List.find?_some h3
    simp only [tight3, Bool.and_eq_true, decide_eq_true_eq] at ha
    rw [h3] at h
    simp only [Option.elim_some, bind_val, bind_cost, op_val, op_cost] at h ⊢
    cases hp : c.best3 (c.top a) with
    | none => simp [hp] at h
    | some p =>
      rw [hp] at h ha
      simp only [Option.any_some, decide_eq_true_eq] at ha
      simp only [Option.elim_some, Costed.map_val, Costed.map_cost, Option.some.injEq] at h ⊢
      obtain ⟨-, hp1, -, -⟩ := ((hR.slack hO).best3 _ ha.1).mem hp
      have hb3 : c.best3 (c.top p.1) = some (p.1, p.2) := by rw [hp1, hp]
      have hX : c.top p.1 ∈ c.O := by rw [hp1]; exact ha.1
      obtain ⟨rk, hT⟩ := hR.tree hO
      obtain ⟨hd, -, -⟩ := shrink_cycle hvs hnd hR hr hxr hT hX hb3 ha.2
      have hB : cycSet (shrinkCyc c vs.length p.1 p.2) ∉ c.O := fun hB =>
        hd.notMem_S hR.inv (hR.inv.O_sub hB)
      rw [shrinkC_val E w vs hB] at h
      subst h
      obtain ⟨h1, h2, h3, -⟩ := shrink_spec hE hvs hnd hR hr hxr hX hb3 ha.2
      have e := shrinkC_cost_le E w vs hvs hnd hR hr hxr hX hb3 ha.2
      refine ⟨h1, h2, Or.inl ⟨_, ?_, h3⟩⟩
      have := Nat.zero_le (vs.length * (shrinkU vs c (shrinkCyc c vs.length p.1 p.2)).length)
      linarith
  | none =>
    have h3' := no_ev3 hvs hR hO h3
    rw [h3] at h
    have e4 := findC_cost_le (test4C c) (l := vs) (k := 6) fun v _ => (test4C_cost c v).le
    simp only [Option.elim_none, bind_val, bind_cost, find4_eq] at h ⊢
    cases h4 : find4 vs c with
    | some v =>
      have hv := List.find?_some h4
      simp only [decide_eq_true_eq] at hv
      rw [h4] at h
      simp only [Option.elim_some, bind_val, bind_cost, op_val, op_cost, Costed.map_val,
        Costed.map_cost, Option.some.injEq] at h ⊢
      rw [expandC_val] at h
      subst h
      obtain ⟨h1, h2, h3, -⟩ := expand_spec hE hvs hnd hR hr hxr hv.2.1 hv.1 hv.2.2
      have e := expandC_cost_le hE hvs hnd hR hr hxr hv.2.1 hv.1 hv.2.2
      refine ⟨h1, h2, Or.inl ⟨_, ?_, h3⟩⟩
      have := Nat.zero_le (vs.length * (expandU vs c (c.top v)).length)
      linarith
    | none =>
      rw [h4] at h
      simp only [Option.elim_none, Costed.map_val, Costed.map_cost, Option.some.injEq] at h ⊢
      rw [adjustC_val] at h
      subst h
      obtain ⟨hR', hs⟩ := adjust_spec hE hvs hR hr hxr h1 h2 h3' (no_ev4 hvs hR h4)
      have e := adjustC_cost_le w vs hvs hR
      refine ⟨hR', hs, ?_⟩
      by_cases hv : Valid (adjust w vs c).abs
      · exact Or.inl ⟨0, by omega, rfl⟩
      · refine Or.inr ⟨?_, fun h => hv h.2⟩
        have f1 : vs.length ≤ vs.length * vs.length := Nat.le_mul_self _
        omega

theorem stepTreeC_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {c' : Conc V}
    (h : (stepTreeC E w vs c).val = some c') :
    StepOK E w vs 440 c c' (stepTreeC E w vs c).cost := by
  have hn : 1 ≤ vs.length := List.length_pos_of_mem (hvs c.r)
  have hO : c.O.Nonempty := ⟨_, hr⟩
  have e1 := findC_cost_le (test1C c) (l := vs) (k := 6) fun v _ => (test1C_cost c v).le
  simp only [stepTreeC, bind_val, bind_cost, find1_eq] at h ⊢
  cases h1 : find1 vs c with
  | some y =>
    have hy : c.top y ∈ c.O := by
      have := List.find?_some h1
      simp only [decide_eq_true_eq] at this
      exact this.1
    rw [h1] at h
    simp only [Option.elim_some, Costed.map_val, Costed.map_cost, Option.some.injEq] at h ⊢
    rw [augment1C_val vs hvs] at h
    subst h
    obtain ⟨hR', hs⟩ := augment1_spec hE hvs hR hr hxr h1
    have e2 := augment1C_cost_le vs hvs hR hy
    refine ⟨hR', hs, Or.inr ⟨?_, fun hv => not_valid_of_O rfl hv.2⟩⟩
    have f1 : vs.length ≤ vs.length * vs.length := Nat.le_mul_self _
    omega
  | none =>
    have e2 := findC_cost_le (tight2C w c) (l := vs) (k := 10) fun v _ => tight2C_cost_le w c v
    rw [h1] at h
    simp only [Option.elim_none, bind_val, bind_cost, find2_eq] at h ⊢
    cases h2 : find2 w vs c with
    | some v =>
      rw [h2] at h
      simp only [Option.elim_some] at h ⊢
      exact StepOK.mono hn (stepGrowC_spec hE hvs hnd hR hr hxr (List.find?_some h2) h)
        (J := 18) (by omega) (by norm_num)
    | none =>
      rw [h2] at h
      simp only [Option.elim_none] at h ⊢
      exact StepOK.mono hn (stepBlossomC_spec hE hvs hnd hR hr hxr (no_ev1 hvs hR h1)
        (no_ev2 hvs hR hO h2) h) (J := 18) (by omega) (by norm_num)

omit [Fintype V] in
theorem stepTreeC_ne_none (c : Conc V) : (stepTreeC E w vs c).val ≠ none := by
  simp only [stepTreeC, bind_val, find1_eq]
  cases h1 : find1 vs c with
  | some y => simp
  | none =>
    simp only [Option.elim_none, bind_val, find2_eq]
    cases h2 : find2 w vs c with
    | some v =>
      have h := List.find?_some h2
      simp only [tight2, Bool.and_eq_true] at h
      obtain ⟨u, hu, -⟩ := (Option.any_eq_true _ _).mp h.2
      simp only [Option.elim_some, stepGrowC, bind_val, op_val, hu, findMateC_val]
      cases hm : findMate vs c (c.top v) with
      | none => simp
      | some c0 =>
        have h' := List.find?_some hm
        simp only [Bool.and_eq_true] at h'
        obtain ⟨d, hd, -⟩ := (Option.any_eq_true _ _).mp h'.2
        simp [hd]
    | none =>
      simp only [Option.elim_none, stepBlossomC, bind_val, find3_eq]
      cases h3 : find3 w vs c with
      | some a =>
        have h := List.find?_some h3
        simp only [tight3, Bool.and_eq_true] at h
        obtain ⟨p, hp, -⟩ := (Option.any_eq_true _ _).mp h.2
        simp [hp]
      | none =>
        simp only [Option.elim_none, bind_val, find4_eq]
        cases find4 vs c <;> simp

omit [Fintype V] in
theorem rootTestC_val (c : Conc V) :
    (rootTestC c).val = (decide (c.top c.r ∈ c.O) && decide (0 < c.x c.r)) :=
  rfl

omit [Fintype V] in
theorem rootTestC_cost (c : Conc V) : (rootTestC c).cost = 5 :=
  rfl

omit [Fintype V] in
theorem rootTestC_true {c : Conc V} (hv : c.top c.r ∈ c.O ∧ 0 < c.x c.r) :
    (rootTestC c).val = true := by
  rw [rootTestC_val]
  simp [hv.1, hv.2]

omit [Fintype V] in
theorem rootTestC_false {c : Conc V} (hv : ¬ (c.top c.r ∈ c.O ∧ 0 < c.x c.r)) :
    (rootTestC c).val = false := by
  rw [rootTestC_val]
  by_cases h1 : c.top c.r ∈ c.O
  · have h2 : ¬ 0 < c.x c.r := fun h2 => hv ⟨h1, h2⟩
    simp [h1, h2]
  · simp [h1]

/-- **The cost of one step, from its code**: a step of `cstepC` that does not stop performs at
most `450 n (1 + u)` operations when `u` vertices become outer, and at most `450 n²` when it
augments or starts a new tree. -/
theorem cstepC_some (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) {c' : Conc V} (h : (cstepC E w vs c).val = some c') :
    StepOK E w vs 450 c c' (cstepC E w vs c).cost := by
  have hn : 1 ≤ vs.length := List.length_pos_of_mem (hvs c.r)
  by_cases hv : c.top c.r ∈ c.O ∧ 0 < c.x c.r
  · simp only [cstepC, bind_val, bind_cost, rootTestC_true hv, rootTestC_cost, Bool.cond_true]
      at h ⊢
    exact StepOK.mono hn (stepTreeC_spec hE hvs hnd hR hv.1 hv.2 h) (J := 5) (by omega)
      (by norm_num)
  · simp only [cstepC, bind_val, bind_cost, rootTestC_false hv, rootTestC_cost, Bool.cond_false,
      findRoot_eq] at h ⊢
    cases hf : findRoot vs c with
    | none => simp [hf] at h
    | some v =>
      rw [hf] at h
      simp only [Option.elim_some, Costed.map_val, Costed.map_cost, Option.some.injEq] at h ⊢
      rw [rerootC_val] at h
      subst h
      have hval : ¬ Valid c.abs := fun h' => hv ⟨hR.mem_Overt.mp h'.1, h'.2⟩
      obtain ⟨hR', hs, -⟩ := reroot_spec hE hvs hR hval hf
      have e1 := findC_cost_le (testRootC c) (l := vs) (k := 5) fun v _ => (testRootC_cost c v).le
      have e2 := rerootC_cost_le E w vs hvs hR v
      refine ⟨hR', hs, Or.inr ⟨?_, fun h => hval h.1⟩⟩
      have f1 : vs.length ≤ vs.length * vs.length := Nat.le_mul_self _
      omega

theorem cstepC_none (hE : Loopless E) (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c)
    (h : (cstepC E w vs c).val = none) :
    IsMaxWeight E w c.abs.M ∧ (cstepC E w vs c).cost ≤ 6 * vs.length + 5 := by
  by_cases hv : c.top c.r ∈ c.O ∧ 0 < c.x c.r
  · simp only [cstepC, bind_val, rootTestC_true hv, Bool.cond_true] at h
    exact absurd h (stepTreeC_ne_none c)
  · simp only [cstepC, bind_val, bind_cost, rootTestC_false hv, rootTestC_cost, Bool.cond_false,
      findRoot_eq] at h ⊢
    cases hf : findRoot vs c with
    | some v =>
      rw [hf] at h
      simp at h
    | none =>
      have e1 := findC_cost_le (testRootC c) (l := vs) (k := 5) fun v _ => (testRootC_cost c v).le
      simp only [Option.elim_none, pure_cost]
      exact ⟨isMaxWeight_of_findRoot hE hvs hR hf, by omega⟩

variable (E w vs) in
/-- The potential that pays for the operations: `450 n (φ + o) + 900 n² (2 |U| + ρ)`. -/
noncomputable def pot (σ : State V) : ℕ :=
  450 * (vs.length * phi E w σ) + 450 * (vs.length * outN σ) +
    900 * (vs.length * vs.length * rank2 σ)

theorem pay (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c c' : Conc V} {k : ℕ}
    (hR : Rel E w c) (h : StepOK E w vs 450 c c' k) :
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
        (runC E w vs f c).cost ≤ pot E w vs c.abs + (6 * vs.length + 5) := by
  intro f
  induction f with
  | zero => intro c _ h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro c hR hf
    simp only [runC, bind_val, bind_cost]
    cases hc : (cstepC E w vs c).val with
    | none =>
      obtain ⟨hmax, hk⟩ := cstepC_none hE hvs hR hc
      simp only [Option.elim_none, pure_val, pure_cost]
      exact ⟨hmax, by omega⟩
    | some c' =>
      have hok := cstepC_some hE hvs hnd hR hc
      obtain ⟨hpay, hlt⟩ := pay hE hvs hnd hR hok
      obtain ⟨hmax, hcost⟩ := ih c' hok.1 (by omega)
      simp only [Option.elim_some]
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

theorem initCC_val (hvs : ∀ v, v ∈ vs) (r : V) : (initCC E w vs r).val = initC E w r := by
  have hS : (foldlC (fun S v => Costed.union S {{v}}) vs (∅ : Finset (Finset V))).val =
      univ.image singleton := by
    simp only [foldlC_val, Costed.union_val]
    rw [Costed.foldl_union_eq, empty_union]
    ext X
    simp only [mem_biUnion, List.mem_toFinset, mem_singleton, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨v, _, hv⟩ => ⟨v, hv.symm⟩, fun ⟨v, hv⟩ => ⟨v, hvs v, hv.symm⟩⟩
  simp only [initCC, bind_val, tab_val, op_val, hS, pure_val]
  rfl

omit [Fintype V] in
theorem initCC_cost_le (r : V) :
    (initCC E w vs r).cost ≤
      2 * (vs.length * vs.length) + vs.length * E.card + 15 * vs.length := by
  have e1 := tab_cost_le vs (fun _ => op (none : Option V)) (k := 1) fun _ _ => le_refl 1
  have e2 := tab_cost_le vs (initWeightC E w) (k := E.card + 1) fun _ _ => le_refl _
  have e3 := foldlC_cost_le (fun (S : Finset (Finset V)) v => Costed.union S {{v}}) (l := vs)
    (k := 1) (fun _ _ _ => by simp) ∅
  have e4 := tab_cost_le vs (fun _ => op ([] : List (Finset V))) (k := 1) fun _ _ => le_refl 1
  have e5 := tab_cost_le (singleNodes vs) (fun _ => op (r, r)) (k := 1) fun _ _ => le_refl 1
  have e6 := tab_cost_le vs (fun _ => tab (singleNodes vs) fun _ => op (none : Option V))
    (k := vs.length * 2) fun _ _ => by
      simpa [singleNodes] using tab_cost_le (singleNodes vs) (fun _ => op (none : Option V))
        (k := 1) fun _ _ => le_refl 1
  have e7 := tab_cost_le (singleNodes vs) (fun _ => op (none : Option (V × V))) (k := 1)
    fun _ _ => le_refl 1
  have hl : (singleNodes vs).length = vs.length := by simp [singleNodes]
  rw [hl] at e5 e7
  simp only [initCC, bind_cost, pure_cost]
  linarith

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

/-- `runC` preserves the implementation invariant `Rel`. -/
theorem runC_rel (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) :
    ∀ f (c : Conc V), Rel E w c → Rel E w (runC E w vs f c).val := by
  intro f
  induction f with
  | zero => intro c hR; exact hR
  | succ f ih =>
    intro c hR
    simp only [runC, bind_val]
    cases hc : (cstepC E w vs c).val with
    | none => simpa using hR
    | some c' => exact ih c' (cstepC_some hE hvs hnd hR hc).1

/-- The final concrete state of `run` satisfies `Rel` (in particular `mate` is symmetric). -/
theorem run_rel (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) (r : V) :
    Rel E w (run E w vs r).val := by
  simp only [run, bind_val, initCC_val hvs]
  exact runC_rel hE hvs hnd _ _ (rel_initC hE r)

/-- **Edmonds' algorithm returns a maximum-weight matching** (Algorithm 17.6, Gottesman
L16911–16912): for every loopless graph `E` with rational weights `w` on vertices listed by `vs`
without repetition, and every root `r`, the matching computed by `run` has maximum weight. -/
theorem run_isMaxWeight (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) (r : V) :
    IsMaxWeight E w (run E w vs r).val.abs.M := by
  have hlen := length_eq_card hvs hnd
  have hR := rel_initC (w := w) hE r
  have hphi := phi_le hE hR.inv
  simp only [run, bind_val, initCC_val hvs]
  exact (runC_spec hE hvs hnd (12 * vs.length ^ 2 + 16 * vs.length + 4) _ hR
    (by rw [hlen]; omega)).1

/-- **Edmonds' algorithm takes `O(n³)` elementary operations** (Gottesman L16911–16912): the
operation count that `run` produces under the cost model of this file is at most `20000 n³` on
`n` vertices. -/
theorem run_cost_le (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) (r : V) :
    (run E w vs r).cost ≤ 20000 * Fintype.card V ^ 3 := by
  have hlen := length_eq_card hvs hnd
  have hR := rel_initC (w := w) hE r
  have hphi := phi_le hE hR.inv
  have hout := outN_le_card (initC E w r).abs
  have hrk := rank2_le (initC E w r).abs
  have hcost := (runC_spec hE hvs hnd (12 * vs.length ^ 2 + 16 * vs.length + 4) _ hR
    (by rw [hlen]; omega)).2
  have hinit := initCC_cost_le (E := E) (w := w) (vs := vs) r
  have hEc := card_edges_le E
  simp only [run, bind_cost, initCC_val hvs]
  unfold pot at hcost
  rw [hlen] at hcost hinit ⊢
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
  have e5 : n ^ 3 = n * n * n := by ring
  omega

end Spec

end Impl

end Blossom

end Edmonds
