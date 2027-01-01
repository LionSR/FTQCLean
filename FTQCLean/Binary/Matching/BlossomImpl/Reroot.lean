/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BlossomImpl.Outer

/-!
# Edmonds' algorithm with explicit data structures: a new tree

Step 2 of Gottesman's Algorithm 17.6 (*Surviving as a Quantum Computer in a Classical World*,
2026 draft, §17.2.2): when the tree is no longer admissible, a new tree is started at an
unmatched vertex of positive weight, found by a scan of the vertices
(`Edmonds.Blossom.Impl.findRoot`). `Edmonds.Blossom.Impl.reroot` clears the labels and the slack
arrays and fills them for the node of the new root, which is the only outer node.
`Edmonds.Blossom.Impl.reroot_spec` proves that this is the step `Edmonds.Blossom.Step.reroot` and
keeps the invariants. When the scan finds no such vertex, every unmatched vertex has weight `0`
and the matching has maximum weight (`Edmonds.Blossom.Impl.isMaxWeight_of_findRoot`).
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (vs : List V)

/-- A scan for an unmatched vertex of positive weight. -/
def findRoot (c : Conc V) : Option V := vs.find? fun v => c.mate v = none ∧ 0 < c.x v

/-- The state without labels and with empty slack arrays. -/
def clearTree (c : Conc V) : Conc V :=
  { c with
    O := ∅
    I := ∅
    best2 := fun _ => none
    row := fun _ _ => none
    best3 := fun _ => none }

/-- A new tree rooted at `v` (step 2). -/
def reroot (c : Conc V) (v : V) : Conc V :=
  addOuter E w (clearTree c) { clearTree c with r := v, O := {c.top v} } vs
    (vs.filter fun u => c.top u = c.top v) fun _ _ => none

section Spec

variable {E w vs} [Fintype V]

set_option linter.longDeclaration false in
/-- **A new tree.** On a state with the invariants whose tree is not admissible, an unmatched
vertex `v` of positive weight found by the scan, the arrays after `reroot` represent the step
`Edmonds.Blossom.Step.reroot`, keep the invariants, and make the root admissible. -/
theorem reroot_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c)
    (hv : ¬ Valid c.abs) {v : V} (hfind : findRoot vs c = some v) :
    Rel E w (reroot E w vs c v) ∧ Step E w c.abs (reroot E w vs c v).abs ∧
      (reroot E w vs c v).top (reroot E w vs c v).r ∈ (reroot E w vs c v).O ∧
      0 < (reroot E w vs c v).x (reroot E w vs c v).r := by
  have hv' : c.mate v = none ∧ 0 < c.x v := by
    have := List.find?_some hfind; simpa using this
  have hcov : v ∉ cover c.abs.M := fun h => hR.mem_cover_iff.mp h hv'.1
  have hstep : Step E w c.abs (reroot E w vs c v).abs :=
    Step.reroot hv v hcov hv'.2 (c.top v) (hR.top_mem_S v) (hR.mem_top v)
  have hinv := hstep.inv hE hR.inv
  set c1 : Conc V := { clearTree c with r := v, O := {c.top v} } with hc1
  have hU : ∀ u, u ∈ vs.filter (fun u => c.top u = c.top v) ↔ c.top u = c.top v := by
    intro u; simp [hvs]
  have hS0 : SlackOK E w (clearTree c) := by
    refine ⟨fun u _ a ha => ?_, fun X hX => ?_, fun X hX => ?_⟩
    · exact (notMem_empty _ ha.2).elim
    · exact (notMem_empty _ hX).elim
    · exact (notMem_empty _ hX).elim
  have hslack : SlackOK E w (reroot E w vs c v) := by
    refine slackOK_addOuter hvs rfl (fun u => ?_) (fun u _ h => notMem_empty _ h)
      (fun X hX => (notMem_empty _ hX).elim) ?_ hS0
    · change c.top u ∈ ({c.top v} : Finset _) ↔ c.top u ∈ (∅ : Finset _) ∨ _
      rw [mem_singleton, hU]; simp
    · intro X hX _ u hu hu1 hu2
      change c.top u ∈ ({c.top v} : Finset _) at hu1
      change X ∈ ({c.top v} : Finset _) at hX
      rw [mem_singleton] at hu1 hX
      exact absurd (hu1.trans hX.symm) hu2
  refine ⟨⟨hinv, hR.mate_symm, ⟨hR.stack.mem, hR.stack.chain⟩, fun _ => ⟨fun _ => 0, ?_⟩,
    fun _ => hslack⟩, hstep, mem_singleton_self _, hv'.2⟩
  refine ⟨mem_singleton_self _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro X hX hXr
       change X ∈ ({c.top v} : Finset _) ∨ X ∈ (∅ : Finset _) at hX
       rcases hX with hX | hX
       · exact absurd (mem_singleton.mp hX) hXr
       · exact (notMem_empty _ hX).elim)
    | (intro X hX hXr
       change X ∈ ({c.top v} : Finset _) at hX
       exact absurd (mem_singleton.mp hX) hXr)
    | (intro X hX
       change X ∈ (∅ : Finset _) at hX
       exact (notMem_empty _ hX).elim)

/-- **Correctness at the end.** On a state with the invariants in which no unmatched vertex has
positive weight, the matching has maximum weight. -/
theorem isMaxWeight_of_findRoot (hE : Loopless E) (hvs : ∀ v, v ∈ vs) {c : Conc V}
    (hR : Rel E w c) (hfind : findRoot vs c = none) : IsMaxWeight E w c.abs.M := by
  have hzero : ∀ u, u ∉ cover c.abs.M → c.abs.x u = 0 := by
    intro u hu
    have hm : c.mate u = none := by
      by_contra h; exact hu (hR.mem_cover_iff.mpr h)
    have := List.find?_eq_none.mp hfind u (hvs u)
    have hx : ¬ 0 < c.x u := fun h => this (decide_eq_true ⟨hm, h⟩)
    exact le_antisymm (not_lt.mp hx) (hR.inv.x_nonneg u)
  exact isMaxWeight_of_slack hE hR.inv.matching hR.inv.feasible_dual
    ⟨hR.inv.tight, hzero, fun _ hB _ => hR.inv.card_inside hE hB⟩

end Spec

/-! ### A new tree with its operation count -/

section Costed

open Costed

/-- The test of `findRoot` at a vertex. -/
def testRootC (c : Conc V) (v : V) : Costed Bool := do
  let m ← op (c.mate v)
  let x ← op (c.x v)
  let b1 ← op (decide (m = none))
  let b2 ← op (decide (0 < x))
  op (b1 && b2)

omit [DecidableEq V] in
theorem findRoot_eq (c : Conc V) : (findC (testRootC c) vs).val = findRoot vs c := by
  simp only [findC_val, findRoot]
  congr 1

omit [DecidableEq V] in
theorem testRootC_cost (c : Conc V) (v : V) : (testRootC c v).cost = 5 := by
  simp [testRootC]

/-- `clearTree` with its operation count: the labels of the old tree are erased, and the slack
arrays are written afresh (the array indexed by node and vertex has a column of `n` entries for
each vertex). -/
def clearTreeC (c : Conc V) : Costed (Conc V) := do
  let O' ← sdiff c.O c.O
  let I' ← sdiff c.I c.I
  let b2 ← tab vs fun _ => op (none : Option V)
  let cols ← tab vs fun _ => tab (vs.map c.top) fun _ => op (none : Option V)
  let b3 ← tab (vs.map c.top) fun _ => op (none : Option (V × V))
  pure { c with O := O', I := I', best2 := b2, row := fun X v => cols v X, best3 := b3 }

/-- `reroot` with its operation count. -/
def rerootC (c : Conc V) (v : V) : Costed (Conc V) := do
  let c0 ← clearTreeC vs c
  let t ← op (c.top v)
  let O' ← op ({t} : Finset (Finset V))
  let Ul ← filterC (nodeTestC c t) vs
  addOuterC E w c0 { c0 with r := v, O := O' } vs Ul {t} fun _ _ => op none

theorem clearTreeC_val (c : Conc V) : (clearTreeC vs c).val = clearTree c := by
  simp [clearTreeC, clearTree]

theorem rerootC_val (c : Conc V) (v : V) : (rerootC E w vs c v).val = reroot E w vs c v := by
  simp only [rerootC, bind_val, op_val, clearTreeC_val, filterC_val]
  rw [addOuterC_val (base := fun _ _ => none) _ fun _ _ => rfl]
  · rfl
  · simp [clearTree]

theorem rerootC_cost_le [Fintype V] (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) (v : V) :
    (rerootC E w vs c v).cost ≤ 400 * (vs.length * vs.length) := by
  have hn1 : 1 ≤ vs.length := List.length_pos_of_mem (hvs v)
  have hO := hR.card_O_le hvs
  have hI : c.I.card ≤ vs.length :=
    (card_le_card hR.inv.I_sub).trans (hR.inv.card_S_le.trans (card_le_length hvs))
  have e1 := tab_cost_le vs (fun _ => op (none : Option V)) (k := 1) fun _ _ => le_refl 1
  have e2 := tab_cost_le vs (fun _ => tab (vs.map c.top) fun _ => op (none : Option V))
    (k := vs.length * 2) fun _ _ => by
      have := tab_cost_le (vs.map c.top) (fun _ => op (none : Option V)) (k := 1)
        fun _ _ => le_refl 1
      simpa using this
  have e3 := tab_cost_le (vs.map c.top) (fun _ => op (none : Option (V × V))) (k := 1)
    fun _ _ => le_refl 1
  have e4 := filterC_cost_le (nodeTestC c (c.top v)) (l := vs) (k := 2) fun a _ =>
    (nodeTestC_cost (c := c) (c.top v) a).le
  have e5 := addOuterC_cost_le (E := E) (w := w) (c := (clearTreeC vs c).val)
    (c1 := { (clearTreeC vs c).val with r := v, O := {c.top v} }) (vs := vs)
    (Ul := (filterC (nodeTestC c (c.top v)) vs).val) (N := {c.top v})
    (baseC := fun _ _ => op none) (u := vs.length) (k := 1) (kb := 1) rfl
    (by simpa using List.length_filter_le _ vs) (by simp [clearTreeC_val, clearTree])
    (by simp) fun _ _ => le_refl 1
  simp only [List.length_map] at e2 e3
  simp only [rerootC, clearTreeC, bind_cost, op_cost, sdiff_cost, pure_cost, op_val] at e5 ⊢
  have f1 : vs.length ≤ vs.length * vs.length := Nat.le_mul_self _
  linarith

end Costed

end Impl

end Blossom

end Edmonds
