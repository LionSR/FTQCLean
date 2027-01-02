/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.PeelingML
import FTQCLean.ForMathlib.Computability.Costed

/-!
# Linear-time breadth-first spanning forest and peeling erasure decoder

This file implements **Algorithms 1 and 2 of Delfosse–Zémor** (arXiv:1703.01517v1) as a **100%
computable**, **linear-time** `Costed` RAM algorithm on any finite graph `(V, E, ends)` with open
boundary vertices `O : V → Prop` (`[DecidablePred O]`):

1. **Adjacency list construction** (`buildAdjC`): builds the erased-edge adjacency list
   `adj : V → List (E × V)` in one pass over `eList`, skipping self-loops (`≤ 5 |E|` operations).
2. **Breadth-first spanning relative forest** (`bfsForestC`, Algorithms 1 and 2, step 1):
   - *Phase 1 (open boundary seeds, Algorithm 2)*: marks every open vertex `v` (`O v`) as visited,
     enqueues all open vertices in a two-list banker's queue `(front, back)`, and drains the queue
     by breadth-first search.
   - *Phase 2 (interior components, Algorithm 1)*: scans `vList`; for every still-unvisited vertex
     `r`, marks `r` visited and runs breadth-first search from `r`.
   - Every tree edge discovered from `u` to a newly visited child `w` pushes `(e, w, u)` onto the
     reverse-discovery stack `stack`.
3. **Reverse-BFS peeling** (`peelStackC`, Algorithms 1 and 2, step 3): scans `stack` once from
   deepest child back to root. Because every `(e, w, u)` was discovered when `w` was unvisited and
   not open, no earlier tree edge meets `w`, so `(e, w)` is automatically a leaf of the remaining
   forest and `peelStackC` executes a valid `Peeling.Run` in `≤ 5 |V|` operations.

## Main results

* `Peeling.bfsForestC`: 100% computable breadth-first spanning relative forest seeded at open
  vertices (`O`).
* `Peeling.bfsForestC_spec`: `stackEdges (bfsForestC ...).val` is a relative forest (`IsForest`)
  that spans the erasure (`Spans`), satisfies `StackOrder`, and runs in `≤ 11 |V| + 15 |E|`
  elementary RAM operations.
* `Peeling.peelStackC_run`: peeling in reverse BFS order executes an explicit `Peeling.Run` in
  `≤ 5 |V|` operations.
* `Peeling.decodeLinearC`, `Peeling.decodeLinearC_spec`, `Peeling.decodeLinearC_isML`: **Theorems
  1 and 2 of Delfosse–Zémor** with explicit **linear running time** (`≤ 16 |V| + 15 |E|`
  operations) and maximum-likelihood optimality on every finite graph with open vertices.

Source: N. Delfosse and G. Zémor, *Linear-time maximum likelihood decoding of surface codes over
the quantum erasure channel*, arXiv:1703.01517v1 (Phys. Rev. Research 2, 033042 (2020)),
Algorithms 1 and 2, Theorems 1 and 2.
-/

open Finset

namespace Peeling

/-! ### Computable linear-time algorithm -/

section Computable

variable {V E : Type}

/-- One step of erased-edge adjacency list construction, skipping self-loops (`≤ 4` ops). -/
def buildAdjStepC (ends : E → V × V) (erased : E → Bool) [DecidableEq V]
    (adj : V → List (E × V)) (e : E) : Costed (V → List (E × V)) := do
  let b ← Costed.op (erased e)
  if b then
    let uv ← Costed.op (ends e)
    if uv.1 = uv.2 then
      pure adj
    else
      let adj1 ← Costed.op (fun x => if x = uv.1 then (e, uv.2) :: adj x else adj x)
      Costed.op (fun x => if x = uv.2 then (e, uv.1) :: adj1 x else adj1 x)
  else
    pure adj

/-- Build the erased-edge adjacency lists in one pass over `eList` (`≤ 5 * eList.length` ops). -/
def buildAdjC (ends : E → V × V) (erased : E → Bool) [DecidableEq V] (eList : List E) :
    Costed (V → List (E × V)) :=
  Costed.foldlC (buildAdjStepC ends erased) eList (fun _ => [])

/-- Costed list reversal `xs.reverse ++ acc` in exactly `xs.length` operations. -/
def revAppendC : List V → List V → Costed (List V)
  | [], acc => pure acc
  | x :: xs, acc => do
    let acc' ← Costed.op (x :: acc)
    revAppendC xs acc'

/-- Inspect one incident erased edge `(e, w)` from popped vertex `u` (`≤ 4` ops). -/
def scanAdjStepC [DecidableEq V] (u : V)
    (st : (V → Bool) × List V × List (E × V × V)) (ew : E × V) :
    Costed ((V → Bool) × List V × List (E × V × V)) := do
  let (seen, back, stack) := st
  let (e, w) := ew
  let sw ← Costed.op (seen w)
  if sw then
    pure (seen, back, stack)
  else
    let seen' ← Costed.op (fun x => if x = w then true else seen x)
    let back' ← Costed.op (w :: back)
    let stack' ← Costed.op ((e, w, u) :: stack)
    pure (seen', back', stack')

/-- Drain the two-list BFS queue `(front, back)`, popping at most `fuel` vertices. -/
def bfsDrainC [DecidableEq V] (adj : V → List (E × V)) :
    ℕ → (V → Bool) × List V × List V × List (E × V × V) →
      Costed ((V → Bool) × List V × List V × List (E × V × V))
  | 0, st => pure st
  | fuel + 1, (seen, front, back, stack) =>
    match front with
    | u :: rest => do
      let nbrs ← Costed.op (adj u)
      let (seen', back', stack') ← Costed.foldlC (scanAdjStepC u) nbrs (seen, back, stack)
      bfsDrainC adj fuel (seen', rest, back', stack')
    | [] =>
      match back with
      | [] => pure (seen, [], [], stack)
      | _ :: _ => do
        let rev ← revAppendC back []
        match rev with
        | [] => pure (seen, [], [], stack)
        | u :: rest => do
          let nbrs ← Costed.op (adj u)
          let (seen', back', stack') ← Costed.foldlC (scanAdjStepC u) nbrs (seen, [], stack)
          bfsDrainC adj fuel (seen', rest, back', stack')

/-- Phase 1 seed step: mark an open vertex `v` as visited and enqueue it (`≤ 4` ops). -/
def seedOpenStepC (O : V → Prop) [DecidablePred O] [DecidableEq V]
    (st : (V → Bool) × List V) (v : V) : Costed ((V → Bool) × List V) := do
  let (seen, back) := st
  let isO ← Costed.op (decide (O v))
  if isO then
    let sv ← Costed.op (seen v)
    if sv then
      pure (seen, back)
    else
      let seen' ← Costed.op (fun x => if x = v then true else seen x)
      let back' ← Costed.op (v :: back)
      pure (seen', back')
  else
    pure (seen, back)

/-- Phase 2 step: if `r` is not yet visited, grow a BFS tree from `r`. -/
def bfsPhase2StepC [DecidableEq V] (adj : V → List (E × V)) (fuel : ℕ)
    (st : (V → Bool) × List (E × V × V)) (r : V) :
    Costed ((V → Bool) × List (E × V × V)) := do
  let (seen, stack) := st
  let sr ← Costed.op (seen r)
  if sr then
    pure (seen, stack)
  else
    let seen' ← Costed.op (fun x => if x = r then true else seen x)
    let (seen'', _, _, stack') ← bfsDrainC adj fuel (seen', [r], [], stack)
    pure (seen'', stack')

/-- **Breadth-first spanning relative forest** (Algorithms 1 and 2, step 1 of Delfosse–Zémor):
seeds all open vertices `O` first, runs BFS to build trees rooted on `O`, then runs BFS from each
remaining unvisited vertex. Returns the forest edges as `(edge, child, parent)` triples in reverse
discovery order (ready for single-pass peeling). -/
def bfsForestC (ends : E → V × V) (O : V → Prop) [DecidablePred O] [DecidableEq V]
    (vList : List V) (eList : List E) (erased : E → Bool) : Costed (List (E × V × V)) := do
  let adj ← buildAdjC ends erased eList
  let (seen0, back0) ← Costed.foldlC (seedOpenStepC O) vList (fun _ => false, [])
  let (seen1, _, _, stack1) ← bfsDrainC adj vList.length (seen0, [], back0, [])
  let (_, stack2) ← Costed.foldlC (bfsPhase2StepC adj vList.length) vList (seen1, stack1)
  pure stack2

/-- One step of the reverse-BFS peeling loop for leaf edge `(e, w, u)` (`≤ 4` ops). -/
def peelStepC (O : V → Prop) [DecidablePred O] [DecidableEq V] [DecidableEq E]
    (st : (V → F2) × (E → F2)) (item : E × V × V) : Costed ((V → F2) × (E → F2)) := do
  let (σ, A) := st
  let (e, w, u) := item
  let sw ← Costed.op (σ w)
  if sw = 0 then
    pure (σ, A)
  else
    let A' ← Costed.op (fun f => if f = e then A f + sw else A f)
    let σ1 ← Costed.op (fun v => if v = w then 0 else σ v)
    let σ2 ←
      if O u then Costed.op σ1
      else Costed.op (fun v => if v = u then σ1 v + sw else σ1 v)
    pure (σ2, A')

/-- Peel a reverse-discovery BFS forest stack in one linear pass (`≤ 5 * stack.length` ops). -/
def peelStackC (O : V → Prop) [DecidablePred O] [DecidableEq V] [DecidableEq E]
    (stack : List (E × V × V)) (σ : V → F2) : Costed ((V → F2) × (E → F2)) :=
  Costed.foldlC (peelStepC O) stack (σ, 0)

/-- **End-to-end linear-time peeling erasure decoder** (Algorithms 1 and 2 of Delfosse–Zémor):
builds a breadth-first spanning relative forest seeded at `O` and peels it in reverse discovery
order, returning the final correction. -/
def decodeLinearC (ends : E → V × V) (O : V → Prop) [DecidablePred O] [DecidableEq V]
    [DecidableEq E] (vList : List V) (eList : List E) (erased : E → Bool)
    (σ : V → F2) : Costed (E → F2) := do
  let stack ← bfsForestC ends O vList eList erased
  let (_, A) ← peelStackC O stack σ
  pure A

end Computable

/-! ### Correctness and linear complexity proofs -/

section Proofs

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-- The edge set of a reverse-discovery BFS stack. -/
def stackEdges (stack : List (E × V × V)) : Finset E :=
  (stack.map Prod.fst).toFinset

omit [DecidableEq V] [Fintype V] [Fintype E] in
@[simp] theorem stackEdges_nil : stackEdges ([] : List (E × V × V)) = ∅ := rfl

omit [DecidableEq V] [Fintype V] [Fintype E] in
@[simp] theorem stackEdges_cons (x : E × V × V) (tail : List (E × V × V)) :
    stackEdges (x :: tail) = insert x.1 (stackEdges tail) := by
  simp [stackEdges]

/-- Two vertices `u` and `w` are the distinct endpoints of edge `e`. -/
def IsEdgeBetween (ends : E → V × V) (e : E) (u w : V) : Prop :=
  u ≠ w ∧ ((ends e).1 = u ∧ (ends e).2 = w ∨ (ends e).1 = w ∧ (ends e).2 = u)

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem IsEdgeBetween.symm {e : E} {u w : V} (h : IsEdgeBetween ends e u w) :
    IsEdgeBetween ends e w u :=
  ⟨h.1.symm, h.2.symm⟩

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem IsEdgeBetween.ne_ends {e : E} {u w : V} (h : IsEdgeBetween ends e u w) :
    (ends e).1 ≠ (ends e).2 := by
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact h.1
  · rw [h1, h2]; exact h.1.symm

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem IsEdgeBetween.isEnd_right {e : E} {u w : V} (h : IsEdgeBetween ends e u w) :
    (ends e).1 = w ∨ (ends e).2 = w := by
  rcases h.2 with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inr h2
  · exact Or.inl h1

/-- Reverse-BFS leaf-peeling order invariant on a forest edge stack: each pushed `(e, w, u)`
has non-open pendant vertex `w`, distinct endpoints `u, w`, and no deeper edge in `tail` meets
`w`. -/
def StackOrder (ends : E → V × V) (O : V → Prop) : List (E × V × V) → Prop
  | [] => True
  | (e, w, u) :: tail =>
      ¬ O w ∧ IsEdgeBetween ends e u w ∧
      (∀ x ∈ tail, (ends x.1).1 ≠ w ∧ (ends x.1).2 ≠ w) ∧
      StackOrder ends O tail

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidablePred O] in
theorem StackOrder.head_not_mem {e : E} {w u : V} {tail : List (E × V × V)}
    (h : StackOrder ends O ((e, w, u) :: tail)) : e ∉ stackEdges tail := by
  rcases h with ⟨_, hbw, hdisj, _⟩
  intro hm
  simp only [stackEdges, List.mem_toFinset, List.mem_map] at hm
  obtain ⟨x, hx, hxe⟩ := hm
  obtain ⟨h1, h2⟩ := hdisj x hx
  rw [hxe] at h1 h2
  rcases hbw.isEnd_right with he | he
  · exact h1 he
  · exact h2 he

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidablePred O] in
theorem StackOrder.head_isLeaf {e : E} {w u : V} {tail : List (E × V × V)}
    (h : StackOrder ends O ((e, w, u) :: tail)) :
    IsLeaf ends O (stackEdges ((e, w, u) :: tail)) e w := by
  rcases h with ⟨hnO, hbw, hdisj, _⟩
  refine ⟨by simp, hnO, hbw.isEnd_right, hbw.ne_ends, fun f hf hfe => ?_⟩
  rw [stackEdges_cons, mem_insert] at hf
  rcases hf with rfl | hf
  · exact absurd rfl hfe
  · simp only [stackEdges, List.mem_toFinset, List.mem_map] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    exact hdisj x hx

omit [Fintype V] in
/-- Any stack satisfying `StackOrder` forms a relative forest (`Peeling.IsForest`). -/
theorem isForest_of_stackOrder :
    ∀ {stack : List (E × V × V)}, StackOrder ends O stack → IsForest ends O (stackEdges stack)
  | [], _ => fun z hz _ => by
      rw [stackEdges_nil, supp_empty] at hz
      exact (Submodule.mem_bot _).1 hz
  | (e, w, u) :: tail, h => fun z hz hrel => by
      have hleaf := h.head_isLeaf
      have hze : z e = 0 := by
        rw [← relBd_eq_of_isLeaf hleaf hz, hrel]; rfl
      have hztail : z ∈ supp (stackEdges tail) := by
        intro f hf
        by_cases hfe : f = e
        · exact hfe ▸ hze
        · exact hz f (by simp [hfe, hf])
      exact isForest_of_stackOrder h.2.2.2 z hztail hrel

/-! ### Stage 1: Adjacency list construction -/

/-- Specification of the erased-edge adjacency lists for erasure `ε`. -/
structure AdjSpec (ends : E → V × V) (ε : Finset E) (adj : V → List (E × V)) : Prop where
  sound : ∀ u e w, (e, w) ∈ adj u → e ∈ ε ∧ IsEdgeBetween ends e u w
  complete : ∀ e ∈ ε, (ends e).1 ≠ (ends e).2 →
    (e, (ends e).2) ∈ adj (ends e).1 ∧ (e, (ends e).1) ∈ adj (ends e).2

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem buildAdjStepC_cost_le (ends : E → V × V) (erased : E → Bool)
    (adj : V → List (E × V)) (e : E) :
    (buildAdjStepC ends erased adj e).cost ≤ 4 := by
  unfold buildAdjStepC
  by_cases hb : erased e
  · simp only [hb, Costed.bind_cost, Costed.op_cost, Costed.op_val, ite_true]
    by_cases heq : (ends e).1 = (ends e).2
    · simp [heq]
    · simp [heq]
  · simp [hb]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem buildAdjC_cost_le (ends : E → V × V) (erased : E → Bool) (eList : List E) :
    (buildAdjC ends erased eList).cost ≤ 5 * eList.length := by
  unfold buildAdjC
  have h := Costed.foldlC_cost_le (buildAdjStepC ends erased) (l := eList) (k := 4)
    (fun b a _ => buildAdjStepC_cost_le ends erased b a) (fun _ => [])
  omega

omit [Fintype E] [DecidableEq E] in
theorem sum_length_buildAdjStepC_le (ends : E → V × V) (erased : E → Bool)
    (adj : V → List (E × V)) (e : E) :
    ∑ v : V, ((buildAdjStepC ends erased adj e).val v).length ≤
      (∑ v : V, (adj v).length) + 2 := by
  dsimp only [buildAdjStepC, Costed.op, Bind.bind, Pure.pure]
  by_cases hb : erased e
  · simp only [hb, ite_true]
    by_cases heq : (ends e).1 = (ends e).2
    · simp [heq]
    · simp only [heq, ite_false]
      have h1 : ∀ v : V,
          (if v = (ends e).2 then (e, (ends e).1) ::
              (if v = (ends e).1 then (e, (ends e).2) :: adj v else adj v)
            else if v = (ends e).1 then (e, (ends e).2) :: adj v else adj v).length =
          (adj v).length + (if v = (ends e).1 then 1 else 0) +
            (if v = (ends e).2 then 1 else 0) := by
        intro v
        by_cases h1 : v = (ends e).1
        · subst h1; simp [heq]
        · by_cases h2 : v = (ends e).2
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [h1, Finset.sum_add_distrib]
      simp
  · simp [hb]

omit [Fintype E] [DecidableEq E] in
theorem sum_length_buildAdjC_le (ends : E → V × V) (erased : E → Bool) (eList : List E) :
    ∑ v : V, ((buildAdjC ends erased eList).val v).length ≤ 2 * eList.length := by
  unfold buildAdjC
  rw [Costed.foldlC_val]
  suffices ∀ (l : List E) (adj : V → List (E × V)),
      ∑ v : V, (l.foldl (fun a e => (buildAdjStepC ends erased a e).val) adj v).length ≤
        (∑ v : V, (adj v).length) + 2 * l.length by
    simpa using this eList (fun _ => [])
  intro l
  induction l with
  | nil => intro adj; simp
  | cons e l ih =>
    intro adj
    rw [List.foldl_cons, List.length_cons]
    have hstep := sum_length_buildAdjStepC_le ends erased adj e
    have htail := ih (buildAdjStepC ends erased adj e).val
    omega

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem buildAdjStepC_mem_iff (ends : E → V × V) (erased : E → Bool)
    (adj : V → List (E × V)) (e : E) (u : V) (e' : E) (w : V) :
    (e', w) ∈ (buildAdjStepC ends erased adj e).val u ↔
      (e', w) ∈ adj u ∨
      (erased e = true ∧ (ends e).1 ≠ (ends e).2 ∧ e' = e ∧
        ((ends e).1 = u ∧ (ends e).2 = w ∨ (ends e).1 = w ∧ (ends e).2 = u)) := by
  dsimp only [buildAdjStepC, Costed.op, Bind.bind, Pure.pure]
  by_cases hb : erased e
  · simp only [hb, ite_true]
    by_cases heq : (ends e).1 = (ends e).2
    · simp [heq]
    · simp only [heq, ite_false, ne_eq, not_false_eq_true, true_and]
      by_cases hu2 : u = (ends e).2
      · subst hu2
        simp only [ite_true, Ne.symm heq, ite_false, List.mem_cons, Prod.mk.injEq]
        tauto
      · by_cases hu1 : u = (ends e).1
        · subst hu1
          simp only [hu2, ite_false, ite_true, List.mem_cons, Prod.mk.injEq]
          tauto
        · simp only [hu2, hu1, ite_false]
          constructor
          · exact Or.inl
          · rintro (h | ⟨_, (⟨h1, _⟩ | ⟨_, h2⟩)⟩)
            · exact h
            · exact absurd h1.symm hu1
            · exact absurd h2.symm hu2
  · simp [hb]

omit [Fintype V] [DecidableEq E] in
theorem buildAdjC_adjSpec (ends : E → V × V) (erased : E → Bool)
    {eList : List E} (heList : ∀ e : E, e ∈ eList) :
    AdjSpec ends (univ.filter fun e => erased e = true)
      (buildAdjC ends erased eList).val := by
  unfold buildAdjC
  rw [Costed.foldlC_val]
  have hmem : ∀ (l : List E) (adj : V → List (E × V)) (u : V) (e' : E) (w : V),
      (e', w) ∈ l.foldl (fun a e => (buildAdjStepC ends erased a e).val) adj u ↔
        (e', w) ∈ adj u ∨
        (e' ∈ l ∧ erased e' = true ∧ IsEdgeBetween ends e' u w) := by
    intro l
    induction l with
    | nil => intro adj u e' w; simp
    | cons e l ih =>
      intro adj u e' w
      rw [List.foldl_cons, ih, buildAdjStepC_mem_iff]
      simp only [List.mem_cons, IsEdgeBetween]
      constructor
      · rintro ((h | ⟨hb, hne, rfl, hpair⟩) | ⟨hl, hb, hbw⟩)
        · exact Or.inl h
        · refine Or.inr ⟨Or.inl rfl, hb, ?_, hpair⟩
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact hne
          · rw [← h1, ← h2]; exact hne.symm
        · exact Or.inr ⟨Or.inr hl, hb, hbw⟩
      · rintro (h | ⟨rfl | hl, hb, hne, hpair⟩)
        · exact Or.inl (Or.inl h)
        · refine Or.inl (Or.inr ⟨hb, ?_, rfl, hpair⟩)
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hne
          · rw [h1, h2]; exact hne.symm
        · exact Or.inr ⟨hl, hb, hne, hpair⟩
  refine ⟨fun u e w hm => ?_, fun e he hne => ?_⟩
  · have := (hmem eList (fun _ => []) u e w).mp hm
    simp only [List.not_mem_nil, false_or] at this
    exact ⟨mem_filter.2 ⟨mem_univ _, this.2.1⟩, this.2.2⟩
  · have hb : erased e = true := (mem_filter.1 he).2
    constructor
    · exact (hmem eList (fun _ => []) (ends e).1 e (ends e).2).mpr
        (Or.inr ⟨heList e, hb, hne, Or.inl ⟨rfl, rfl⟩⟩)
    · exact (hmem eList (fun _ => []) (ends e).2 e (ends e).1).mpr
        (Or.inr ⟨heList e, hb, hne.symm, Or.inr ⟨rfl, rfl⟩⟩)

/-! ### Stage 2: Reversal, BFS invariant, and linear potential -/

omit [DecidableEq V] [Fintype V] in
theorem revAppendC_val (xs acc : List V) :
    (revAppendC xs acc).val = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [revAppendC]
  | cons x xs ih => simp [revAppendC, ih]

omit [DecidableEq V] [Fintype V] in
theorem revAppendC_cost (xs acc : List V) :
    (revAppendC xs acc).cost = xs.length := by
  induction xs generalizing acc with
  | nil => simp [revAppendC]
  | cons x xs ih => simp [revAppendC, ih]; omega

/-- Whether a vertex `v` is already visited and already popped from the BFS queue. -/
def bfsDone (seen : V → Bool) (front back : List V) (v : V) : Bool :=
  seen v && decide (v ∉ front) && decide (v ∉ back)

/-- Exact amortized potential bounding all remaining BFS work across both phases. -/
def bfsPot (adj : V → List (E × V)) (seen : V → Bool) (front back : List V) : ℕ :=
  (∑ v ∈ univ.filter (fun v => !bfsDone seen front back v), (5 * (adj v).length + 2)) +
  (univ.filter (fun v => !seen v)).card +
  back.length

/-- Reachability certificate for vertex `v` inside the BFS forest `F`:
- `r = none`: Phase 1 (open-seeded tree), `relBd a = (if O v then 0 else Pi.single v 1)`.
- `r = some r₀`: Phase 2 (interior tree rooted at `r₀ ∉ O`),
  `relBd a = Pi.single r₀ 1 + Pi.single v 1`. -/
def RootReach (ends : E → V × V) (O : V → Prop) [DecidablePred O]
    (F : Finset E) : Option V → V → Prop
  | none, v =>
      ∃ a ∈ supp F, relBd ends O a = if O v then 0 else Pi.single v 1
  | some r₀, v =>
      ¬ O r₀ ∧ ¬ O v ∧ ∃ a ∈ supp F, relBd ends O a = Pi.single r₀ 1 + Pi.single v 1

omit [Fintype V] [DecidableEq E] in
theorem RootReach.mono {F F' : Finset E} {r : Option V} {v : V} (hsub : F ⊆ F')
    (h : RootReach ends O F r v) : RootReach ends O F' r v := by
  cases r with
  | none =>
    obtain ⟨a, ha, hrel⟩ := h
    exact ⟨a, supp_mono hsub ha, hrel⟩
  | some r₀ =>
    obtain ⟨hr0, hv, a, ha, hrel⟩ := h
    exact ⟨hr0, hv, a, supp_mono hsub ha, hrel⟩

omit [Fintype V] in
theorem relBd_single_edge {e : E} {u w : V} (hbw : IsEdgeBetween ends e u w) :
    relBd ends O (Pi.single e 1) =
      (if O u then 0 else Pi.single u 1) + (if O w then 0 else Pi.single w 1) := by
  funext v
  simp only [relBd_apply, Pi.add_apply]
  rw [Finset.sum_eq_single e]
  · simp only [Pi.single_eq_same, one_mul]
    by_cases hOv : O v
    · simp only [hOv, ite_true]
      by_cases hvu : v = u
      · subst hvu
        simp only [hOv, ite_true]
        split_ifs with hOw
        · simp
        · simp [hbw.1]
      · by_cases hvw : v = w
        · subst hvw
          simp only [hOv, ite_true]
          split_ifs <;> simp [hvu]
        · split_ifs <;> simp [hvu, hvw]
    · simp only [hOv, ite_false]
      have hmark : EndpointPairing.mark (ends e).1 (ends e).2 v =
          (if v = u then (1 : F2) else 0) + (if v = w then 1 else 0) := by
        rcases hbw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          by_cases hvu : v = u
          · subst hvu; simp [EndpointPairing.mark, hbw.1]
          · by_cases hvw : v = w
            · subst hvw; simp [EndpointPairing.mark, hvu]
            · simp [EndpointPairing.mark, hvu, hvw]
        · rw [h1, h2]
          by_cases hvu : v = u
          · subst hvu; simp [EndpointPairing.mark, hbw.1]
          · by_cases hvw : v = w
            · subst hvw; simp [EndpointPairing.mark, hvu]
            · simp [EndpointPairing.mark, hvu, hvw]
      rw [hmark]
      congr 1
      · by_cases hvu : v = u
        · subst hvu; simp [hOv]
        · split_ifs <;> simp [hvu]
      · by_cases hvw : v = w
        · subst hvw; simp [hOv]
        · split_ifs <;> simp [hvw]
  · intro b _ hbe; simp [hbe]
  · intro h; exact absurd (mem_univ e) h

omit [Fintype V] in
theorem RootReach.step {F : Finset E} {r : Option V} {u w : V} {e : E}
    (hbw : IsEdgeBetween ends e u w) (hnOw : ¬ O w) (hu : RootReach ends O F r u) :
    RootReach ends O (insert e F) r w := by
  have hsingle := relBd_single_edge (ends := ends) (O := O) hbw
  cases r with
  | none =>
    obtain ⟨a, ha, hrel⟩ := hu
    refine ⟨a + Pi.single e 1, Submodule.add_mem _ (supp_mono (subset_insert e F) ha)
      (single_mem_supp (mem_insert_self e F) 1), ?_⟩
    rw [map_add, hrel, hsingle, ← add_assoc, F2.vec_add_self, zero_add]
  | some r₀ =>
    obtain ⟨hr0, hnOu, a, ha, hrel⟩ := hu
    refine ⟨hr0, hnOw, a + Pi.single e 1, Submodule.add_mem _ (supp_mono (subset_insert e F) ha)
      (single_mem_supp (mem_insert_self e F) 1), ?_⟩
    rw [map_add, hrel, hsingle]
    simp only [hnOu, hnOw, ite_false]
    have hcan : (Pi.single u (1 : F2) : V → F2) + Pi.single u 1 = 0 := F2.vec_add_self _
    calc Pi.single r₀ 1 + Pi.single u 1 + (Pi.single u 1 + Pi.single w 1)
        = Pi.single r₀ 1 + (Pi.single u 1 + Pi.single u 1) + Pi.single w 1 := by abel
      _ = Pi.single r₀ 1 + Pi.single w 1 := by rw [hcan, add_zero]

/-- Invariant maintained across the entire BFS (Phases 1 and 2). -/
structure BFSInv (ends : E → V × V) (O : V → Prop) [DecidablePred O]
    (ε : Finset E) (adj : V → List (E × V)) (openDone : Bool) (curRoot : Option V)
    (root : V → Option V) (seen : V → Bool) (front back : List V)
    (stack : List (E × V × V)) : Prop where
  qNodup : (front ++ back).Nodup
  qSeen : ∀ v, v ∈ front ∨ v ∈ back → seen v = true
  qRoot : ∀ v, v ∈ front ∨ v ∈ back → root v = curRoot
  openSeen : openDone = true → ∀ v, O v → seen v = true
  stackOrder : StackOrder ends O stack
  stackSub : ∀ x ∈ stack, x.1 ∈ ε
  stackSeen : ∀ x ∈ stack, seen x.2.1 = true ∧ seen x.2.2 = true
  stackLen : stack.length ≤ (univ.filter fun v => seen v = true).card
  rootSpec : ∀ v, seen v = true → RootReach ends O (stackEdges stack) (root v) v
  closed : ∀ u, seen u = true → u ∉ front → u ∉ back →
    ∀ e w, (e, w) ∈ adj u → seen w = true ∧ root w = root u

/-- Partial invariant during `scanAdjC u`: identical to `BFSInv` except `closed` at `u` is
verified only on the prefix `scanned` of `adj u` already processed. -/
structure ScanInv (ends : E → V × V) (O : V → Prop) [DecidablePred O]
    (ε : Finset E) (adj : V → List (E × V)) (curRoot : Option V)
    (u : V) (scanned : List (E × V)) (root : V → Option V)
    (seen : V → Bool) (front back : List V) (stack : List (E × V × V)) : Prop where
  qNodup : (front ++ back).Nodup
  qSeen : ∀ v, v ∈ front ∨ v ∈ back → seen v = true
  qRoot : ∀ v, v ∈ front ∨ v ∈ back → root v = curRoot
  openSeen : ∀ v, O v → seen v = true
  uSeen : seen u = true
  uRoot : root u = curRoot
  uNotFront : u ∉ front
  uNotBack : u ∉ back
  stackOrder : StackOrder ends O stack
  stackSub : ∀ x ∈ stack, x.1 ∈ ε
  stackSeen : ∀ x ∈ stack, seen x.2.1 = true ∧ seen x.2.2 = true
  stackLen : stack.length ≤ (univ.filter fun v => seen v = true).card
  rootSpec : ∀ v, seen v = true → RootReach ends O (stackEdges stack) (root v) v
  closedOther : ∀ x, x ≠ u → seen x = true → x ∉ front → x ∉ back →
    ∀ e w, (e, w) ∈ adj x → seen w = true ∧ root w = root x
  closedScanned : ∀ ew ∈ scanned, seen ew.2 = true ∧ root ew.2 = curRoot

omit [Fintype E] [DecidableEq E] in
theorem bfsPot_set_seen_push_back (adj : V → List (E × V)) (seen : V → Bool)
    (front back : List V) {w : V} (hw : seen w = false) :
    bfsPot adj (fun x => if x = w then true else seen x) front (w :: back) =
      bfsPot adj seen front back := by
  have hdone : (univ.filter fun v =>
      !bfsDone (fun x => if x = w then true else seen x) front (w :: back) v) =
      (univ.filter fun v => !bfsDone seen front back v) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, bfsDone, List.mem_cons]
    by_cases hvw : v = w
    · subst hvw; simp [hw]
    · simp [hvw]
  have hunseen : (univ.filter fun v => !(if v = w then true else seen v)) =
      (univ.filter fun v => !seen v).erase w := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hvw : v = w
    · subst hvw; simp
    · simp [hvw]
  have hwmem : w ∈ univ.filter (fun v => !seen v) := by simp [hw]
  have hcard := Finset.card_erase_add_one hwmem
  unfold bfsPot
  rw [hdone, hunseen, List.length_cons]
  omega

theorem scanAdjStepC_spec {ε : Finset E} {adj : V → List (E × V)} (hadj : AdjSpec ends ε adj)
    {curRoot : Option V} {u : V} {scanned : List (E × V)} {root : V → Option V}
    {seen : V → Bool} {front back : List V} {stack : List (E × V × V)}
    (hinv : ScanInv ends O ε adj curRoot u scanned root seen front back stack)
    {ew : E × V} (hew : ew ∈ adj u) :
    let res := scanAdjStepC u (seen, back, stack) ew
    res.cost ≤ 4 ∧
    bfsPot adj res.val.1 front res.val.2.1 = bfsPot adj seen front back ∧
    ∃ root',
      ScanInv ends O ε adj curRoot u (ew :: scanned) root'
        res.val.1 front res.val.2.1 res.val.2.2 := by
  rcases ew with ⟨e, w⟩
  obtain ⟨heε, hbw⟩ := hadj.sound u e w hew
  by_cases hsw : seen w = true
  · refine ⟨?_, ?_, root, ?_⟩
    · simp [scanAdjStepC, hsw]
    · simp [scanAdjStepC, hsw]
    · simp only [scanAdjStepC, hsw, Costed.bind_val, Costed.op_val, ite_true, Costed.pure_val]
      have hwRoot : root w = curRoot := by
        by_cases hq : w ∈ front ∨ w ∈ back
        · exact hinv.qRoot w hq
        · push Not at hq
          have hsym : (e, u) ∈ adj w := by
            obtain ⟨h1, h2⟩ := hadj.complete e heε hbw.ne_ends
            rcases hbw.2 with ⟨hu1, hw2⟩ | ⟨hw1, hu2⟩
            · rw [← hu1, ← hw2]; exact h2
            · rw [← hw1, ← hu2]; exact h1
          have hcl := hinv.closedOther w hbw.1.symm hsw hq.1 hq.2 e u hsym
          rw [← hcl.2, hinv.uRoot]
      refine ⟨hinv.qNodup, hinv.qSeen, hinv.qRoot, hinv.openSeen, hinv.uSeen, hinv.uRoot,
        hinv.uNotFront, hinv.uNotBack, hinv.stackOrder, hinv.stackSub, hinv.stackSeen,
        hinv.stackLen, hinv.rootSpec, hinv.closedOther, ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hsw, hwRoot⟩
      · exact hinv.closedScanned p hp
  · have hswf : seen w = false := Bool.eq_false_iff.2 hsw
    have hwnq : w ∉ front ∧ w ∉ back :=
      ⟨fun h => hsw (hinv.qSeen w (Or.inl h)), fun h => hsw (hinv.qSeen w (Or.inr h))⟩
    have hneuw : w ≠ u := fun h => hsw (h ▸ hinv.uSeen)
    have hnOw : ¬ O w := fun hO => hsw (hinv.openSeen w hO)
    refine ⟨?_, ?_, (fun x => if x = w then curRoot else root x), ?_⟩
    · simp [scanAdjStepC, hswf]
    · simp only [scanAdjStepC, hswf, Costed.bind_val, Costed.op_val, Bool.false_eq_true, ite_false,
        Costed.pure_val]
      exact bfsPot_set_seen_push_back adj seen front back hswf
    · simp only [scanAdjStepC, hswf, Costed.bind_val, Costed.op_val, Bool.false_eq_true, ite_false,
        Costed.pure_val]
      have hcard : (univ.filter fun v => (if v = w then true else seen v) = true).card =
          (univ.filter fun v => seen v = true).card + 1 := by
        have hEq : (univ.filter fun v => (if v = w then true else seen v) = true) =
            insert w (univ.filter fun v => seen v = true) := by
          ext v; by_cases hvw : v = w <;> simp [hvw]
        rw [hEq, card_insert_of_notMem (by simp [hswf])]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hinv.uNotFront, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hqn := hinv.qNodup
        rw [List.nodup_append] at hqn ⊢
        refine ⟨hqn.1, List.nodup_cons.2 ⟨hwnq.2, hqn.2.1⟩, fun a ha b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact fun h => hwnq.1 (h ▸ ha)
        · exact hqn.2.2 a ha b hb
      · intro v hv
        rcases hv with hv | hv
        · by_cases hvw : v = w
          · simp [hvw]
          · simp [hvw, hinv.qSeen v (Or.inl hv)]
        · rcases List.mem_cons.1 hv with rfl | hv
          · simp
          · by_cases hvw : v = w
            · simp [hvw]
            · simp [hvw, hinv.qSeen v (Or.inr hv)]
      · intro v hv
        rcases hv with hv | hv
        · have hvw : v ≠ w := fun h => hwnq.1 (h ▸ hv)
          simp [hvw, hinv.qRoot v (Or.inl hv)]
        · rcases List.mem_cons.1 hv with rfl | hv
          · simp
          · have hvw : v ≠ w := fun h => hwnq.2 (h ▸ hv)
            simp [hvw, hinv.qRoot v (Or.inr hv)]
      · intro v hOv
        by_cases hvw : v = w
        · simp [hvw]
        · simp [hvw, hinv.openSeen v hOv]
      · simp [Ne.symm hneuw, hinv.uSeen]
      · simp [Ne.symm hneuw, hinv.uRoot]
      · simp [Ne.symm hneuw, hinv.uNotBack]
      · refine ⟨hnOw, hbw, fun x hx => ?_, hinv.stackOrder⟩
        have hxseen := hinv.stackSeen x hx
        have hxbw : IsEdgeBetween ends x.1 x.2.2 x.2.1 := by
          have haux : ∀ st : List (E × V × V), StackOrder ends O st →
              x ∈ st → IsEdgeBetween ends x.1 x.2.2 x.2.1 := by
            intro st
            induction st with
            | nil => intro _ h; cases h
            | cons y ys ih =>
              intro hso hmem
              rcases y with ⟨e', w', u'⟩
              rcases List.mem_cons.1 hmem with rfl | hmem
              · exact hso.2.1
              · exact ih hso.2.2.2 hmem
          exact haux stack hinv.stackOrder hx
        rcases hxbw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun h => hsw (h ▸ h1 ▸ hxseen.2), fun h => hsw (h ▸ h2 ▸ hxseen.1)⟩
        · exact ⟨fun h => hsw (h ▸ h1 ▸ hxseen.1), fun h => hsw (h ▸ h2 ▸ hxseen.2)⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact heε
        · exact hinv.stackSub x hx
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [Ne.symm hneuw, hinv.uSeen]
        · obtain ⟨h1, h2⟩ := hinv.stackSeen x hx
          constructor
          · by_cases hx1 : x.2.1 = w <;> simp [hx1, h1]
          · by_cases hx2 : x.2.2 = w <;> simp [hx2, h2]
      · rw [List.length_cons, hcard]; exact Nat.succ_le_succ hinv.stackLen
      · intro v hv
        rw [stackEdges_cons]
        by_cases hvw : v = w
        · subst hvw
          simp only [ite_true]
          rw [← hinv.uRoot]
          exact (hinv.rootSpec u hinv.uSeen).step hbw hnOw
        · simp only [hvw, ite_false] at hv ⊢
          exact (hinv.rootSpec v hv).mono (subset_insert e _)
      · intro x hxu hxseen hxf hxb e' y he'y
        have hxw : x ≠ w := fun h => hxb (h ▸ List.mem_cons_self)
        have hxb' : x ∉ back := fun h => hxb (List.mem_cons_of_mem w h)
        simp only [hxw, ite_false] at hxseen ⊢
        obtain ⟨hyseen, hyroot⟩ := hinv.closedOther x hxu hxseen hxf hxb' e' y he'y
        have hyw : y ≠ w := fun h => hsw (h ▸ hyseen)
        simp [hyw, hyseen, hyroot]
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · obtain ⟨hpseen, hproot⟩ := hinv.closedScanned p hp
          have hpw : p.2 ≠ w := fun h => hsw (h ▸ hpseen)
          simp [hpw, hpseen, hproot]

theorem scanAdjC_spec {ε : Finset E} {adj : V → List (E × V)} (hadj : AdjSpec ends ε adj)
    {curRoot : Option V} {u : V} {root : V → Option V}
    {seen : V → Bool} {front back : List V} {stack : List (E × V × V)}
    (l scanned : List (E × V)) (hl : ∀ ew ∈ l, ew ∈ adj u)
    (hinv : ScanInv ends O ε adj curRoot u scanned root seen front back stack) :
    let res := Costed.foldlC (scanAdjStepC u) l (seen, back, stack)
    res.cost ≤ 5 * l.length ∧
    bfsPot adj res.val.1 front res.val.2.1 = bfsPot adj seen front back ∧
    ∃ root',
      ScanInv ends O ε adj curRoot u (l.reverse ++ scanned) root'
        res.val.1 front res.val.2.1 res.val.2.2 := by
  induction l generalizing scanned root seen back stack with
  | nil =>
    exact ⟨by simp [Costed.foldlC], rfl, root, by simpa using hinv⟩
  | cons ew l ih =>
    obtain ⟨hcost1, hpot1, root1, hinv1⟩ :=
      scanAdjStepC_spec hadj hinv (hl ew List.mem_cons_self)
    rcases hst1 : scanAdjStepC u (seen, back, stack) ew with ⟨⟨seen1, back1, stack1⟩, cost1⟩
    rw [hst1] at hcost1 hpot1 hinv1
    obtain ⟨hcost2, hpot2, root2, hinv2⟩ :=
      ih (ew :: scanned) (fun x hx => hl x (List.mem_cons_of_mem ew hx)) hinv1
    refine ⟨?_, ?_, root2, ?_⟩
    · simp only [Costed.foldlC, hst1, List.length_cons]
      dsimp only at hcost1 hcost2 ⊢
      omega
    · simp only [Costed.foldlC, hst1]
      dsimp only at hpot1 hpot2 ⊢
      rw [hpot2, hpot1]
    · simp only [Costed.foldlC, hst1]
      simpa [List.reverse_cons, List.append_assoc] using hinv2

omit [Fintype E] [DecidableEq E] in
theorem bfsPot_pop_head (adj : V → List (E × V)) (seen : V → Bool)
    {u : V} {rest back : List V} (huSeen : seen u = true)
    (huRest : u ∉ rest) (huBack : u ∉ back) :
    bfsPot adj seen (u :: rest) back =
      bfsPot adj seen rest back + (5 * (adj u).length + 2) := by
  have hdone : (univ.filter fun v => !bfsDone seen (u :: rest) back v) =
      insert u (univ.filter fun v => !bfsDone seen rest back v) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, bfsDone, List.mem_cons]
    by_cases hvu : v = u
    · subst hvu; simp [huSeen, huRest, huBack]
    · simp [hvu]
  have huNotMem : u ∉ univ.filter (fun v => !bfsDone seen rest back v) := by
    simp [bfsDone, huSeen, huRest, huBack]
  unfold bfsPot
  rw [hdone, Finset.sum_insert huNotMem]
  omega

omit [Fintype E] [DecidableEq E] in
theorem bfsPot_reverse_back (adj : V → List (E × V)) (seen : V → Bool) (back : List V) :
    bfsPot adj seen [] back = bfsPot adj seen back.reverse [] + back.length := by
  have hdone : (univ.filter fun v => !bfsDone seen [] back v) =
      (univ.filter fun v => !bfsDone seen back.reverse [] v) := by
    ext v
    simp [bfsDone]
  unfold bfsPot
  rw [hdone, List.length_nil]
  omega

theorem card_not_bfsDone_pop_head (seen : V → Bool)
    {u : V} {rest back : List V} (huSeen : seen u = true)
    (huRest : u ∉ rest) (huBack : u ∉ back) :
    (univ.filter fun v => !bfsDone seen (u :: rest) back v).card =
      (univ.filter fun v => !bfsDone seen rest back v).card + 1 := by
  have hdone : (univ.filter fun v => !bfsDone seen (u :: rest) back v) =
      insert u (univ.filter fun v => !bfsDone seen rest back v) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, bfsDone, List.mem_cons]
    by_cases hvu : v = u
    · subst hvu; simp [huSeen, huRest, huBack]
    · simp [hvu]
  have huNotMem : u ∉ univ.filter (fun v => !bfsDone seen rest back v) := by
    simp [bfsDone, huSeen, huRest, huBack]
  rw [hdone, card_insert_of_notMem huNotMem]

omit [Fintype E] [DecidableEq E] in
theorem bfsDone_eq_of_scanAdjC {u : V} (l : List (E × V))
    (seen : V → Bool) (front back : List V) (stack : List (E × V × V)) :
    let res := Costed.foldlC (scanAdjStepC u) l (seen, back, stack)
    (univ.filter fun v => !bfsDone res.val.1 front res.val.2.1 v) =
      (univ.filter fun v => !bfsDone seen front back v) := by
  induction l generalizing seen back stack with
  | nil => rfl
  | cons ew l ih =>
    rcases ew with ⟨e, w⟩
    rcases hst1 : scanAdjStepC u (seen, back, stack) (e, w) with ⟨⟨seen1, back1, stack1⟩, cost1⟩
    have hstepEq : (Costed.foldlC (scanAdjStepC u) ((e, w) :: l) (seen, back, stack)).val =
        (Costed.foldlC (scanAdjStepC u) l (seen1, back1, stack1)).val := by
      simp [Costed.foldlC, hst1]
    dsimp only
    rw [hstepEq, ih seen1 back1 stack1]
    have hv1 : (seen1, back1, stack1) = (scanAdjStepC u (seen, back, stack) (e, w)).val := by
      rw [hst1]
    by_cases hsw : seen w = true
    · simp only [scanAdjStepC, hsw, Costed.bind_val, Costed.op_val, ite_true,
        Costed.pure_val] at hv1
      rcases Prod.mk.inj hv1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rfl
    · have hswf : seen w = false := Bool.eq_false_iff.2 hsw
      simp only [scanAdjStepC, hswf, Costed.bind_val, Costed.op_val, Bool.false_eq_true, ite_false,
        Costed.pure_val] at hv1
      rcases Prod.mk.inj hv1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      ext v
      simp only [mem_filter, mem_univ, true_and, bfsDone, List.mem_cons]
      by_cases hvw : v = w
      · subst hvw; simp [hswf]
      · simp [hvw]

/-- One pop-and-scan step of `bfsDrainC` restores `BFSInv`, pays its cost out of `bfsPot`,
and strictly decreases the count of unpopped vertices. -/
theorem bfsStep_of_pop {ε : Finset E} {adj : V → List (E × V)} (hadj : AdjSpec ends ε adj)
    {curRoot : Option V} {root : V → Option V}
    {seen : V → Bool} {u : V} {rest back : List V} {stack : List (E × V × V)}
    (hinv : BFSInv ends O ε adj true curRoot root seen (u :: rest) back stack) :
    let res := Costed.foldlC (scanAdjStepC u) (adj u) (seen, back, stack)
    res.cost + 1 + bfsPot adj res.val.1 rest res.val.2.1 ≤
      bfsPot adj seen (u :: rest) back ∧
    (univ.filter fun v => !bfsDone res.val.1 rest res.val.2.1 v).card + 1 =
      (univ.filter fun v => !bfsDone seen (u :: rest) back v).card ∧
    ∃ root',
      BFSInv ends O ε adj true curRoot root' res.val.1 rest res.val.2.1 res.val.2.2 := by
  have hnodup := hinv.qNodup
  rw [List.cons_append, List.nodup_cons] at hnodup
  obtain ⟨huNotIn, hrestNodup⟩ := hnodup
  rw [List.mem_append, not_or] at huNotIn
  have huSeen : seen u = true := hinv.qSeen u (Or.inl List.mem_cons_self)
  have huRoot : root u = curRoot := hinv.qRoot u (Or.inl List.mem_cons_self)
  have hscan0 : ScanInv ends O ε adj curRoot u [] root seen rest back stack :=
    ⟨hrestNodup,
     fun v hv => hinv.qSeen v (hv.imp (List.mem_cons_of_mem u) id),
     fun v hv => hinv.qRoot v (hv.imp (List.mem_cons_of_mem u) id),
     hinv.openSeen rfl, huSeen, huRoot, huNotIn.1, huNotIn.2,
     hinv.stackOrder, hinv.stackSub, hinv.stackSeen, hinv.stackLen, hinv.rootSpec,
     fun x hxu hxseen hxf hxb => hinv.closed x hxseen (by simp [hxu, hxf]) hxb,
     fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨hcost, hpot, root', hscan1⟩ := scanAdjC_spec hadj (adj u) [] (fun _ h => h) hscan0
  have hpop := bfsPot_pop_head adj seen huSeen huNotIn.1 huNotIn.2
  have hcard := card_not_bfsDone_pop_head seen huSeen huNotIn.1 huNotIn.2
  have hdoneEq := bfsDone_eq_of_scanAdjC (u := u) (adj u) seen rest back stack
  refine ⟨?_, ?_, root', ?_⟩
  · omega
  · rw [hdoneEq, hcard]
  · refine ⟨hscan1.qNodup, hscan1.qSeen, hscan1.qRoot, fun _ => hscan1.openSeen,
      hscan1.stackOrder, hscan1.stackSub, hscan1.stackSeen, hscan1.stackLen, hscan1.rootSpec,
      fun x hxseen hxf hxb e w hew => ?_⟩
    by_cases hxu : x = u
    · subst hxu
      have hmem : (e, w) ∈ (adj x).reverse ++ [] := by simp [hew]
      have hcl := hscan1.closedScanned (e, w) hmem
      exact ⟨hcl.1, hcl.2.trans hscan1.uRoot.symm⟩
    · exact hscan1.closedOther x hxu hxseen hxf hxb e w hew

theorem bfsInv_reverse_back {ε : Finset E} {adj : V → List (E × V)}
    {curRoot : Option V} {root : V → Option V}
    {seen : V → Bool} {back : List V} {stack : List (E × V × V)}
    (hinv : BFSInv ends O ε adj true curRoot root seen [] back stack) :
    BFSInv ends O ε adj true curRoot root seen back.reverse [] stack := by
  refine ⟨?_, ?_, ?_, hinv.openSeen, hinv.stackOrder, hinv.stackSub, hinv.stackSeen,
    hinv.stackLen, hinv.rootSpec, ?_⟩
  · simpa using hinv.qNodup
  · intro v hv; exact hinv.qSeen v (by simpa using hv)
  · intro v hv; exact hinv.qRoot v (by simpa using hv)
  · intro u huseen huf _; exact hinv.closed u huseen (by simp) (by simpa using huf)

/-- Main specification of `bfsDrainC`: drains the queue completely whenever `fuel` is at least the
number of remaining unpopped vertices, pays all cost from `bfsPot`, and preserves `BFSInv`. -/
theorem bfsDrainC_spec {ε : Finset E} {adj : V → List (E × V)} (hadj : AdjSpec ends ε adj)
    {curRoot : Option V} :
    ∀ (fuel : ℕ) {root : V → Option V} {seen : V → Bool} {front back : List V}
      {stack : List (E × V × V)},
      BFSInv ends O ε adj true curRoot root seen front back stack →
      (univ.filter fun v => !bfsDone seen front back v).card ≤ fuel →
      let res := bfsDrainC adj fuel (seen, front, back, stack)
      res.val.2.1 = [] ∧ res.val.2.2.1 = [] ∧
      res.cost + bfsPot adj res.val.1 [] [] ≤ bfsPot adj seen front back ∧
      ∃ root', BFSInv ends O ε adj true curRoot root' res.val.1 [] [] res.val.2.2.2
  | 0, root, seen, front, back, stack, hinv, hfuel => by
    have hempty : (univ.filter fun v => !bfsDone seen front back v) = ∅ :=
      Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hfuel)
    have hfront : front = [] := by
      cases front with
      | nil => rfl
      | cons u rest =>
        have hmem : u ∈ univ.filter (fun v => !bfsDone seen (u :: rest) back v) := by
          simp [bfsDone]
        rw [hempty] at hmem; cases hmem
    have hback : back = [] := by
      cases back with
      | nil => rfl
      | cons b bs =>
        have hmem : b ∈ univ.filter (fun v => !bfsDone seen front (b :: bs) v) := by
          simp [bfsDone]
        rw [hempty] at hmem; cases hmem
    subst hfront; subst hback
    exact ⟨rfl, rfl, by simp [bfsDrainC], root, hinv⟩
  | fuel + 1, root, seen, front, back, stack, hinv, hfuel => by
    cases front with
    | cons u rest =>
      obtain ⟨hstepCost, hstepCard, root1, hinv1⟩ := bfsStep_of_pop hadj hinv
      rcases hs1 : Costed.foldlC (scanAdjStepC u) (adj u) (seen, back, stack) with
        ⟨⟨seen1, back1, stack1⟩, cost1⟩
      rw [hs1] at hstepCost hstepCard hinv1
      obtain ⟨hf, hb, htailCost, root2, hinv2⟩ :=
        bfsDrainC_spec hadj fuel hinv1 (by omega)
      have hdrain : bfsDrainC adj (fuel + 1) (seen, u :: rest, back, stack) =
          ⟨(bfsDrainC adj fuel (seen1, rest, back1, stack1)).val,
           1 + (cost1 + (bfsDrainC adj fuel (seen1, rest, back1, stack1)).cost)⟩ := by
        conv_lhs => unfold bfsDrainC
        simp only [Costed.op, Bind.bind, hs1]
      rw [hdrain]
      refine ⟨hf, hb, ?_, root2, hinv2⟩
      dsimp only at hstepCost htailCost ⊢
      omega
    | nil =>
      cases back with
      | nil =>
        exact ⟨rfl, rfl, by simp [bfsDrainC], root, hinv⟩
      | cons b bs =>
        have hrevVal : (revAppendC (b :: bs) []).val = (b :: bs).reverse := by
          simpa using revAppendC_val (b :: bs) []
        have hrevCost : (revAppendC (b :: bs) []).cost = (b :: bs).length :=
          revAppendC_cost (b :: bs) []
        have hrevNe : (b :: bs).reverse ≠ [] := by simp
        obtain ⟨u, rest, hrevEq⟩ := List.exists_cons_of_ne_nil hrevNe
        have hinvRev : BFSInv ends O ε adj true curRoot root seen (u :: rest) [] stack := by
          rw [← hrevEq]; exact bfsInv_reverse_back hinv
        have hpotRev : bfsPot adj seen [] (b :: bs) =
            bfsPot adj seen (u :: rest) [] + (b :: bs).length := by
          rw [← hrevEq]; exact bfsPot_reverse_back adj seen (b :: bs)
        have hcardRev : (univ.filter fun v => !bfsDone seen (u :: rest) [] v).card =
            (univ.filter fun v => !bfsDone seen [] (b :: bs) v).card := by
          congr 1; ext v; rw [← hrevEq]
          simp only [mem_filter, mem_univ, true_and, bfsDone, List.mem_reverse, List.not_mem_nil]
          simp
        obtain ⟨hstepCost, hstepCard, root1, hinv1⟩ := bfsStep_of_pop hadj hinvRev
        rcases hs1 : Costed.foldlC (scanAdjStepC u) (adj u) (seen, [], stack) with
          ⟨⟨seen1, back1, stack1⟩, cost1⟩
        rw [hs1] at hstepCost hstepCard hinv1
        obtain ⟨hf, hb, htailCost, root2, hinv2⟩ :=
          bfsDrainC_spec hadj fuel hinv1 (by omega)
        have hdrainEq :
            bfsDrainC adj (fuel + 1) (seen, [], b :: bs, stack) =
              ⟨(bfsDrainC adj fuel (seen1, rest, back1, stack1)).val,
               (revAppendC (b :: bs) []).cost + (1 + (cost1 +
                 (bfsDrainC adj fuel (seen1, rest, back1, stack1)).cost))⟩ := by
          conv_lhs => unfold bfsDrainC
          cases hrv : revAppendC (b :: bs) [] with
          | mk val cost =>
            have hval : val = u :: rest := by
              have : (revAppendC (b :: bs) []).val = val := by rw [hrv]
              rw [← this, hrevVal, hrevEq]
            subst hval
            simp only [Bind.bind, Costed.op, hs1]
        rw [hdrainEq]
        refine ⟨hf, hb, ?_, root2, hinv2⟩
        dsimp only at hstepCost htailCost ⊢
        omega

/-! ### Phase 1 seeding and Phase 2 outer loop -/

theorem seedOpenStepC_spec {ε : Finset E} {adj : V → List (E × V)}
    {seen : V → Bool} {back : List V} (v : V)
    (hinv : BFSInv ends O ε adj false none (fun _ => none) seen [] back [])
    (hseenBack : ∀ x, seen x = true → x ∈ back) :
    let res := seedOpenStepC O (seen, back) v
    res.cost ≤ 4 ∧
    bfsPot adj res.val.1 [] res.val.2 = bfsPot adj seen [] back ∧
    BFSInv ends O ε adj false none (fun _ => none) res.val.1 [] res.val.2 [] ∧
    (∀ x, res.val.1 x = true → x ∈ res.val.2) ∧
    (∀ x, seen x = true → res.val.1 x = true) ∧
    (O v → res.val.1 v = true) := by
  by_cases hOv : O v
  · by_cases hsv : seen v = true
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [seedOpenStepC, hOv, hsv]
      · simp [seedOpenStepC, hOv, hsv]
      · simpa [seedOpenStepC, hOv, hsv] using hinv
      · simpa [seedOpenStepC, hOv, hsv] using hseenBack
      · intro x hx; simpa [seedOpenStepC, hOv, hsv] using hx
      · intro _; simp [seedOpenStepC, hOv, hsv]
    · have hsvf : seen v = false := Bool.eq_false_iff.2 hsv
      have hvNotBack : v ∉ back := fun h => hsv (hinv.qSeen v (Or.inr h))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [seedOpenStepC, hOv, hsvf]
      · simp only [seedOpenStepC, hOv, hsvf, decide_true, Costed.bind_val, Costed.op_val, ite_true,
          Bool.false_eq_true, ite_false, Costed.pure_val]
        exact bfsPot_set_seen_push_back adj seen [] back hsvf
      · simp only [seedOpenStepC, hOv, hsvf, decide_true, Costed.bind_val, Costed.op_val, ite_true,
          Bool.false_eq_true, ite_false, Costed.pure_val]
        refine ⟨?_, ?_, fun _ _ => rfl, (fun h => by cases h), trivial,
          fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
          by simp, ?_, ?_⟩
        · simpa [hvNotBack] using hinv.qNodup
        · intro x hx
          rcases hx with hx | hx
          · cases hx
          · rcases List.mem_cons.1 hx with rfl | hx
            · simp
            · by_cases hxv : x = v <;> simp [hxv, hinv.qSeen x (Or.inr hx)]
        · intro x hx
          by_cases hxv : x = v
          · subst hxv; exact ⟨0, Submodule.zero_mem _, by simp [hOv]⟩
          · simp only [hxv, ite_false] at hx
            exact hinv.rootSpec x hx
        · intro x hx _ hxb
          exfalso; apply hxb
          by_cases hxv : x = v
          · exact hxv ▸ List.mem_cons_self
          · simp only [hxv, ite_false] at hx
            exact List.mem_cons_of_mem v (hseenBack x hx)
      · intro x hx
        simp only [seedOpenStepC, hOv, hsvf, decide_true, Costed.bind_val, Costed.op_val, ite_true,
          Bool.false_eq_true, ite_false, Costed.pure_val] at hx ⊢
        by_cases hxv : x = v
        · exact hxv ▸ List.mem_cons_self
        · simp only [hxv, ite_false] at hx
          exact List.mem_cons_of_mem v (hseenBack x hx)
      · intro x hx
        simp only [seedOpenStepC, hOv, hsvf, decide_true, Costed.bind_val, Costed.op_val, ite_true,
          Bool.false_eq_true, ite_false, Costed.pure_val]
        by_cases hxv : x = v <;> simp [hxv, hx]
      · intro _
        simp [seedOpenStepC, hOv, hsvf]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [seedOpenStepC, hOv]
    · simp [seedOpenStepC, hOv]
    · simpa [seedOpenStepC, hOv] using hinv
    · simpa [seedOpenStepC, hOv] using hseenBack
    · intro x hx; simpa [seedOpenStepC, hOv] using hx
    · intro h; exact absurd h hOv

theorem seedOpenC_spec {ε : Finset E} {adj : V → List (E × V)}
    (l : List V) {seen : V → Bool} {back : List V}
    (hinv : BFSInv ends O ε adj false none (fun _ => none) seen [] back [])
    (hseenBack : ∀ x, seen x = true → x ∈ back) :
    let res := Costed.foldlC (seedOpenStepC O) l (seen, back)
    res.cost ≤ 5 * l.length ∧
    bfsPot adj res.val.1 [] res.val.2 = bfsPot adj seen [] back ∧
    BFSInv ends O ε adj false none (fun _ => none) res.val.1 [] res.val.2 [] ∧
    (∀ x, seen x = true → res.val.1 x = true) ∧
    (∀ v ∈ l, O v → res.val.1 v = true) := by
  induction l generalizing seen back with
  | nil =>
    exact ⟨by simp [Costed.foldlC], rfl, hinv, fun _ h => h,
      fun _ h => absurd h List.not_mem_nil⟩
  | cons v l ih =>
    obtain ⟨hc1, hp1, hi1, hsb1, hmono1, hv1⟩ := seedOpenStepC_spec v hinv hseenBack
    rcases hs1 : seedOpenStepC O (seen, back) v with ⟨⟨seen1, back1⟩, cost1⟩
    rw [hs1] at hc1 hp1 hi1 hsb1 hmono1 hv1
    obtain ⟨hc2, hp2, hi2, hmono2, hl2⟩ := ih hi1 hsb1
    refine ⟨?_, ?_, ?_, fun x hx => ?_, fun w hw hOw => ?_⟩
    · simp only [Costed.foldlC, hs1, List.length_cons]
      dsimp only at hc1 hc2 ⊢
      omega
    · simp only [Costed.foldlC, hs1]
      dsimp only at hp1 hp2 ⊢
      rw [hp2, hp1]
    · simp only [Costed.foldlC, hs1]; exact hi2
    · simp only [Costed.foldlC, hs1]; exact hmono2 x (hmono1 x hx)
    · simp only [Costed.foldlC, hs1]
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hmono2 w (hv1 hOw)
      · exact hl2 w hw hOw

theorem bfsPhase2StepC_spec {ε : Finset E} {adj : V → List (E × V)} (hadj : AdjSpec ends ε adj)
    {fuel : ℕ} (hfuel : Fintype.card V ≤ fuel)
    {curRoot : Option V} {root : V → Option V} {seen : V → Bool} {stack : List (E × V × V)}
    (r : V) (hinv : BFSInv ends O ε adj true curRoot root seen [] [] stack) :
    let res := bfsPhase2StepC adj fuel (seen, stack) r
    res.cost + bfsPot adj res.val.1 [] [] ≤ bfsPot adj seen [] [] + 2 ∧
    (∀ x, seen x = true → res.val.1 x = true) ∧
    res.val.1 r = true ∧
    ∃ root', BFSInv ends O ε adj true (some r) root' res.val.1 [] [] res.val.2 := by
  by_cases hsr : seen r = true
  · refine ⟨?_, fun x hx => ?_, ?_, root, ?_⟩
    · simp [bfsPhase2StepC, hsr]; omega
    · simpa [bfsPhase2StepC, hsr] using hx
    · simp [bfsPhase2StepC, hsr]
    · simp only [bfsPhase2StepC, hsr, Costed.bind_val, Costed.op_val, ite_true, Costed.pure_val]
      exact ⟨hinv.qNodup, hinv.qSeen, fun _ h => by simp at h, hinv.openSeen, hinv.stackOrder,
        hinv.stackSub, hinv.stackSeen, hinv.stackLen, hinv.rootSpec, hinv.closed⟩
  · have hsrf : seen r = false := Bool.eq_false_iff.2 hsr
    have hnOr : ¬ O r := fun hO => hsr (hinv.openSeen rfl r hO)
    set seen' : V → Bool := fun x => if x = r then true else seen x
    set root' : V → Option V := fun x => if x = r then some r else root x
    have hpotStart : bfsPot adj seen' [r] [] + 1 = bfsPot adj seen [] [] := by
      have hdone : (univ.filter fun v => !bfsDone seen' [r] [] v) =
          (univ.filter fun v => !bfsDone seen [] [] v) := by
        ext v; by_cases hvr : v = r
        · subst hvr; simp [bfsDone, seen', hsrf]
        · simp [bfsDone, seen', hvr]
      have hunseen : (univ.filter fun v => !seen' v) =
          (univ.filter fun v => !seen v).erase r := by
        ext v; by_cases hvr : v = r
        · subst hvr; simp [seen']
        · simp [seen', hvr]
      have hrmem : r ∈ univ.filter (fun v => !seen v) := by simp [hsrf]
      have hcard := Finset.card_erase_add_one hrmem
      unfold bfsPot
      rw [hdone, hunseen, List.length_nil]
      omega
    have hinvStart : BFSInv ends O ε adj true (some r) root' seen' [r] [] stack := by
      have hcard : (univ.filter fun v => seen' v = true).card =
          (univ.filter fun v => seen v = true).card + 1 := by
        have hEq : (univ.filter fun v => seen' v = true) =
            insert r (univ.filter fun v => seen v = true) := by
          ext v; by_cases hvr : v = r <;> simp [seen', hvr]
        rw [hEq, card_insert_of_notMem (by simp [hsrf])]
      refine ⟨by simp, ?_, ?_, ?_, hinv.stackOrder, hinv.stackSub, ?_, ?_, ?_, ?_⟩
      · intro v hv
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hv
        subst hv; simp [seen']
      · intro v hv
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hv
        subst hv; simp [root']
      · intro _ v hOv
        by_cases hvr : v = r <;> simp [seen', hvr, hinv.openSeen rfl v hOv]
      · intro x hx
        obtain ⟨h1, h2⟩ := hinv.stackSeen x hx
        exact ⟨by by_cases h : x.2.1 = r <;> simp [seen', h, h1],
          by by_cases h : x.2.2 = r <;> simp [seen', h, h2]⟩
      · rw [hcard]; exact hinv.stackLen.trans (Nat.le_succ _)
      · intro v hv
        by_cases hvr : v = r
        · subst hvr
          simp only [root', ite_true]
          exact ⟨hnOr, hnOr, 0, Submodule.zero_mem _, by simp [F2.vec_add_self]⟩
        · simp only [seen', root', hvr, ite_false] at hv ⊢
          exact hinv.rootSpec v hv
      · intro x hxseen hxf _ e w hew
        have hxr : x ≠ r := fun h => hxf (h ▸ List.mem_singleton_self r)
        simp only [seen', root', hxr, ite_false] at hxseen ⊢
        obtain ⟨hwseen, hwroot⟩ := hinv.closed x hxseen (by simp) (by simp) e w hew
        have hwr : w ≠ r := fun h => hsr (h ▸ hwseen)
        simp [hwr, hwseen, hwroot]
    have hcardFuel : (univ.filter fun v => !bfsDone seen' [r] [] v).card ≤ fuel :=
      (Finset.card_le_univ _).trans hfuel
    obtain ⟨_, _, hdrainCost, root'', hinvEnd⟩ := bfsDrainC_spec hadj fuel hinvStart hcardFuel
    have hmonoDrain : ∀ x, seen' x = true →
        (bfsDrainC adj fuel (seen', [r], [], stack)).val.1 x = true := by
      have hgen : ∀ (k : ℕ) (s : V → Bool) (f b : List V) (st : List (E × V × V)) (x : V),
          s x = true → (bfsDrainC adj k (s, f, b, st)).val.1 x = true := by
        intro k
        induction k with
        | zero => intro s f b st x hx; exact hx
        | succ k ih =>
          have hscanMono : ∀ (u0 : V) (l : List (E × V)) (s0 : V → Bool) (b0 : List V)
              (st0 : List (E × V × V)) (x : V),
              s0 x = true → (Costed.foldlC (scanAdjStepC u0) l (s0, b0, st0)).val.1 x = true := by
            intro u0 l
            induction l with
            | nil => intro _ _ _ _ hx; exact hx
            | cons ew l ihl =>
              intro s0 b0 st0 x hx
              refine ihl _ _ _ x ?_
              rcases ew with ⟨e, w⟩
              by_cases hsw : s0 w = true
              · simpa [scanAdjStepC, hsw] using hx
              · have hswf : s0 w = false := Bool.eq_false_iff.2 hsw
                simp only [hswf, Costed.bind_val, Costed.op_val, Bool.false_eq_true,
                  ite_false, Costed.pure_val]
                by_cases hxw : x = w <;> simp [hxw, hx]
          intro s f b st x hx
          cases f with
          | cons u rest => exact ih _ _ _ _ x (hscanMono u (adj u) s b st x hx)
          | nil =>
            cases b with
            | nil => exact hx
            | cons b0 bs =>
              unfold bfsDrainC
              dsimp only [Bind.bind]
              cases hrv : (revAppendC (b0 :: bs) []).val with
              | nil => exact hx
              | cons u rest => exact ih _ _ _ _ x (hscanMono u (adj u) s [] st x hx)
      exact hgen fuel seen' [r] [] stack
    have hstepEq : bfsPhase2StepC adj fuel (seen, stack) r =
        ⟨((bfsDrainC adj fuel (seen', [r], [], stack)).val.1,
          (bfsDrainC adj fuel (seen', [r], [], stack)).val.2.2.2),
         1 + (1 + ((bfsDrainC adj fuel (seen', [r], [], stack)).cost + 0))⟩ := by
      dsimp only [bfsPhase2StepC, Costed.op, Bind.bind, Pure.pure]
      simp only [hsrf, Bool.false_eq_true, ite_false]
      rfl
    rw [hstepEq]
    refine ⟨?_, fun x hx => ?_, ?_, root'', hinvEnd⟩
    · dsimp only; omega
    · exact hmonoDrain x (by by_cases hxr : x = r <;> simp [seen', hxr, hx])
    · exact hmonoDrain r (by simp [seen'])

theorem bfsPhase2C_spec {ε : Finset E} {adj : V → List (E × V)} (hadj : AdjSpec ends ε adj)
    {fuel : ℕ} (hfuel : Fintype.card V ≤ fuel)
    (l : List V) {curRoot : Option V} {root : V → Option V} {seen : V → Bool}
    {stack : List (E × V × V)}
    (hinv : BFSInv ends O ε adj true curRoot root seen [] [] stack) :
    let res := Costed.foldlC (bfsPhase2StepC adj fuel) l (seen, stack)
    res.cost + bfsPot adj res.val.1 [] [] ≤ bfsPot adj seen [] [] + 3 * l.length ∧
    (∀ x, seen x = true → res.val.1 x = true) ∧
    (∀ r ∈ l, res.val.1 r = true) ∧
    ∃ curRoot' root', BFSInv ends O ε adj true curRoot' root' res.val.1 [] [] res.val.2 := by
  induction l generalizing curRoot root seen stack with
  | nil =>
    exact ⟨by simp [Costed.foldlC], fun _ h => h, fun _ h => absurd h List.not_mem_nil,
      curRoot, root, hinv⟩
  | cons r l ih =>
    obtain ⟨hc1, hmono1, hr1, root1, hi1⟩ := bfsPhase2StepC_spec hadj hfuel r hinv
    rcases hs1 : bfsPhase2StepC adj fuel (seen, stack) r with ⟨⟨seen1, stack1⟩, cost1⟩
    rw [hs1] at hc1 hmono1 hr1 hi1
    obtain ⟨hc2, hmono2, hl2, cur2, root2, hi2⟩ := ih hi1
    refine ⟨?_, fun x hx => ?_, fun w hw => ?_, cur2, root2, ?_⟩
    · simp only [Costed.foldlC, hs1, List.length_cons]
      dsimp only at hc1 hc2 ⊢
      omega
    · simp only [Costed.foldlC, hs1]; exact hmono2 x (hmono1 x hx)
    · simp only [Costed.foldlC, hs1]
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hmono2 w hr1
      · exact hl2 w hw
    · simp only [Costed.foldlC, hs1]; exact hi2

/-- **Main theorem for `bfsForestC`** (Algorithms 1 and 2, step 1 of Delfosse–Zémor):
breadth-first search seeded at the open vertices `O` returns a reverse-discovery stack whose edge
set is a relative forest (`IsForest`) that spans the erasure (`Spans`), satisfies `StackOrder`,
has length `≤ |V|`, and executes in `≤ 11 |V| + 15 |E|` elementary operations. -/
theorem bfsForestC_spec (ends : E → V × V) (O : V → Prop) [DecidablePred O]
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) :
    let ε : Finset E := univ.filter fun e => erased e = true
    let res := bfsForestC ends O vList eList erased
    StackOrder ends O res.val ∧
    IsForest ends O (stackEdges res.val) ∧
    Spans ends O ε (stackEdges res.val) ∧
    res.val.length ≤ Fintype.card V ∧
    res.cost ≤ 11 * Fintype.card V + 15 * Fintype.card E := by
  have hvLen : vList.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hvNodup]
    congr 1; ext v; simp [hvAll v]
  have heLen : eList.length = Fintype.card E := by
    rw [← List.toFinset_card_of_nodup heNodup]
    congr 1; ext e; simp [heAll e]
  set ε : Finset E := univ.filter fun e => erased e = true
  set adjC := buildAdjC ends erased eList
  have hadj : AdjSpec ends ε adjC.val := buildAdjC_adjSpec ends erased heAll
  have hadjCost : adjC.cost ≤ 5 * Fintype.card E := by
    rw [← heLen]; exact buildAdjC_cost_le ends erased eList
  have hsumDeg : ∑ v : V, (adjC.val v).length ≤ 2 * Fintype.card E := by
    rw [← heLen]; exact sum_length_buildAdjC_le ends erased eList
  have hpotInit : bfsPot adjC.val (fun _ => false) [] [] ≤
      10 * Fintype.card E + 3 * Fintype.card V := by
    unfold bfsPot
    have h1 : (univ.filter fun v : V => !bfsDone (fun _ => false) [] [] v) = univ := by
      ext v; simp [bfsDone]
    have h2 : (univ.filter fun v : V => !(false : Bool)) = univ := by ext v; simp
    rw [h1, h2, Finset.card_univ, List.length_nil, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  have hinv0 : BFSInv ends O ε adjC.val false none (fun _ => none) (fun _ => false) [] [] [] :=
    ⟨by simp, (fun _ h => by simp at h), (fun _ h => by simp at h), (fun h => by cases h),
      trivial, (fun _ h => absurd h List.not_mem_nil), (fun _ h => absurd h List.not_mem_nil),
      by simp, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  set seedC := Costed.foldlC (seedOpenStepC O) vList (fun _ => false, [])
  obtain ⟨hseedCost, hseedPot, hinvSeed, _, hopenSeed⟩ :=
    seedOpenC_spec (adj := adjC.val) vList hinv0 (fun _ h => by cases h)
  change seedC.cost ≤ 5 * vList.length at hseedCost
  change bfsPot adjC.val seedC.val.1 [] seedC.val.2 =
      bfsPot adjC.val (fun _ => false) [] [] at hseedPot
  have hinvOpen : BFSInv ends O ε adjC.val true none (fun _ => none)
      seedC.val.1 [] seedC.val.2 [] :=
    ⟨hinvSeed.qNodup, hinvSeed.qSeen, hinvSeed.qRoot, fun _ v hOv => hopenSeed v (hvAll v) hOv,
      hinvSeed.stackOrder, hinvSeed.stackSub, hinvSeed.stackSeen, hinvSeed.stackLen,
      hinvSeed.rootSpec, hinvSeed.closed⟩
  set drainC := bfsDrainC adjC.val vList.length (seedC.val.1, [], seedC.val.2, [])
  obtain ⟨_, _, hdrainCost, root1, hinv1⟩ :=
    bfsDrainC_spec hadj vList.length hinvOpen
      ((Finset.card_le_univ _).trans (le_of_eq hvLen.symm))
  change drainC.cost + bfsPot adjC.val drainC.val.1 [] [] ≤
    bfsPot adjC.val seedC.val.1 [] seedC.val.2 at hdrainCost
  set phase2C := Costed.foldlC (bfsPhase2StepC adjC.val vList.length) vList
    (drainC.val.1, drainC.val.2.2.2)
  obtain ⟨hph2Cost, _, hallSeen, curRoot2, root2, hinv2⟩ :=
    bfsPhase2C_spec hadj (le_of_eq hvLen.symm) vList hinv1
  change phase2C.cost + bfsPot adjC.val phase2C.val.1 [] [] ≤
    bfsPot adjC.val drainC.val.1 [] [] + 3 * vList.length at hph2Cost
  have hstackOrder : StackOrder ends O phase2C.val.2 := hinv2.stackOrder
  have hForest : IsForest ends O (stackEdges phase2C.val.2) :=
    isForest_of_stackOrder hstackOrder
  have hsub : stackEdges phase2C.val.2 ⊆ ε := by
    intro e he
    simp only [stackEdges, List.mem_toFinset, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact hinv2.stackSub x hx
  have hSpans : Spans ends O ε (stackEdges phase2C.val.2) := by
    refine ⟨hsub, ?_⟩
    have hedge : ∀ e ∈ ε, ∃ a ∈ supp (stackEdges phase2C.val.2),
        relBd ends O a = relBd ends O (Pi.single e 1) := by
      intro e he
      by_cases hloop : (ends e).1 = (ends e).2
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [map_zero]
        funext v
        rw [relBd_apply]
        split_ifs
        · rfl
        · rw [Finset.sum_eq_single e]
          · simp [EndpointPairing.mark, hloop, F2.add_self]
          · intro b _ hbe; simp [hbe]
          · intro h; exact absurd (mem_univ e) h
      · have hbw : IsEdgeBetween ends e (ends e).1 (ends e).2 := ⟨hloop, Or.inl ⟨rfl, rfl⟩⟩
        have hseen1 : phase2C.val.1 (ends e).1 = true := hallSeen _ (hvAll _)
        have hadj1 : (e, (ends e).2) ∈ adjC.val (ends e).1 := (hadj.complete e he hloop).1
        obtain ⟨hseen2, hrootEq⟩ :=
          hinv2.closed (ends e).1 hseen1 (by simp) (by simp) e (ends e).2 hadj1
        have hr1 := hinv2.rootSpec (ends e).1 hseen1
        have hr2 := hinv2.rootSpec (ends e).2 hseen2
        rw [hrootEq] at hr2
        cases hrc : root2 (ends e).1 with
        | none =>
          rw [hrc] at hr1 hr2
          obtain ⟨a1, ha1, hrel1⟩ := hr1
          obtain ⟨a2, ha2, hrel2⟩ := hr2
          refine ⟨a1 + a2, Submodule.add_mem _ ha1 ha2, ?_⟩
          rw [map_add, hrel1, hrel2, relBd_single_edge hbw]
        | some r₀ =>
          rw [hrc] at hr1 hr2
          obtain ⟨_, hnO1, a1, ha1, hrel1⟩ := hr1
          obtain ⟨_, hnO2, a2, ha2, hrel2⟩ := hr2
          refine ⟨a1 + a2, Submodule.add_mem _ ha1 ha2, ?_⟩
          rw [map_add, hrel1, hrel2, relBd_single_edge hbw]
          simp only [hnO1, hnO2, ite_false]
          have hcan : (Pi.single r₀ (1 : F2) : V → F2) + Pi.single r₀ 1 = 0 := F2.vec_add_self _
          calc Pi.single r₀ 1 + Pi.single (ends e).1 1 +
                (Pi.single r₀ 1 + Pi.single (ends e).2 1)
              = (Pi.single r₀ 1 + Pi.single r₀ 1) +
                (Pi.single (ends e).1 1 + Pi.single (ends e).2 1) := by abel
            _ = Pi.single (ends e).1 1 + Pi.single (ends e).2 1 := by rw [hcan, zero_add]
    intro z hz
    have hz' : z = ∑ e ∈ ε, z e • Pi.single e (1 : F2) := by
      funext e
      by_cases he : e ∈ ε
      · rw [Finset.sum_apply, Finset.sum_eq_single e]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd he h
      · rw [hz e he, Finset.sum_apply]
        refine (Finset.sum_eq_zero fun b hb => ?_).symm
        have : e ≠ b := fun h => he (h ▸ hb)
        simp [this]
    choose! a ha hrel using hedge
    refine ⟨∑ e ∈ ε, z e • a e,
      Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (ha e he), ?_⟩
    conv_rhs => rw [hz']
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun e he => by rw [hrel e he]
  have hlen : phase2C.val.2.length ≤ Fintype.card V :=
    hinv2.stackLen.trans (Finset.card_le_univ _)
  have hcost : (bfsForestC ends O vList eList erased).cost ≤
      11 * Fintype.card V + 15 * Fintype.card E := by
    change adjC.cost + (seedC.cost + (drainC.cost + (phase2C.cost + 0))) ≤ _
    omega
  exact ⟨hstackOrder, hForest, hSpans, hlen, hcost⟩

/-! ### Stage 3: Reverse-BFS peeling and end-to-end linear-time ML decoder -/

omit [Fintype V] [Fintype E] in
theorem peelStepC_cost_le (O : V → Prop) [DecidablePred O]
    (st : (V → F2) × (E → F2)) (item : E × V × V) :
    (peelStepC O st item).cost ≤ 4 := by
  rcases st with ⟨σ, A⟩
  rcases item with ⟨e, w, u⟩
  unfold peelStepC
  by_cases h0 : σ w = 0
  · simp [h0]
  · by_cases hOu : O u <;> simp [h0, hOu]

omit [Fintype V] in
theorem peelStepC_val_eq {e : E} {w u : V} (hnOw : ¬ O w) (hbw : IsEdgeBetween ends e u w)
    (σ : V → F2) (A : E → F2) :
    (peelStepC O (σ, A) (e, w, u)).val =
      (σ + σ w • relBd ends O (Pi.single e 1), A + σ w • Pi.single e 1) := by
  dsimp only [peelStepC, Costed.op, Bind.bind, Pure.pure]
  by_cases h0 : σ w = 0
  · simp [h0]
  · have h1 : σ w = 1 := F2.eq_one_of_ne_zero h0
    simp only [h0, ite_false]
    by_cases hOu : O u
    · simp only [hOu, ite_true]
      refine Prod.ext ?_ ?_
      · funext v
        dsimp only
        rw [Pi.add_apply, Pi.smul_apply, relBd_single_edge hbw]
        simp only [hnOw, hOu, ite_true, ite_false, h1, one_smul, Pi.add_apply, Pi.zero_apply,
          zero_add]
        by_cases hvw : v = w
        · subst hvw; simp [h1, F2.add_self]
        · simp [hvw]
      · funext f
        dsimp only
        by_cases hfe : f = e
        · subst hfe; simp [h1]
        · simp [hfe]
    · simp only [hOu, ite_false]
      refine Prod.ext ?_ ?_
      · funext v
        dsimp only
        rw [Pi.add_apply, Pi.smul_apply, relBd_single_edge hbw]
        simp only [hnOw, hOu, ite_false, h1, one_smul, Pi.add_apply]
        by_cases hvw : v = w
        · subst hvw; simp [hbw.1.symm, h1, F2.add_self]
        · by_cases hvu : v = u
          · subst hvu; simp [hvw]
          · simp [hvw, hvu]
      · funext f
        dsimp only
        by_cases hfe : f = e
        · subst hfe; simp [h1]
        · simp [hfe]

omit [Fintype V] in
/-- Peeling `stack` in reverse BFS order executes an explicit `Peeling.Run` in
`≤ 5 * stack.length` operations. -/
theorem peelStackC_run :
    ∀ {stack : List (E × V × V)}, StackOrder ends O stack →
      ∀ (σ : V → F2) (A : E → F2),
      let res := Costed.foldlC (peelStepC O) stack (σ, A)
      Run ends O (stackEdges stack, σ, A) (∅, res.val.1, res.val.2) ∧
      res.cost ≤ 5 * stack.length
  | [], _, σ, A => ⟨Relation.ReflTransGen.refl, by simp [Costed.foldlC]⟩
  | (e, w, u) :: tail, h, σ, A => by
    have hleaf := h.head_isLeaf
    have hnotMem := h.head_not_mem
    have hval := peelStepC_val_eq (ends := ends) (O := O) h.1 h.2.1 σ A
    have herase : (stackEdges ((e, w, u) :: tail)).erase e = stackEdges tail := by
      rw [stackEdges_cons, Finset.erase_insert hnotMem]
    have hc1 := peelStepC_cost_le O (σ, A) (e, w, u)
    rcases hs1 : peelStepC O (σ, A) (e, w, u) with ⟨⟨σ1, A1⟩, cost1⟩
    rw [hs1] at hval hc1
    have hstep : Step ends O (stackEdges ((e, w, u) :: tail), σ, A)
        (stackEdges tail, σ1, A1) := by
      change (σ1, A1) = _ at hval
      rw [hval, ← herase]
      exact Step.peel hleaf
    obtain ⟨hrun, hcost⟩ := peelStackC_run h.2.2.2 σ1 A1
    refine ⟨?_, ?_⟩
    · simp only [Costed.foldlC, hs1]
      exact Relation.ReflTransGen.head hstep hrun
    · simp only [Costed.foldlC, hs1, List.length_cons]
      dsimp only at hc1 hcost ⊢
      omega

/-- **Theorems 1 and 2 of Delfosse–Zémor, computable linear-time form**: `decodeLinearC` runs in
at most `16 |V| + 15 |E|` elementary RAM operations, executes a valid peeling run on a BFS
spanning relative forest of the erasure `ε`, and returns a consistent correction inside `ε` for
every error `z ∈ supp ε`. -/
theorem decodeLinearC_spec (ends : E → V × V) (O : V → Prop) [DecidablePred O]
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) (σ : V → F2) :
    let ε : Finset E := univ.filter fun e => erased e = true
    let F : Finset E := stackEdges (bfsForestC ends O vList eList erased).val
    let res := decodeLinearC ends O vList eList erased σ
    IsForest ends O F ∧
    Spans ends O ε F ∧
    (∃ σ', Run ends O (F, σ, 0) (∅, σ', res.val)) ∧
    res.cost ≤ 16 * Fintype.card V + 15 * Fintype.card E ∧
    (∀ z ∈ supp ε, relBd ends O z = σ → res.val ∈ supp ε ∧ relBd ends O res.val = σ) := by
  obtain ⟨horder, hF, hS, hlen, hbfsCost⟩ :=
    bfsForestC_spec ends O hvNodup hvAll heNodup heAll erased
  obtain ⟨hrun, hpeelCost⟩ := peelStackC_run horder σ 0
  refine ⟨hF, hS, ⟨_, hrun⟩, ?_, fun z hz hσ => ?_⟩
  · change (bfsForestC ends O vList eList erased).cost +
      ((peelStackC O (bfsForestC ends O vList eList erased).val σ).cost + 0) ≤ _
    unfold peelStackC at *
    omega
  · subst hσ
    obtain ⟨-, hA, hAσ⟩ := (peeling_decoder hF hS hz).2.1 _ _ hrun
    exact ⟨hA, hAσ⟩

omit [Fintype V] in
/-- **Maximum-likelihood optimality of `decodeLinearC`** (Theorems 1 and 2 of Delfosse–Zémor):
the computable linear-time BFS-peeling decoder succeeds on at least as many errors in `ε` (up to
stabilizers `S ≤ ker (relBd ends O)`) as any decoder `D`. -/
theorem decodeLinearC_isML (ends : E → V × V) (O : V → Prop) [DecidablePred O]
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) {S : Submodule F2 (E → F2)} (hS : S ≤ LinearMap.ker (relBd ends O))
    (D : (V → F2) → (E → F2)) :
    let ε : Finset E := univ.filter fun e => erased e = true
    ErasureML.success (supp ε).toAddSubgroup S.toAddSubgroup (relBd ends O).toAddMonoidHom D ≤
    ErasureML.success (supp ε).toAddSubgroup S.toAddSubgroup (relBd ends O).toAddMonoidHom
      (fun σ => (decodeLinearC ends O vList eList erased σ).val) := by
  let _ : Fintype V := ⟨vList.toFinset, fun v => List.mem_toFinset.2 (hvAll v)⟩
  obtain ⟨horder, hF, hS', _, _⟩ :=
    bfsForestC_spec ends O hvNodup hvAll heNodup heAll erased
  exact peeling_isML hF hS' hS (fun σ _ => ⟨_, (peelStackC_run horder σ 0).1⟩) D

end Proofs

end Peeling
