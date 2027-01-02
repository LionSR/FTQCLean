/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.PeelingRun
import FTQCLean.Binary.UnionFind.Radius

/-!
# Computable Union–Find decoder with union-by-size and O((|V| + |E|) log(|V| + |E|)) runtime

This file implements **Algorithm 2 of Delfosse–Nickerson** (arXiv:1709.06218v3) as a **100%
computable** `Costed` RAM algorithm `UnionFind.decodeUFC` on any finite graph `(V, E, ends)` with
open boundary vertices `O : V → Prop` (`[DecidablePred O]`):

1. **Disjoint-set forest with union-by-size** (`UFState`, `findC`, `unionC`): maintains clusters
   of the subdivided graph `V ⊕ E` (vertices `Sum.inl v` and edge midpoints `Sum.inr e`) with
   parent pointers `par`, cluster sizes `sz`, syndrome parities `parity`, open-boundary flags
   `hasOpen`, and `O(1)`-mergeable binary join trees (`BTree (E × Bool)`) of cluster boundary
   half-edges. Union-by-size guarantees `2 * sz x ≤ sz (par x)` for every non-root `x`, so every
   `findC` reaches its root in `≤ Nat.log 2 (|V| + |E|) + 1` steps.
2. **Synchronous cluster growth** (`ufGrowC`): initializes with all erased half-edges
   `initHalves ε` and iterates synchronous growth rounds. Each round drains the `BTree` boundary
   of every odd cluster (resetting it to `.nil`, so each boundary token and union join node is
   drained at most once overall), marks newly grown half-edges `grown := true`, fuses their
   endpoints with `unionC`, and passes the touched cluster roots to the next round.
3. **Exact equivalence to `UnionFind.ufErasure`**: every round computes the exact mathematical
   growth operator `UnionFind.grow ends O σ`, reaching the fixed point
   `UnionFind.finalHalves ends O σ ε` and exact grown erasure `UnionFind.ufErasure ends O σ ε`.
4. **End-to-end decoder** (`UnionFind.decodeUFC`): composes `ufGrowC` with the linear-time
   computable BFS-peeling decoder `Peeling.decodeLinearC`
   (`FTQCLean/Binary/UnionFind/PeelingRun.lean`), achieving `O((|V| + |E|) (log₂(|V| + |E|) + 1))`
   RAM complexity and inheriting all correction guarantees of `UnionFind.uf_corrects`.

Source: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
codes*, arXiv:1709.06218v3 (Quantum 5, 595 (2021)), Algorithms 1 and 2, Theorem 1.
-/

open Finset Peeling

namespace UnionFind

/-! ### `O(1)`-mergeable boundary trees -/

/-- Binary join tree for `O(1)` union of cluster boundary half-edge sets. -/
inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

namespace BTree

/-- Number of constructors (excluding `.nil`) in a boundary tree. -/
def size {α : Type} : BTree α → ℕ
  | .nil => 0
  | .leaf _ => 1
  | .node l r => l.size + r.size + 1

/-- Membership of an element as a leaf of a boundary tree. -/
def Mem {α : Type} (x : α) : BTree α → Prop
  | .nil => False
  | .leaf a => x = a
  | .node l r => Mem x l ∨ Mem x r

/-- Drain all ungrown half-edges from a boundary tree, marking each newly grown half-edge
`grown h := true` and pushing it onto `acc`. -/
def drainC {E : Type} [DecidableEq E] :
    BTree (E × Bool) → (E × Bool → Bool) × List (E × Bool) →
      Costed ((E × Bool → Bool) × List (E × Bool))
  | .nil, st => pure st
  | .leaf h, (grown, acc) => do
    let g ← Costed.op (grown h)
    if g then
      pure (grown, acc)
    else
      let grown' ← Costed.op (fun x => if x = h then true else grown x)
      let acc' ← Costed.op (h :: acc)
      pure (grown', acc')
  | .node l r, st => do
    let st1 ← drainC l st
    let st2 ← drainC r st1
    Costed.op st2

theorem drainC_cost_le {E : Type} [DecidableEq E] (t : BTree (E × Bool))
    (st : (E × Bool → Bool) × List (E × Bool)) :
    (drainC t st).cost ≤ 3 * t.size := by
  induction t generalizing st with
  | nil => simp [drainC, size]
  | leaf h =>
    rcases st with ⟨grown, acc⟩
    dsimp only [drainC, size, Costed.op, Bind.bind, Pure.pure]
    by_cases hg : grown h <;> simp [hg]
  | node l r ihl ihr =>
    have h1 := ihl st
    rcases hs1 : drainC l st with ⟨st1, c1⟩
    rw [hs1] at h1
    have h2 := ihr st1
    rcases hs2 : drainC r st1 with ⟨st2, c2⟩
    rw [hs2] at h2
    dsimp only [drainC, size, Costed.op, Bind.bind, Pure.pure]
    rw [hs1, hs2]
    dsimp only at h1 h2 ⊢
    omega

theorem drainC_spec {E : Type} [DecidableEq E] (t : BTree (E × Bool))
    (grown : E × Bool → Bool) (acc : List (E × Bool)) :
    let res := drainC t (grown, acc)
    (∀ h, res.val.1 h = true ↔ grown h = true ∨ Mem h t) ∧
    (∀ h, h ∈ res.val.2 ↔ h ∈ acc ∨ (Mem h t ∧ grown h = false)) ∧
    (∀ h ∈ res.val.2, h ∉ acc → Mem h t ∧ grown h = false) ∧
    (acc.Nodup → (∀ h ∈ acc, grown h = true) →
      res.val.2.Nodup ∧ (∀ h ∈ res.val.2, res.val.1 h = true)) := by
  induction t generalizing grown acc with
  | nil =>
    refine ⟨fun h => by simp [drainC, Mem], fun h => by simp [drainC, Mem],
      fun h hm hna => absurd hm hna, fun hnd hga => ⟨hnd, hga⟩⟩
  | leaf a =>
    by_cases hg : grown a = true
    · dsimp only [drainC, Costed.op, Bind.bind, Pure.pure]
      simp only [hg, ite_true]
      refine ⟨fun h => ?_, fun h => ?_, fun h hm hna => absurd hm hna, fun hnd hga => ⟨hnd, hga⟩⟩
      · simp only [Mem]
        exact ⟨Or.inl, fun hr => hr.elim id (fun ha => ha ▸ hg)⟩
      · simp only [Mem]
        exact ⟨Or.inl, fun hr => hr.elim id (fun ⟨ha, hf⟩ => by rw [ha, hg] at hf; cases hf)⟩
    · have hgf : grown a = false := Bool.eq_false_iff.2 hg
      dsimp only [drainC, Costed.op, Bind.bind, Pure.pure]
      simp only [hgf, Bool.false_eq_true, ite_false]
      refine ⟨fun h => ?_, fun h => ?_, fun h hm hna => ?_, fun hnd hga => ?_⟩
      · simp only [Mem]
        by_cases hha : h = a <;> simp [hha]
      · simp only [Mem, List.mem_cons]
        constructor
        · rintro (rfl | hm)
          · exact Or.inr ⟨rfl, hgf⟩
          · exact Or.inl hm
        · rintro (hm | ⟨rfl, _⟩)
          · exact Or.inr hm
          · exact Or.inl rfl
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨rfl, hgf⟩
        · exact absurd hm hna
      · refine ⟨List.nodup_cons.2 ⟨fun ha => hg (hga a ha), hnd⟩, fun h hm => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · simp
        · by_cases hha : h = a <;> simp [hha, hga h hm]
  | node l r ihl ihr =>
    obtain ⟨hg1, ha1, hnew1, hnd1⟩ := ihl grown acc
    rcases hs1 : drainC l (grown, acc) with ⟨⟨g1, a1⟩, c1⟩
    rw [hs1] at hg1 ha1 hnew1 hnd1
    obtain ⟨hg2, ha2, hnew2, hnd2⟩ := ihr g1 a1
    rcases hs2 : drainC r (g1, a1) with ⟨⟨g2, a2⟩, c2⟩
    rw [hs2] at hg2 ha2 hnew2 hnd2
    have hval : (drainC (.node l r) (grown, acc)).val = (g2, a2) := by
      dsimp only [drainC, Costed.op, Bind.bind, Pure.pure]
      rw [hs1, hs2]
    dsimp only
    rw [hval]
    refine ⟨fun h => ?_, fun h => ?_, fun h hm hna => ?_, fun hnd hga => ?_⟩
    · simp only [Mem, hg2, hg1, or_assoc]
    · simp only [Mem]
      rw [ha2, ha1]
      constructor
      · rintro ((hm | ⟨hl, hgf⟩) | ⟨hr, hg1f⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨Or.inl hl, hgf⟩
        · have hgf : grown h = false := by
            cases hgv : grown h
            · rfl
            · exfalso
              have : g1 h = true := (hg1 h).2 (Or.inl hgv)
              rw [this] at hg1f; cases hg1f
          exact Or.inr ⟨Or.inr hr, hgf⟩
      · rintro (hm | ⟨hl | hr, hgf⟩)
        · exact Or.inl (Or.inl hm)
        · exact Or.inl (Or.inr ⟨hl, hgf⟩)
        · by_cases hl : Mem h l
          · exact Or.inl (Or.inr ⟨hl, hgf⟩)
          · refine Or.inr ⟨hr, ?_⟩
            cases hgv : g1 h
            · rfl
            · exfalso
              rcases (hg1 h).1 hgv with hg0 | hl'
              · rw [hgf] at hg0; cases hg0
              · exact hl hl'
    · rcases (ha2 h).1 hm with ha1m | ⟨hr, hg1f⟩
      · have := hnew1 h ha1m hna
        exact ⟨Or.inl this.1, this.2⟩
      · have hgf : grown h = false := by
          cases hgv : grown h
          · rfl
          · exfalso
            have : g1 h = true := (hg1 h).2 (Or.inl hgv)
            rw [this] at hg1f; cases hg1f
        exact ⟨Or.inr hr, hgf⟩
    · obtain ⟨hnda1, hga1⟩ := hnd1 hnd hga
      exact hnd2 hnda1 hga1

end BTree

/-! ### Computable Union–Find algorithm -/

section Computable

variable {V E : Type}

/-- State of the Union–Find cluster-growth data structure on the subdivided graph `V ⊕ E`. -/
structure UFState (V E : Type) where
  par : (V ⊕ E) → (V ⊕ E)
  sz : (V ⊕ E) → ℕ
  parity : (V ⊕ E) → F2
  hasOpen : (V ⊕ E) → Bool
  bdry : (V ⊕ E) → BTree (E × Bool)
  grown : E × Bool → Bool

/-- Walk parent pointers up to `fuel` hops to locate the cluster root (`≤ fuel` ops). -/
def findAuxC [DecidableEq V] [DecidableEq E] (par : (V ⊕ E) → (V ⊕ E)) :
    ℕ → (V ⊕ E) → Costed (V ⊕ E)
  | 0, x => pure x
  | fuel + 1, x => do
    let p ← Costed.op (par x)
    if p = x then
      pure x
    else
      findAuxC par fuel p

/-- Merge two distinct cluster roots `r₁, r₂` by size in `O(1)` (`≤ 8` ops). -/
def unionRootsC [DecidableEq V] [DecidableEq E] (st : UFState V E) (r₁ r₂ : V ⊕ E) :
    Costed (UFState V E × (V ⊕ E)) := do
  if r₁ = r₂ then
    Costed.op (st, r₁)
  else
    let s1 ← Costed.op (st.sz r₁)
    let s2 ← Costed.op (st.sz r₂)
    let p1 ← Costed.op (st.parity r₁)
    let p2 ← Costed.op (st.parity r₂)
    let o1 ← Costed.op (st.hasOpen r₁)
    let o2 ← Costed.op (st.hasOpen r₂)
    let b1 ← Costed.op (st.bdry r₁)
    let b2 ← Costed.op (st.bdry r₂)
    if s1 ≤ s2 then
      pure ({ st with
        par := fun x => if x = r₁ then r₂ else st.par x
        sz := fun x => if x = r₂ then s1 + s2 else st.sz x
        parity := fun x => if x = r₂ then p1 + p2 else st.parity x
        hasOpen := fun x => if x = r₂ then o1 || o2 else st.hasOpen x
        bdry := fun x => if x = r₂ then .node b2 b1 else st.bdry x }, r₂)
    else
      pure ({ st with
        par := fun x => if x = r₂ then r₁ else st.par x
        sz := fun x => if x = r₁ then s1 + s2 else st.sz x
        parity := fun x => if x = r₁ then p1 + p2 else st.parity x
        hasOpen := fun x => if x = r₁ then o1 || o2 else st.hasOpen x
        bdry := fun x => if x = r₁ then .node b1 b2 else st.bdry x }, r₁)

/-- Initialize boundary trees on all nodes of `V ⊕ E` from `eList` in one linear pass. -/
def initBdryStepC (ends : E → V × V) [DecidableEq V] [DecidableEq E]
    (bdry : (V ⊕ E) → BTree (E × Bool)) (e : E) : Costed ((V ⊕ E) → BTree (E × Bool)) := do
  let uv ← Costed.op (ends e)
  let b1 ← Costed.op (fun x =>
    if x = .inl uv.1 then .node (.leaf (e, false)) (bdry x) else bdry x)
  let b2 ← Costed.op (fun x =>
    if x = .inl uv.2 then .node (.leaf (e, true)) (b1 x) else b1 x)
  Costed.op (fun x =>
    if x = .inr e then .node (.leaf (e, false)) (.leaf (e, true)) else b2 x)

/-- Fuse the two endpoints of a half-edge `h` in `UFState`. -/
def fuseHalfC (ends : E → V × V) [DecidableEq V] [DecidableEq E] (findFuel : ℕ)
    (st : UFState V E) (h : E × Bool) : Costed (UFState V E × (V ⊕ E)) := do
  let v ← Costed.op (endOf ends h)
  let r1 ← findAuxC st.par findFuel (.inl v)
  let r2 ← findAuxC st.par findFuel (.inr h.1)
  unionRootsC st r1 r2

/-- One initialization step for an edge `e`: if `erased e`, mark both halves grown and fuse them. -/
def initEdgeStepC (ends : E → V × V) (erased : E → Bool) [DecidableEq V] [DecidableEq E]
    (findFuel : ℕ) (st : UFState V E) (e : E) : Costed (UFState V E) := do
  let b ← Costed.op (erased e)
  if b then
    let st1 ← Costed.op { st with grown := fun h => if h.1 = e then true else st.grown h }
    let (st2, _) ← fuseHalfC ends findFuel st1 (e, false)
    let (st3, _) ← fuseHalfC ends findFuel st2 (e, true)
    pure st3
  else
    pure st

/-- Step A of one synchronous growth round: for a candidate node `c`, if its cluster is odd,
drain its boundary tree into `roundEdges` and clear `bdry r` to `.nil`. -/
def growCandidateC [DecidableEq V] [DecidableEq E] (findFuel : ℕ)
    (acc : UFState V E × List (E × Bool)) (c : V ⊕ E) :
    Costed (UFState V E × List (E × Bool)) := do
  let (st, edges) := acc
  let r ← findAuxC st.par findFuel c
  let ho ← Costed.op (st.hasOpen r)
  let pr ← Costed.op (st.parity r)
  if ho then
    pure (st, edges)
  else if pr = 1 then
    let t ← Costed.op (st.bdry r)
    let (grown', edges') ← BTree.drainC t (st.grown, edges)
    let st' ← Costed.op { st with
      grown := grown'
      bdry := fun x => if x = r then .nil else st.bdry x }
    pure (st', edges')
  else
    pure (st, edges)

/-- Step B of one synchronous growth round: fuse the endpoints of one newly grown half-edge `h`
and push the resulting root onto `nextCands`. -/
def fuseStepC (ends : E → V × V) [DecidableEq V] [DecidableEq E] (findFuel : ℕ)
    (acc : UFState V E × List (V ⊕ E)) (h : E × Bool) :
    Costed (UFState V E × List (V ⊕ E)) := do
  let (st, cands) := acc
  let (st', w) ← fuseHalfC ends findFuel st h
  let cands' ← Costed.op (w :: cands)
  pure (st', cands')

/-- Iterate synchronous Union–Find growth rounds until no half-edge grows (at most `rounds`
rounds). -/
def ufGrowLoopC (ends : E → V × V) [DecidableEq V] [DecidableEq E] (findFuel : ℕ) :
    ℕ → UFState V E → List (V ⊕ E) → Costed (UFState V E)
  | 0, st, _ => pure st
  | rounds + 1, st, cands => do
    let (st1, roundEdges) ← Costed.foldlC (growCandidateC findFuel) cands (st, [])
    match roundEdges with
    | [] => pure st1
    | _ :: _ => do
      let (st2, nextCands) ← Costed.foldlC (fuseStepC ends findFuel) roundEdges (st1, [])
      ufGrowLoopC ends findFuel rounds st2 nextCands

/-- **Computable Union–Find cluster growth** (Algorithm 2, growth stage): computes the exact
grown-erasure indicator `E → Bool` matching `UnionFind.ufErasure ends O σ ε`. -/
def ufGrowC (ends : E → V × V) (O : V → Prop) [DecidablePred O] [DecidableEq V] [DecidableEq E]
    (vList : List V) (eList : List E) (erased : E → Bool) (σ : V → F2) :
    Costed (E → Bool) := do
  let nNodes := vList.length + eList.length
  let findFuel := Nat.log 2 nNodes + 1
  let bdry0 ← Costed.foldlC (initBdryStepC ends) eList (fun _ => .nil)
  let st0 : UFState V E := {
    par := id
    sz := fun _ => 1
    parity := Sum.elim σ (fun _ => 0)
    hasOpen := Sum.elim (fun v => decide (O v)) (fun _ => false)
    bdry := bdry0
    grown := fun _ => false }
  let stInit ← Costed.foldlC (initEdgeStepC ends erased findFuel) eList st0
  let cands0 ← Costed.op (vList.map Sum.inl)
  let stFinal ← ufGrowLoopC ends findFuel (2 * eList.length + 1) stInit cands0
  Costed.op (fun e => stFinal.grown (e, false) && stFinal.grown (e, true))

/-- **End-to-end computable Union–Find decoder** (Algorithm 2 of Delfosse–Nickerson + linear-time
BFS peeling of Delfosse–Zémor): grows clusters in `O((|V| + |E|) (log₂(|V| + |E|) + 1))` RAM ops
and peels the resulting grown erasure in `≤ 16 |V| + 15 |E|` RAM ops. -/
def decodeUFC (ends : E → V × V) (O : V → Prop) [DecidablePred O] [DecidableEq V] [DecidableEq E]
    (vList : List V) (eList : List E) (erased : E → Bool) (σ : V → F2) :
    Costed (E → F2) := do
  let ufErased ← ufGrowC ends O vList eList erased σ
  Peeling.decodeLinearC ends O vList eList ufErased σ

end Computable

/-! ### Correctness and `O((|V| + |E|) log(|V| + |E|))` complexity proofs -/

section Proofs

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-- The set of grown half-edges represented by `st.grown`. -/
def grownSet (grown : E × Bool → Bool) : Finset (E × Bool) :=
  univ.filter fun h => grown h = true

/-- Whether half-edge `h` is incident to node `p` in the subdivided graph `V ⊕ E`. -/
def Incident (ends : E → V × V) (h : E × Bool) (p : V ⊕ E) : Prop :=
  p = .inl (endOf ends h) ∨ p = .inr h.1

/-- Union–Find data-structure invariant on `V ⊕ E` relative to the half-edge set `H = grownSet`. -/
structure DSUInv (ends : E → V × V) (O : V → Prop) [DecidablePred O] (σ : V → F2)
    (H : Finset (E × Bool)) (rep : (V ⊕ E) → (V ⊕ E)) (st : UFState V E) : Prop where
  rep_idem : ∀ x, rep (rep x) = rep x
  par_eq_iff : ∀ x, st.par x = x ↔ rep x = x
  rep_par : ∀ x, rep (st.par x) = rep x
  sz_pos : ∀ x, 1 ≤ st.sz x
  sz_le : ∀ x, st.sz x ≤ Fintype.card (V ⊕ E)
  sz_root : ∀ r, rep r = r → st.sz r = (univ.filter fun x => rep x = r).card
  sz_double : ∀ x, st.par x ≠ x → 2 * st.sz x ≤ st.sz (st.par x)
  reach_iff : ∀ x y, rep x = rep y ↔ (halfGraph ends H).Reachable x y
  parity_root : ∀ r, rep r = r →
    st.parity r = ∑ v ∈ univ.filter (fun v => rep (.inl v) = r), σ v
  open_root : ∀ r, rep r = r →
    (st.hasOpen r = true ↔ ∃ v, rep (.inl v) = r ∧ O v)
  bdry_sound : ∀ r, rep r = r → ∀ h, BTree.Mem h (st.bdry r) →
    ∃ p, rep p = r ∧ Incident ends h p
  bdry_complete : ∀ r, rep r = r → ∀ h p, rep p = r → Incident ends h p →
    st.grown h = false → BTree.Mem h (st.bdry r)

/-- Potential bounding all remaining boundary-tree draining and union operations:
sum of `BTree.size` over current roots plus the number of current roots. -/
def ufPot (rep : (V ⊕ E) → (V ⊕ E)) (st : UFState V E) : ℕ :=
  (∑ r ∈ univ.filter (fun x => rep x = x), (st.bdry r).size) +
  (univ.filter fun x => rep x = x).card

/-- `findAuxC` reaches the root `rep x` whenever `2^fuel * sz x > N`, in `≤ fuel` ops. -/
theorem findAuxC_spec {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E} {σ}
    (hinv : DSUInv ends O σ H rep st) :
    ∀ (fuel : ℕ) (x : V ⊕ E),
      Fintype.card (V ⊕ E) < 2 ^ fuel * st.sz x →
      (findAuxC st.par fuel x).val = rep x ∧ (findAuxC st.par fuel x).cost ≤ fuel
  | 0, x, hlt => by
    have hle := hinv.sz_le x
    simp only [pow_zero, one_mul] at hlt
    omega
  | fuel + 1, x, hlt => by
    dsimp only [findAuxC, Costed.op, Bind.bind, Pure.pure]
    by_cases hp : st.par x = x
    · simp only [hp, ite_true]
      exact ⟨((hinv.par_eq_iff x).1 hp).symm, by omega⟩
    · simp only [hp, ite_false]
      have hdbl := hinv.sz_double x hp
      have hlt' : Fintype.card (V ⊕ E) < 2 ^ fuel * st.sz (st.par x) := by
        calc Fintype.card (V ⊕ E) < 2 ^ (fuel + 1) * st.sz x := hlt
          _ = 2 ^ fuel * (2 * st.sz x) := by ring
          _ ≤ 2 ^ fuel * st.sz (st.par x) := Nat.mul_le_mul_left _ hdbl
      obtain ⟨hval, hcost⟩ := findAuxC_spec hinv fuel (st.par x) hlt'
      exact ⟨hval.trans (hinv.rep_par x), by omega⟩

theorem findAuxC_spec_log {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E} {σ}
    (hinv : DSUInv ends O σ H rep st) (x : V ⊕ E) :
    let fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    (findAuxC st.par fuel x).val = rep x ∧ (findAuxC st.par fuel x).cost ≤ fuel := by
  refine findAuxC_spec hinv (Nat.log 2 (Fintype.card (V ⊕ E)) + 1) x ?_
  have h1 : Fintype.card (V ⊕ E) < 2 ^ (Nat.log 2 (Fintype.card (V ⊕ E)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 := hinv.sz_pos x
  calc Fintype.card (V ⊕ E) < 2 ^ (Nat.log 2 (Fintype.card (V ⊕ E)) + 1) * 1 := by simpa using h1
    _ ≤ 2 ^ (Nat.log 2 (Fintype.card (V ⊕ E)) + 1) * st.sz x := Nat.mul_le_mul_left _ h2

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem reachable_mono_halfGraph {H H' : Finset (E × Bool)} (hsub : H ⊆ H') {x y : V ⊕ E}
    (hr : (halfGraph ends H).Reachable x y) : (halfGraph ends H').Reachable x y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    obtain ⟨h', hh', hpair⟩ := hab
    have hadj : (halfGraph ends H').Adj a b := ⟨h', hsub hh', hpair⟩
    exact hadj.reachable.trans ih

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem reachable_insert_halfGraph {H : Finset (E × Bool)} {h : E × Bool} {x y : V ⊕ E} :
    (halfGraph ends (insert h H)).Reachable x y ↔
      (halfGraph ends H).Reachable x y ∨
      ((halfGraph ends H).Reachable x (.inl (endOf ends h)) ∧
        (halfGraph ends H).Reachable (.inr h.1) y) ∨
      ((halfGraph ends H).Reachable x (.inr h.1) ∧
        (halfGraph ends H).Reachable (.inl (endOf ends h)) y) := by
  constructor
  · intro hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      obtain ⟨h', hh', hpair⟩ := hab
      rw [mem_insert] at hh'
      have hstep : (halfGraph ends H).Reachable a b ∨
          ((halfGraph ends H).Reachable a (.inl (endOf ends h)) ∧
            (halfGraph ends H).Reachable (.inr h.1) b) ∨
          ((halfGraph ends H).Reachable a (.inr h.1) ∧
            (halfGraph ends H).Reachable (.inl (endOf ends h)) b) := by
        rcases hh' with rfl | hh'
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩)
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩)
        · have hadj : (halfGraph ends H).Adj a b := ⟨h', hh', hpair⟩
          exact Or.inl hadj.reachable
      rcases hstep with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases ih with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl (h1.trans h3)
      · exact Or.inr (Or.inl ⟨h1.trans h3, h4⟩)
      · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, h2.trans h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h4⟩)
      · exact Or.inl (h1.trans h4)
      · exact Or.inr (Or.inr ⟨h1, h2.trans h3⟩)
      · exact Or.inl (h1.trans h4)
      · exact Or.inr (Or.inr ⟨h1, h4⟩)
  · have hadj : (halfGraph ends (insert h H)).Adj (.inl (endOf ends h)) (.inr h.1) :=
      adj_of_mem (mem_insert_self h H)
    rintro (hr | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reachable_mono_halfGraph (subset_insert h H) hr
    · exact (reachable_mono_halfGraph (subset_insert h H) h1).trans
        (hadj.reachable.trans (reachable_mono_halfGraph (subset_insert h H) h2))
    · exact (reachable_mono_halfGraph (subset_insert h H) h1).trans
        (hadj.symm.reachable.trans (reachable_mono_halfGraph (subset_insert h H) h2))

omit [Fintype V] [Fintype E] in
theorem unionRootsC_cost_le (st : UFState V E) (r₁ r₂ : V ⊕ E) :
    (unionRootsC st r₁ r₂).cost ≤ 8 := by
  dsimp only [unionRootsC, Costed.op, Bind.bind, Pure.pure]
  by_cases h : r₁ = r₂
  · simp [h]
  · simp only [h, ite_false]
    by_cases hs : st.sz r₁ ≤ st.sz r₂ <;> simp [hs]

/-- Auxiliary lemma for `unionRoots_merge_spec`: preserves `parity_root`, `open_root`,
`bdry_sound`, and `bdry_complete` when attaching root `a` under root `b`. -/
private theorem unionRoots_merge_meta {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)}
    {st : UFState V E} {σ : V → F2} (hinv : DSUInv ends O σ H rep st)
    (a b : V ⊕ E) (ha : rep a = a) (hb : rep b = b) (hab : a ≠ b)
    (pNew : F2) (hparEq : pNew = st.parity a + st.parity b)
    (oNew : Bool) (hopenEq : oNew = (st.hasOpen a || st.hasOpen b))
    (st' : UFState V E)
    (hpar' : st'.parity = fun x => if x = b then pNew else st.parity x)
    (hopen' : st'.hasOpen = fun x => if x = b then oNew else st.hasOpen x)
    (hbdry' : st'.bdry = fun x => if x = b then .node (st.bdry b) (st.bdry a) else st.bdry x)
    (hgrown' : st'.grown = st.grown) :
    let rep' : (V ⊕ E) → (V ⊕ E) := fun x => if rep x = a then b else rep x
    (∀ r, rep' r = r → st'.parity r = ∑ v ∈ univ.filter (fun v => rep' (.inl v) = r), σ v) ∧
    (∀ r, rep' r = r → (st'.hasOpen r = true ↔ ∃ v, rep' (.inl v) = r ∧ O v)) ∧
    (∀ r, rep' r = r → ∀ h', BTree.Mem h' (st'.bdry r) →
      ∃ p, rep' p = r ∧ Incident ends h' p) ∧
    (∀ r, rep' r = r → ∀ h' p, rep' p = r → Incident ends h' p →
      st'.grown h' = false → BTree.Mem h' (st'.bdry r)) := by
  dsimp only
  set rep' : (V ⊕ E) → (V ⊕ E) := fun x => if rep x = a then b else rep x
  have hrootMeta : ∀ r, rep' r = r → r ≠ a ∧ rep r = r := by
    intro r hr
    have hra : r ≠ a := fun h => by subst h; simp [rep', ha, hab.symm] at hr
    have hrr : rep r = r := by
      simp only [rep'] at hr
      split_ifs at hr with h
      · subst hr; exact hb
      · exact hr
    exact ⟨hra, hrr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hra, hrr⟩ := hrootMeta r hr
    rw [hpar']
    by_cases hrb : r = b
    · rw [hrb]
      simp only [ite_true, hparEq, hinv.parity_root a ha, hinv.parity_root b hb]
      have hdv : Disjoint (univ.filter fun v : V => rep (.inl v) = a)
          (univ.filter fun v : V => rep (.inl v) = b) :=
        Finset.disjoint_filter.2 fun v _ h1 h2 => hab (h1.symm.trans h2)
      rw [← Finset.sum_union hdv]
      congr 1; ext v
      simp only [mem_filter, mem_univ, true_and, mem_union]
      by_cases hv : rep (.inl v) = a <;> simp [hv]
    · simp only [hrb, ite_false, hinv.parity_root r hrr]
      congr 1; ext v
      simp only [mem_filter, mem_univ, true_and]
      by_cases hv : rep (.inl v) = a
      · simp [hv, Ne.symm hrb, Ne.symm hra]
      · simp [hv]
  · intro r hr
    obtain ⟨hra, hrr⟩ := hrootMeta r hr
    rw [hopen']
    by_cases hrb : r = b
    · rw [hrb]
      simp only [ite_true, hopenEq, Bool.or_eq_true, hinv.open_root a ha, hinv.open_root b hb]
      constructor
      · rintro (⟨v, hv, hOv⟩ | ⟨v, hv, hOv⟩)
        · exact ⟨v, by simp [hv], hOv⟩
        · exact ⟨v, by simp [hv, hab.symm], hOv⟩
      · rintro ⟨v, hv, hOv⟩
        by_cases hva : rep (.inl v) = a
        · exact Or.inl ⟨v, hva, hOv⟩
        · simp only [hva, ite_false] at hv
          exact Or.inr ⟨v, hv, hOv⟩
    · simp only [hrb, ite_false, hinv.open_root r hrr]
      constructor
      · rintro ⟨v, hv, hOv⟩
        exact ⟨v, by simp [hv, hra], hOv⟩
      · rintro ⟨v, hv, hOv⟩
        split_ifs at hv with hva
        · exact absurd hv.symm hrb
        · exact ⟨v, hv, hOv⟩
  · intro r hr h' hm
    obtain ⟨hra, hrr⟩ := hrootMeta r hr
    rw [hbdry'] at hm
    by_cases hrb : r = b
    · rw [hrb] at hm ⊢
      simp only [ite_true, BTree.Mem] at hm
      rcases hm with hm | hm
      · obtain ⟨p, hp, hinc⟩ := hinv.bdry_sound b hb h' hm
        exact ⟨p, by simp [hp, hab.symm], hinc⟩
      · obtain ⟨p, hp, hinc⟩ := hinv.bdry_sound a ha h' hm
        exact ⟨p, by simp [hp], hinc⟩
    · simp only [hrb, ite_false] at hm
      obtain ⟨p, hp, hinc⟩ := hinv.bdry_sound r hrr h' hm
      exact ⟨p, by simp [hp, hra], hinc⟩
  · intro r hr h' p hp hinc hgf
    obtain ⟨_, hrr⟩ := hrootMeta r hr
    rw [hbdry']; rw [hgrown'] at hgf
    by_cases hrb : r = b
    · rw [hrb] at hp ⊢
      simp only [ite_true, BTree.Mem]
      by_cases hpa : rep p = a
      · exact Or.inr (hinv.bdry_complete a ha h' p hpa hinc hgf)
      · simp only [hpa, ite_false] at hp
        exact Or.inl (hinv.bdry_complete b hb h' p hp hinc hgf)
    · simp only [hrb, ite_false]
      split_ifs at hp with hpa
      · exact absurd hp.symm hrb
      · exact hinv.bdry_complete r hrr h' p hp hinc hgf

/-- Helper for `unionRootsC_spec`: attaching smaller root `a` under larger root `b` preserves
`DSUInv` for `insert h H` and does not increase `ufPot`. -/
theorem unionRoots_merge_spec {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E}
    {σ : V → F2} (hinv : DSUInv ends O σ H rep st) (h : E × Bool) (a b : V ⊕ E)
    (ha : rep a = a) (hb : rep b = b) (hab : a ≠ b) (hsz : st.sz a ≤ st.sz b)
    (hpair : (a = rep (.inl (endOf ends h)) ∧ b = rep (.inr h.1)) ∨
      (a = rep (.inr h.1) ∧ b = rep (.inl (endOf ends h)))) :
    let r₁ := rep (.inl (endOf ends h))
    let r₂ := rep (.inr h.1)
    let st' : UFState V E := { st with
      par := fun x => if x = a then b else st.par x
      sz := fun x => if x = b then st.sz r₁ + st.sz r₂ else st.sz x
      parity := fun x => if x = b then st.parity r₁ + st.parity r₂ else st.parity x
      hasOpen := fun x => if x = b then st.hasOpen r₁ || st.hasOpen r₂ else st.hasOpen x
      bdry := fun x => if x = b then .node (st.bdry b) (st.bdry a) else st.bdry x }
    let rep' : (V ⊕ E) → (V ⊕ E) := fun x => if rep x = a then b else rep x
    rep' (.inl (endOf ends h)) = b ∧
    rep' (.inr h.1) = b ∧
    (∀ x, rep' x = rep x ∨ rep' x = b) ∧
    ufPot rep' st' ≤ ufPot rep st ∧
    DSUInv ends O σ (insert h H) rep' st' := by
  dsimp only
  set r₁ := rep (.inl (endOf ends h))
  set r₂ := rep (.inr h.1)
  set st' : UFState V E := { st with
    par := fun x => if x = a then b else st.par x
    sz := fun x => if x = b then st.sz r₁ + st.sz r₂ else st.sz x
    parity := fun x => if x = b then st.parity r₁ + st.parity r₂ else st.parity x
    hasOpen := fun x => if x = b then st.hasOpen r₁ || st.hasOpen r₂ else st.hasOpen x
    bdry := fun x => if x = b then .node (st.bdry b) (st.bdry a) else st.bdry x }
  set rep' : (V ⊕ E) → (V ⊕ E) := fun x => if rep x = a then b else rep x
  have hszEq : st.sz r₁ + st.sz r₂ = st.sz a + st.sz b := by
    rcases hpair with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · rw [ha1, hb2]
    · rw [ha2, hb1]; omega
  have hparEq : st.parity r₁ + st.parity r₂ = st.parity a + st.parity b := by
    rcases hpair with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · rw [ha1, hb2]
    · rw [ha2, hb1]; exact add_comm _ _
  have hopenEq : (st.hasOpen r₁ || st.hasOpen r₂) = (st.hasOpen a || st.hasOpen b) := by
    rcases hpair with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · rw [ha1, hb2]
    · rw [ha2, hb1]; exact Bool.or_comm _ _
  have hroots : (univ.filter fun x => rep' x = x) =
      (univ.filter fun x => rep x = x).erase a := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_erase, rep']
    by_cases hxa : x = a
    · subst hxa; simp [ha, hab.symm]
    · by_cases hrxa : rep x = a
      · simp only [hrxa, ite_true, hxa, ne_eq, not_false_eq_true, true_and]
        constructor
        · rintro rfl; exact absurd hrxa (by rw [hb]; exact hab.symm)
        · intro hrx; exact absurd hrx.symm hxa
      · simp [hrxa, hxa]
  have haMem : a ∈ univ.filter (fun x => rep x = x) := by simp [ha]
  have hbMem : b ∈ (univ.filter (fun x => rep x = x)).erase a := by simp [hb, hab.symm]
  have hpot : ufPot rep' st' ≤ ufPot rep st := by
    unfold ufPot
    rw [hroots]
    have hcard := Finset.card_erase_add_one haMem
    have hsum : ∑ r ∈ (univ.filter fun x => rep x = x).erase a, (st'.bdry r).size =
        (∑ r ∈ univ.filter (fun x => rep x = x), (st.bdry r).size) + 1 := by
      have h1 := Finset.add_sum_erase ((univ.filter fun x => rep x = x).erase a)
        (fun r => (st'.bdry r).size) hbMem
      have h2 := Finset.add_sum_erase (univ.filter fun x => rep x = x)
        (fun r => (st.bdry r).size) haMem
      have h3 := Finset.add_sum_erase ((univ.filter fun x => rep x = x).erase a)
        (fun r => (st.bdry r).size) hbMem
      have hother : ∑ r ∈ ((univ.filter fun x => rep x = x).erase a).erase b,
          (st'.bdry r).size =
          ∑ r ∈ ((univ.filter fun x => rep x = x).erase a).erase b, (st.bdry r).size :=
        Finset.sum_congr rfl fun r hr => by
          have hrb : r ≠ b := (mem_erase.1 hr).1
          simp [st', hrb]
      have hbsize : (st'.bdry b).size = (st.bdry b).size + (st.bdry a).size + 1 := by
        simp [st', BTree.size]
      omega
    omega
  have hdisj : Disjoint (univ.filter fun x => rep x = a) (univ.filter fun x => rep x = b) :=
    Finset.disjoint_filter.2 fun x _ h1 h2 => hab (h1.symm.trans h2)
  have hcompB : (univ.filter fun x => rep' x = b) =
      (univ.filter fun x => rep x = a) ∪ (univ.filter fun x => rep x = b) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, rep']
    by_cases hxa : rep x = a <;> simp [hxa]
  have hcompB_card : (univ.filter fun x => rep' x = b).card = st.sz a + st.sz b := by
    rw [hcompB, Finset.card_union_of_disjoint hdisj, hinv.sz_root a ha, hinv.sz_root b hb]
  have hrootMeta : ∀ r, rep' r = r → r ≠ a ∧ rep r = r := by
    intro r hr
    have hra : r ≠ a := fun h => by subst h; simp [rep', ha, hab.symm] at hr
    have hrr : rep r = r := by
      simp only [rep'] at hr
      split_ifs at hr with h
      · subst hr; exact hb
      · exact hr
    exact ⟨hra, hrr⟩
  obtain ⟨hmPar, hmOpen, hmSound, hmComp⟩ :=
    unionRoots_merge_meta hinv a b ha hb hab _ hparEq _ hopenEq st' rfl rfl rfl rfl
  refine ⟨?_, ?_, fun x => ?_, hpot, ?_⟩
  · rcases hpair with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · rw [← ha1]; simp
    · rw [← hb1]; simp [hab.symm]
  · rcases hpair with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · rw [← hb2]; simp [hab.symm]
    · rw [← ha2]; simp
  · by_cases hxa : rep x = a <;> simp [hxa]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmPar, hmOpen, hmSound, hmComp⟩
    · intro x
      by_cases hxa : rep x = a
      · simp [rep', hxa, hb, hab.symm]
      · simp [rep', hxa, hinv.rep_idem]
    · intro x
      simp only [st', rep']
      by_cases hxa : x = a
      · subst hxa; simp [ha, hab.symm]
      · by_cases hrxa : rep x = a
        · simp only [hxa, ite_false, hrxa, ite_true]
          exact ⟨fun hpx => absurd ((hinv.par_eq_iff x).1 hpx) (by rw [hrxa]; exact Ne.symm hxa),
            fun hxb => absurd (hxb ▸ hrxa) (by rw [hb]; exact hab.symm)⟩
        · simp [hxa, hrxa, hinv.par_eq_iff]
    · intro x
      simp only [st', rep']
      by_cases hxa : x = a
      · subst hxa; simp [ha, hb, hab.symm]
      · simp [hxa, hinv.rep_par]
    · intro x
      simp only [st']
      by_cases hxb : x = b
      · subst hxb; simp only [ite_true]; rw [hszEq]; have := hinv.sz_pos a; omega
      · simp only [hxb, ite_false]; exact hinv.sz_pos x
    · intro x
      simp only [st']
      by_cases hxb : x = b
      · subst hxb
        simp only [ite_true]
        rw [hszEq, ← hcompB_card]
        exact Finset.card_le_univ _
      · simp only [hxb, ite_false]; exact hinv.sz_le x
    · intro r hr
      obtain ⟨hra, hrr⟩ := hrootMeta r hr
      by_cases hrb : r = b
      · rw [hrb, hcompB_card]; simp only [st', ite_true, hszEq]
      · simp only [st', hrb, ite_false]
        rw [hinv.sz_root r hrr]
        congr 1; ext x
        simp only [mem_filter, mem_univ, true_and, rep']
        by_cases hxa : rep x = a
        · simp [hxa, Ne.symm hrb, Ne.symm hra]
        · simp [hxa]
    · intro x hx
      simp only [st'] at hx ⊢
      by_cases hxa : x = a
      · subst hxa
        simp only [ite_true, hab, ite_false, hszEq]
        omega
      · simp only [hxa, ite_false] at hx ⊢
        have hxb : x ≠ b := fun h => hx (h ▸ (hinv.par_eq_iff b).2 hb)
        by_cases hpb : st.par x = b
        · rw [hpb]; simp only [ite_true, hxb, ite_false, hszEq]
          have := hinv.sz_double x hx
          rw [hpb] at this; omega
        · simp only [hxb, hpb, ite_false]
          exact hinv.sz_double x hx
    · intro x y
      rw [reachable_insert_halfGraph]
      have h1 : (halfGraph ends H).Reachable x y ↔ rep x = rep y := (hinv.reach_iff x y).symm
      have h2 : (halfGraph ends H).Reachable x (.inl (endOf ends h)) ↔ rep x = r₁ :=
        (hinv.reach_iff x _).symm
      have h3 : (halfGraph ends H).Reachable (.inr h.1) y ↔ r₂ = rep y :=
        (hinv.reach_iff _ y).symm
      have h4 : (halfGraph ends H).Reachable x (.inr h.1) ↔ rep x = r₂ :=
        (hinv.reach_iff x _).symm
      have h5 : (halfGraph ends H).Reachable (.inl (endOf ends h)) y ↔ r₁ = rep y :=
        (hinv.reach_iff _ y).symm
      rw [h1, h2, h3, h4, h5]
      simp only [rep']
      have hpairEq : ∀ u v : V ⊕ E,
          ((u = r₁ ∧ r₂ = v) ∨ (u = r₂ ∧ r₁ = v)) ↔
          ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
        intro u v
        rcases hpair with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
        · rw [← ha1, ← hb2]; constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        · rw [← ha2, ← hb1]; constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      rw [hpairEq]
      by_cases hx : rep x = a <;> by_cases hy : rep y = a
      · simp [hx, hy]
      · simp [hx, hy, Ne.symm hy, eq_comm]
      · simp [hx, hy]
      · simp [hx, hy]

/-- Merging two roots `r₁ = rep (.inl (endOf ends h))` and `r₂ = rep (.inr h.1)` updates
`DSUInv` from `H` to `insert h H`, preserves `st.grown`, and keeps `ufPot` non-increasing. -/
theorem unionRootsC_spec {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E} {σ}
    (hinv : DSUInv ends O σ H rep st) (h : E × Bool) :
    let r₁ := rep (.inl (endOf ends h))
    let r₂ := rep (.inr h.1)
    let res := unionRootsC st r₁ r₂
    res.cost ≤ 8 ∧
    res.val.1.grown = st.grown ∧
    ∃ rep',
      rep' (.inl (endOf ends h)) = res.val.2 ∧
      rep' (.inr h.1) = res.val.2 ∧
      (∀ x, rep' x = rep x ∨ rep' x = res.val.2) ∧
      ufPot rep' res.val.1 ≤ ufPot rep st ∧
      DSUInv ends O σ (insert h H) rep' res.val.1 := by
  dsimp only
  set r₁ := rep (.inl (endOf ends h))
  set r₂ := rep (.inr h.1)
  have hr1 : rep r₁ = r₁ := hinv.rep_idem _
  have hr2 : rep r₂ = r₂ := hinv.rep_idem _
  by_cases heq : r₁ = r₂
  · have hres : unionRootsC st r₁ r₂ = ⟨(st, r₁), 1⟩ := by
      dsimp only [unionRootsC, Costed.op, Bind.bind, Pure.pure]
      simp [heq]
    rw [hres]; dsimp only
    refine ⟨by omega, rfl, rep, rfl, heq.symm, fun _ => Or.inl rfl, le_rfl, ?_⟩
    refine ⟨hinv.rep_idem, hinv.par_eq_iff, hinv.rep_par, hinv.sz_pos, hinv.sz_le, hinv.sz_root,
      hinv.sz_double, fun x y => ?_, hinv.parity_root, hinv.open_root, hinv.bdry_sound,
      hinv.bdry_complete⟩
    rw [reachable_insert_halfGraph, hinv.reach_iff]
    constructor
    · exact Or.inl
    · rintro (hr | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hr
      · have h12 : (halfGraph ends H).Reachable (.inl (endOf ends h)) (.inr h.1) :=
          (hinv.reach_iff _ _).1 heq
        exact h1.trans (h12.trans h2)
      · have h21 : (halfGraph ends H).Reachable (.inr h.1) (.inl (endOf ends h)) :=
          ((hinv.reach_iff _ _).1 heq).symm
        exact h1.trans (h21.trans h2)
  · by_cases hsz : st.sz r₁ ≤ st.sz r₂
    · have hres : unionRootsC st r₁ r₂ =
          ⟨({ st with
            par := fun x => if x = r₁ then r₂ else st.par x
            sz := fun x => if x = r₂ then st.sz r₁ + st.sz r₂ else st.sz x
            parity := fun x => if x = r₂ then st.parity r₁ + st.parity r₂ else st.parity x
            hasOpen := fun x => if x = r₂ then st.hasOpen r₁ || st.hasOpen r₂ else st.hasOpen x
            bdry := fun x => if x = r₂ then .node (st.bdry r₂) (st.bdry r₁) else st.bdry x }, r₂),
           8⟩ := by
        dsimp only [unionRootsC, Costed.op, Bind.bind, Pure.pure]
        simp only [heq, hsz, ite_false, ite_true]
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        unionRoots_merge_spec hinv h r₁ r₂ hr1 hr2 heq hsz (Or.inl ⟨rfl, rfl⟩)
      rw [hres]; dsimp only
      exact ⟨by omega, rfl, _, h1, h2, h3, h4, h5⟩
    · have hsz' : st.sz r₂ ≤ st.sz r₁ := Nat.le_of_not_ge hsz
      have hres : unionRootsC st r₁ r₂ =
          ⟨({ st with
            par := fun x => if x = r₂ then r₁ else st.par x
            sz := fun x => if x = r₁ then st.sz r₁ + st.sz r₂ else st.sz x
            parity := fun x => if x = r₁ then st.parity r₁ + st.parity r₂ else st.parity x
            hasOpen := fun x => if x = r₁ then st.hasOpen r₁ || st.hasOpen r₂ else st.hasOpen x
            bdry := fun x => if x = r₁ then .node (st.bdry r₁) (st.bdry r₂) else st.bdry x }, r₁),
           8⟩ := by
        dsimp only [unionRootsC, Costed.op, Bind.bind, Pure.pure]
        simp only [heq, hsz, ite_false]
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        unionRoots_merge_spec hinv h r₂ r₁ hr2 hr1 (Ne.symm heq) hsz' (Or.inr ⟨rfl, rfl⟩)
      rw [hres]; dsimp only
      exact ⟨by omega, rfl, _, h1, h2, h3, h4, h5⟩

theorem fuseHalfC_spec {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E} {σ}
    (hinv : DSUInv ends O σ H rep st) (h : E × Bool) :
    let fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    let res := fuseHalfC ends fuel st h
    res.cost ≤ 2 * fuel + 9 ∧
    res.val.1.grown = st.grown ∧
    ∃ rep',
      rep' (.inl (endOf ends h)) = res.val.2 ∧
      rep' (.inr h.1) = res.val.2 ∧
      (∀ x, rep' x = rep x ∨ rep' x = res.val.2) ∧
      ufPot rep' res.val.1 ≤ ufPot rep st ∧
      DSUInv ends O σ (insert h H) rep' res.val.1 := by
  dsimp only
  set fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1 with hfuel
  obtain ⟨hv1, hc1⟩ := findAuxC_spec_log hinv (.inl (endOf ends h))
  obtain ⟨hv2, hc2⟩ := findAuxC_spec_log hinv (.inr h.1)
  rw [← hfuel] at hc1 hc2
  obtain ⟨huc, hug, rep', hr1, hr2, hrm, hpot, hinv'⟩ := unionRootsC_spec hinv h
  have hfEq : fuseHalfC ends fuel st h =
      ⟨(unionRootsC st (rep (.inl (endOf ends h))) (rep (.inr h.1))).val,
       1 + ((findAuxC st.par fuel (.inl (endOf ends h))).cost +
         ((findAuxC st.par fuel (.inr h.1)).cost +
           (unionRootsC st (rep (.inl (endOf ends h))) (rep (.inr h.1))).cost))⟩ := by
    dsimp only [fuseHalfC, Costed.op, Bind.bind]
    have hv1' : (findAuxC st.par fuel (.inl (endOf ends h))).val = rep (.inl (endOf ends h)) := hv1
    have hv2' : (findAuxC st.par fuel (.inr h.1)).val = rep (.inr h.1) := hv2
    rw [hv1', hv2']
  rw [hfEq]; dsimp only
  exact ⟨by omega, hug, rep', hr1, hr2, hrm, hpot, hinv'⟩

/-! ### Initialization invariant -/

omit [Fintype V] [Fintype E] in
theorem initBdryStepC_cost_le (ends : E → V × V)
    (bdry : (V ⊕ E) → BTree (E × Bool)) (e : E) :
    (initBdryStepC ends bdry e).cost ≤ 4 := by
  dsimp only [initBdryStepC, Costed.op, Bind.bind]
  omega

theorem sum_size_initBdryStepC_le (ends : E → V × V)
    (bdry : (V ⊕ E) → BTree (E × Bool)) (e : E) :
    ∑ p : V ⊕ E, ((initBdryStepC ends bdry e).val p).size ≤
      (∑ p : V ⊕ E, (bdry p).size) + 7 := by
  dsimp only [initBdryStepC, Costed.op, Bind.bind]
  have h1 : ∀ p : V ⊕ E,
      (if p = .inr e then BTree.node (.leaf (e, false)) (.leaf (e, true))
        else if p = .inl (ends e).2 then .node (.leaf (e, true))
          (if p = .inl (ends e).1 then .node (.leaf (e, false)) (bdry p) else bdry p)
        else if p = .inl (ends e).1 then .node (.leaf (e, false)) (bdry p) else bdry p).size ≤
      (bdry p).size + (if p = .inr e then 3 else 0) +
        (if p = .inl (ends e).1 then 2 else 0) +
        (if p = .inl (ends e).2 then 2 else 0) := by
    intro p
    cases p with
    | inr e' =>
      by_cases h : e' = e
      · subst h; simp [BTree.size]
      · simp [h]
    | inl v =>
      simp only [reduceCtorEq, ite_false, Sum.inl.injEq, add_zero]
      by_cases h1 : v = (ends e).1
      · subst h1
        by_cases h2 : (ends e).1 = (ends e).2
        · simp [h2, BTree.size]; omega
        · simp [h2, BTree.size]; omega
      · by_cases h2 : v = (ends e).2
        · subst h2; simp [h1, BTree.size]; omega
        · simp [h1, h2]
  calc ∑ p : V ⊕ E, _
      ≤ ∑ p : V ⊕ E, ((bdry p).size + (if p = .inr e then 3 else 0) +
          (if p = .inl (ends e).1 then 2 else 0) +
          (if p = .inl (ends e).2 then 2 else 0)) := Finset.sum_le_sum fun p _ => h1 p
    _ = (∑ p : V ⊕ E, (bdry p).size) + 7 := by
        simp [Finset.sum_add_distrib]

theorem initBdryC_spec (ends : E → V × V) {eList : List E} (heAll : ∀ e : E, e ∈ eList) :
    let res := Costed.foldlC (initBdryStepC ends) eList (fun _ => .nil)
    res.cost ≤ 5 * eList.length ∧
    ∑ p : V ⊕ E, (res.val p).size ≤ 7 * eList.length ∧
    (∀ p h, BTree.Mem h (res.val p) ↔ Incident ends h p) := by
  have hcost : (Costed.foldlC (initBdryStepC ends) eList (fun _ => .nil)).cost ≤
      5 * eList.length := by
    have := Costed.foldlC_cost_le (initBdryStepC ends) (l := eList) (k := 4)
      (fun b a _ => initBdryStepC_cost_le ends b a) (fun _ => .nil)
    omega
  have hsum : ∀ (l : List E) (b : (V ⊕ E) → BTree (E × Bool)),
      ∑ p : V ⊕ E, ((Costed.foldlC (initBdryStepC ends) l b).val p).size ≤
        (∑ p : V ⊕ E, (b p).size) + 7 * l.length := by
    intro l
    induction l with
    | nil => intro b; simp [Costed.foldlC]
    | cons e l ih =>
      intro b
      simp only [Costed.foldlC, List.length_cons]
      have h1 := sum_size_initBdryStepC_le ends b e
      have h2 := ih (initBdryStepC ends b e).val
      omega
  have hmem : ∀ (l : List E) (b : (V ⊕ E) → BTree (E × Bool)) (p : V ⊕ E) (h : E × Bool),
      BTree.Mem h ((Costed.foldlC (initBdryStepC ends) l b).val p) ↔
        (BTree.Mem h (b p) ∧ (∀ e ∈ l, p ≠ .inr e)) ∨
        (h.1 ∈ l ∧ Incident ends h p) := by
    intro l
    induction l with
    | nil => intro b p h; simp [Costed.foldlC]
    | cons e l ih =>
      intro b p h
      simp only [Costed.foldlC]
      rw [ih]
      have hstep : BTree.Mem h ((initBdryStepC ends b e).val p) ↔
          (BTree.Mem h (b p) ∧ p ≠ .inr e) ∨ (h.1 = e ∧ Incident ends h p) := by
        dsimp only [initBdryStepC, Costed.op, Bind.bind]
        cases p with
        | inr e' =>
          by_cases he : e' = e
          · subst he
            simp only [ite_true, BTree.Mem, ne_eq, not_true_eq_false, and_false, false_or,
              Incident, reduceCtorEq, Sum.inr.injEq]
            rcases h with ⟨e1, side⟩
            cases side <;> simp [eq_comm]
          · simp only [he, ite_false, reduceCtorEq, ne_eq, Sum.inr.injEq, not_false_eq_true,
              and_true, Incident, false_or]
            constructor
            · exact Or.inl
            · rintro (hm | ⟨h1, h2⟩)
              · exact hm
              · exact absurd (h2.trans h1) he
        | inl v =>
          simp only [reduceCtorEq, ite_false, ne_eq, not_false_eq_true, and_true, Incident,
            or_false, Sum.inl.injEq]
          rcases h with ⟨e1, side⟩
          split_ifs with h2 h1 h1
          · cases side
            · simp only [endOf_false, BTree.Mem, Prod.mk.injEq, Bool.false_eq_true, and_false,
                false_or, and_true]
              exact ⟨fun h => h.elim (fun he => Or.inr ⟨he, he ▸ h1⟩) Or.inl,
                fun h => h.elim Or.inr fun ⟨he, _⟩ => Or.inl he⟩
            · simp only [endOf_true, BTree.Mem, Prod.mk.injEq, Bool.true_eq_false, and_false,
                false_or, and_true]
              exact ⟨fun h => h.elim (fun he => Or.inr ⟨he, he ▸ h2⟩) Or.inl,
                fun h => h.elim Or.inr fun ⟨he, _⟩ => Or.inl he⟩
          · cases side
            · simp only [endOf_false, BTree.Mem, Prod.mk.injEq, Bool.false_eq_true, and_false,
                false_or]
              exact ⟨Or.inl, fun h => h.elim id fun ⟨he, hv⟩ => absurd (he ▸ hv) h1⟩
            · simp only [endOf_true, BTree.Mem, Prod.mk.injEq, and_true]
              exact ⟨fun h => h.elim (fun he => Or.inr ⟨he, he ▸ h2⟩) Or.inl,
                fun h => h.elim Or.inr fun ⟨he, _⟩ => Or.inl he⟩
          · cases side
            · simp only [endOf_false, BTree.Mem, Prod.mk.injEq, and_true]
              exact ⟨fun h => h.elim (fun he => Or.inr ⟨he, he ▸ h1⟩) Or.inl,
                fun h => h.elim Or.inr fun ⟨he, _⟩ => Or.inl he⟩
            · simp only [endOf_true, BTree.Mem, Prod.mk.injEq, Bool.true_eq_false, and_false,
                false_or]
              exact ⟨Or.inl, fun h => h.elim id fun ⟨he, hv⟩ => absurd (he ▸ hv) h2⟩
          · cases side
            · simp only [endOf_false]
              exact ⟨Or.inl, fun h => h.elim id fun ⟨he, hv⟩ => absurd (he ▸ hv) h1⟩
            · simp only [endOf_true]
              exact ⟨Or.inl, fun h => h.elim id fun ⟨he, hv⟩ => absurd (he ▸ hv) h2⟩
      rw [hstep]
      simp only [List.mem_cons]
      constructor
      · rintro (⟨(⟨hm, hne⟩ | ⟨rfl, hinc⟩), hnl⟩ | ⟨hl, hinc⟩)
        · exact Or.inl ⟨hm, fun e' he' => he'.elim (fun h' => h' ▸ hne) (hnl e')⟩
        · exact Or.inr ⟨Or.inl rfl, hinc⟩
        · exact Or.inr ⟨Or.inr hl, hinc⟩
      · rintro (⟨hm, hnl⟩ | ⟨rfl | hl, hinc⟩)
        · exact Or.inl ⟨Or.inl ⟨hm, hnl e (Or.inl rfl)⟩, fun e' he' => hnl e' (Or.inr he')⟩
        · by_cases hpe : ∀ e' ∈ l, p ≠ .inr e'
          · exact Or.inl ⟨Or.inr ⟨rfl, hinc⟩, hpe⟩
          · push Not at hpe
            obtain ⟨e', he', rfl⟩ := hpe
            rcases hinc with h1 | h2
            · cases h1
            · simp only [Sum.inr.injEq] at h2
              rcases h2 with rfl
              exact Or.inr ⟨he', Or.inr rfl⟩
        · exact Or.inr ⟨hl, hinc⟩
  refine ⟨hcost, ?_, fun p h => ?_⟩
  · simpa [BTree.size] using hsum eList (fun _ => .nil)
  · rw [hmem]
    simp [BTree.Mem, heAll h.1]

theorem initEdgeStepC_spec (ends : E → V × V) (erased : E → Bool) {σ : V → F2}
    {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E}
    (hgrown : grownSet st.grown = H) (hinv : DSUInv ends O σ H rep st) (e : E) :
    let fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    let res := initEdgeStepC ends erased fuel st e
    let H' := if erased e = true then insert (e, true) (insert (e, false) H) else H
    res.cost ≤ 4 * fuel + 20 ∧
    grownSet res.val.grown = H' ∧
    ∃ rep', ufPot rep' res.val ≤ ufPot rep st ∧ DSUInv ends O σ H' rep' res.val := by
  dsimp only
  set fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1 with hfuel
  by_cases hb : erased e = true
  · set st1 : UFState V E := { st with grown := fun h => if h.1 = e then true else st.grown h }
    have hinv1 : DSUInv ends O σ H rep st1 :=
      ⟨hinv.rep_idem, hinv.par_eq_iff, hinv.rep_par, hinv.sz_pos, hinv.sz_le, hinv.sz_root,
        hinv.sz_double, hinv.reach_iff, hinv.parity_root, hinv.open_root, hinv.bdry_sound,
        fun r hr h' p hp hinc hgf => by
          have hgf0 : st.grown h' = false := by
            dsimp only [st1] at hgf
            by_cases he : h'.1 = e
            · simp [he] at hgf
            · simpa [he] using hgf
          exact hinv.bdry_complete r hr h' p hp hinc hgf0⟩
    have hpot1 : ufPot rep st1 = ufPot rep st := rfl
    obtain ⟨hc2, hg2, rep2, _, _, _, hpot2, hinv2⟩ := fuseHalfC_spec hinv1 (e, false)
    rw [← hfuel] at hc2
    rcases hs2 : fuseHalfC ends fuel st1 (e, false) with ⟨⟨st2, w2⟩, c2⟩
    rw [hs2] at hc2 hg2 hpot2 hinv2
    dsimp only at hc2 hg2 hpot2 hinv2
    obtain ⟨hc3, hg3, rep3, _, _, _, hpot3, hinv3⟩ := fuseHalfC_spec hinv2 (e, true)
    rw [← hfuel] at hc3
    rcases hs3 : fuseHalfC ends fuel st2 (e, true) with ⟨⟨st3, w3⟩, c3⟩
    rw [hs3] at hc3 hg3 hpot3 hinv3
    dsimp only at hc3 hg3 hpot3 hinv3
    have hstepEq : initEdgeStepC ends erased fuel st e = ⟨st3, 1 + (1 + (c2 + (c3 + 0)))⟩ := by
      dsimp only [initEdgeStepC, Costed.op, Bind.bind, Pure.pure]
      simp only [hb, ite_true]
      have hs2' : fuseHalfC ends fuel st1 (e, false) = ⟨(st2, w2), c2⟩ := hs2
      rw [hs2', hs3]
    rw [hstepEq]; dsimp only
    refine ⟨by omega, ?_, rep3, by omega, by simpa [hb] using hinv3⟩
    simp only [hb, ite_true]
    ext h
    simp only [grownSet, mem_filter, mem_univ, true_and, mem_insert]
    rw [hg3, hg2]
    have hmem : st.grown h = true ↔ h ∈ H := by
      rw [← hgrown]; simp [grownSet]
    dsimp only [st1]
    rcases h with ⟨e', side⟩
    by_cases he : e' = e
    · subst he; cases side <;> simp
    · simp [he, hmem]
  · have hbf : erased e = false := Bool.eq_false_iff.2 hb
    have hstepEq : initEdgeStepC ends erased fuel st e = ⟨st, 1⟩ := by
      dsimp only [initEdgeStepC, Costed.op, Bind.bind, Pure.pure]
      simp [hbf]
    rw [hstepEq]; dsimp only
    exact ⟨by omega, by simpa [hbf] using hgrown, rep, le_rfl, by simpa [hbf] using hinv⟩

/-! ### Synchronous growth rounds: exact equality with `UnionFind.grow` -/

/-- Whether a cluster root `r` is odd in the current state `st` (matches `UnionFind.IsOdd`). -/
theorem isOdd_iff_of_dsuInv {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E}
    {σ : V → F2} (hinv : DSUInv ends O σ H rep st) {r : V ⊕ E} (hr : rep r = r) :
    IsOdd ends O H σ r ↔ st.hasOpen r = false ∧ st.parity r = 1 := by
  classical
  have h1 : (∀ v, (halfGraph ends H).Reachable r (.inl v) → ¬ O v) ↔ st.hasOpen r = false := by
    rw [Bool.eq_false_iff, ne_eq, hinv.open_root r hr]
    push Not
    constructor
    · intro h v hv; exact h v ((hinv.reach_iff r (.inl v)).1 (hr.trans hv.symm))
    · intro h v hv; exact h v (hr.symm.trans ((hinv.reach_iff r (.inl v)).2 hv)).symm
  have h2 : (∑ v ∈ univ.filter (fun v => (halfGraph ends H).Reachable r (.inl v)), σ v) =
      st.parity r := by
    rw [hinv.parity_root r hr]
    congr 1; ext v
    simp only [mem_filter, mem_univ, true_and]
    rw [← hinv.reach_iff, hr, eq_comm]
  unfold IsOdd
  rw [h1, h2]

/-- Invariant during Step A of a synchronous round (draining odd-cluster boundary trees). -/
structure DrainRoundInv (ends : E → V × V) (O : V → Prop) [DecidablePred O] (σ : V → F2)
    (H0 : Finset (E × Bool)) (rep : (V ⊕ E) → (V ⊕ E)) (drained : Finset (V ⊕ E))
    (st : UFState V E) (edges : List (E × Bool)) : Prop where
  dsu : DSUInv ends O σ H0 rep st
  drained_sub : ∀ r ∈ drained, rep r = r ∧ IsOdd ends O H0 σ r
  edges_nodup : edges.Nodup
  edges_mem : ∀ h, h ∈ edges ↔
    h ∉ H0 ∧ ∃ r ∈ drained, ∃ p, rep p = r ∧ Incident ends h p
  grown_iff : ∀ h, st.grown h = true ↔ h ∈ H0 ∨ h ∈ edges

theorem growCandidateC_spec {H0 : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {σ : V → F2}
    {drained : Finset (V ⊕ E)} {st : UFState V E} {edges : List (E × Bool)}
    (hinv : DrainRoundInv ends O σ H0 rep drained st edges) (c : V ⊕ E) :
    let fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    let res := growCandidateC fuel (st, edges) c
    res.cost + 3 * ufPot rep res.val.1 ≤ 3 * ufPot rep st + fuel + 4 ∧
    ∃ drained',
      (IsOdd ends O H0 σ (rep c) → rep c ∈ drained') ∧
      drained ⊆ drained' ∧
      DrainRoundInv ends O σ H0 rep drained' res.val.1 res.val.2 := by
  dsimp only
  set fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1 with hfuel
  obtain ⟨hv, hc⟩ := findAuxC_spec_log hinv.dsu c
  rw [← hfuel] at hc
  set r := rep c
  have hr : rep r = r := hinv.dsu.rep_idem c
  by_cases hho : st.hasOpen r = true
  · have hnotOdd : ¬ IsOdd ends O H0 σ r := fun h => by
      have := ((isOdd_iff_of_dsuInv hinv.dsu hr).1 h).1
      rw [hho] at this; cases this
    have hstepEq : growCandidateC fuel (st, edges) c =
        ⟨(st, edges), (findAuxC st.par fuel c).cost + (1 + (1 + 0))⟩ := by
      dsimp only [growCandidateC, Costed.op, Bind.bind, Pure.pure]
      have hv' : (findAuxC st.par fuel c).val = r := hv
      rw [hv']; simp [hho]
    rw [hstepEq]; dsimp only
    exact ⟨by omega, drained, fun h => absurd h hnotOdd, subset_refl _, hinv⟩
  · have hhof : st.hasOpen r = false := Bool.eq_false_iff.2 hho
    by_cases hpr : st.parity r = 1
    · have hoddP : IsOdd ends O H0 σ r := (isOdd_iff_of_dsuInv hinv.dsu hr).2 ⟨hhof, hpr⟩
      have hdc := BTree.drainC_cost_le (st.bdry r) (st.grown, edges)
      obtain ⟨hdg, hda, _, hdnd⟩ := BTree.drainC_spec (st.bdry r) st.grown edges
      rcases hdr : BTree.drainC (st.bdry r) (st.grown, edges) with ⟨⟨g', e'⟩, cdrain⟩
      rw [hdr] at hdc hdg hda hdnd
      dsimp only at hdc hdg hda hdnd
      obtain ⟨he'Nodup, _⟩ := hdnd hinv.edges_nodup (fun h hm => (hinv.grown_iff h).2 (Or.inr hm))
      set st' : UFState V E := { st with
        grown := g'
        bdry := fun x => if x = r then .nil else st.bdry x }
      have hstepEq : growCandidateC fuel (st, edges) c =
          ⟨(st', e'), (findAuxC st.par fuel c).cost + (1 + (1 + (1 + (cdrain + (1 + 0)))))⟩ := by
        dsimp only [growCandidateC, Costed.op, Bind.bind, Pure.pure]
        have hv' : (findAuxC st.par fuel c).val = r := hv
        rw [hv']
        simp only [hhof, Bool.false_eq_true, ite_false, hpr, ite_true]
        rw [hdr]
      have hpotDrop : ufPot rep st' + (st.bdry r).size = ufPot rep st := by
        unfold ufPot
        have hrMem : r ∈ univ.filter (fun x => rep x = x) := by simp [hr]
        have h1 := Finset.add_sum_erase (univ.filter fun x => rep x = x)
          (fun x => (st'.bdry x).size) hrMem
        have h2 := Finset.add_sum_erase (univ.filter fun x => rep x = x)
          (fun x => (st.bdry x).size) hrMem
        have hoth : ∑ x ∈ (univ.filter fun x => rep x = x).erase r, (st'.bdry x).size =
            ∑ x ∈ (univ.filter fun x => rep x = x).erase r, (st.bdry x).size :=
          Finset.sum_congr rfl fun x hx => by simp [st', (mem_erase.1 hx).1]
        have hr0 : (st'.bdry r).size = 0 := by simp [st', BTree.size]
        omega
      rw [hstepEq]; dsimp only
      refine ⟨by omega, insert r drained, fun _ => mem_insert_self r drained,
        subset_insert r drained, ?_⟩
      refine ⟨?_, ?_, he'Nodup, ?_, ?_⟩
      · refine ⟨hinv.dsu.rep_idem, hinv.dsu.par_eq_iff, hinv.dsu.rep_par, hinv.dsu.sz_pos,
          hinv.dsu.sz_le, hinv.dsu.sz_root, hinv.dsu.sz_double, hinv.dsu.reach_iff,
          hinv.dsu.parity_root, hinv.dsu.open_root, fun r' hr' h hm => ?_,
          fun r' hr' h p hp hinc hgf => ?_⟩
        · by_cases hrr' : r' = r
          · rw [hrr'] at hm; simp [st', BTree.Mem] at hm
          · simp only [st', hrr', ite_false] at hm
            exact hinv.dsu.bdry_sound r' hr' h hm
        · dsimp only [st'] at hgf
          have hgf0 : st.grown h = false := by
            cases hgv : st.grown h
            · rfl
            · exfalso
              have : g' h = true := (hdg h).2 (Or.inl hgv)
              rw [this] at hgf; cases hgf
          by_cases hrr' : r' = r
          · rw [hrr'] at hr' hp
            have hmem : BTree.Mem h (st.bdry r) := hinv.dsu.bdry_complete r hr' h p hp hinc hgf0
            have : g' h = true := (hdg h).2 (Or.inr hmem)
            rw [this] at hgf; cases hgf
          · simp only [st', hrr', ite_false]
            exact hinv.dsu.bdry_complete r' hr' h p hp hinc hgf0
      · intro r' hr'
        rcases mem_insert.1 hr' with rfl | hr'
        · exact ⟨hr, hoddP⟩
        · exact hinv.drained_sub r' hr'
      · intro h
        rw [hda]
        constructor
        · rintro (hm | ⟨hmem, hgf⟩)
          · obtain ⟨hnot, r', hr', p, hp, hinc⟩ := (hinv.edges_mem h).1 hm
            exact ⟨hnot, r', mem_insert_of_mem hr', p, hp, hinc⟩
          · have hnot : h ∉ H0 := fun h0 => by
              have := (hinv.grown_iff h).2 (Or.inl h0)
              rw [this] at hgf; cases hgf
            obtain ⟨p, hp, hinc⟩ := hinv.dsu.bdry_sound r hr h hmem
            exact ⟨hnot, r, mem_insert_self r drained, p, hp, hinc⟩
        · rintro ⟨hnot, r', hr', p, hp, hinc⟩
          rcases mem_insert.1 hr' with rfl | hr'
          · by_cases hm : h ∈ edges
            · exact Or.inl hm
            · refine Or.inr ⟨hinv.dsu.bdry_complete r hr h p hp hinc ?_, ?_⟩
              · cases hgv : st.grown h
                · rfl
                · exfalso
                  rcases (hinv.grown_iff h).1 hgv with h0 | he
                  · exact hnot h0
                  · exact hm he
              · cases hgv : st.grown h
                · rfl
                · exfalso
                  rcases (hinv.grown_iff h).1 hgv with h0 | he
                  · exact hnot h0
                  · exact hm he
          · exact Or.inl ((hinv.edges_mem h).2 ⟨hnot, r', hr', p, hp, hinc⟩)
      · intro h
        rw [hdg, hinv.grown_iff, hda]
        constructor
        · rintro ((h0 | he) | hmem)
          · exact Or.inl h0
          · exact Or.inr (Or.inl he)
          · by_cases hg : st.grown h = true
            · rcases (hinv.grown_iff h).1 hg with h0 | he
              · exact Or.inl h0
              · exact Or.inr (Or.inl he)
            · exact Or.inr (Or.inr ⟨hmem, Bool.eq_false_iff.2 hg⟩)
        · rintro (h0 | (he | ⟨hmem, _⟩))
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr he)
          · exact Or.inr hmem
    · have hnotOdd : ¬ IsOdd ends O H0 σ r := fun h =>
        hpr ((isOdd_iff_of_dsuInv hinv.dsu hr).1 h).2
      have hstepEq : growCandidateC fuel (st, edges) c =
          ⟨(st, edges), (findAuxC st.par fuel c).cost + (1 + (1 + 0))⟩ := by
        dsimp only [growCandidateC, Costed.op, Bind.bind, Pure.pure]
        have hv' : (findAuxC st.par fuel c).val = r := hv
        rw [hv']; simp [hhof, hpr]
      rw [hstepEq]; dsimp only
      exact ⟨by omega, drained, fun h => absurd h hnotOdd, subset_refl _, hinv⟩

theorem growCandidatesC_spec {H0 : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {σ : V → F2}
    (cands : List (V ⊕ E)) {drained : Finset (V ⊕ E)} {st : UFState V E} {edges : List (E × Bool)}
    (hinv : DrainRoundInv ends O σ H0 rep drained st edges) :
    let fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    let res := Costed.foldlC (growCandidateC fuel) cands (st, edges)
    res.cost + 3 * ufPot rep res.val.1 ≤ 3 * ufPot rep st + cands.length * (fuel + 5) ∧
    ∃ drained',
      (∀ c ∈ cands, IsOdd ends O H0 σ (rep c) → rep c ∈ drained') ∧
      drained ⊆ drained' ∧
      DrainRoundInv ends O σ H0 rep drained' res.val.1 res.val.2 := by
  induction cands generalizing drained st edges with
  | nil =>
    exact ⟨by simp [Costed.foldlC], drained, fun _ h => absurd h List.not_mem_nil, subset_refl _,
      hinv⟩
  | cons c l ih =>
    set fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    obtain ⟨hc1, dr1, hrc1, hsub1, hi1⟩ := growCandidateC_spec hinv c
    rcases hs1 : growCandidateC fuel (st, edges) c with ⟨⟨st1, e1⟩, cost1⟩
    rw [hs1] at hc1 hi1
    obtain ⟨hc2, dr2, hrc2, hsub2, hi2⟩ := ih hi1
    refine ⟨?_, dr2, fun x hx hodd => ?_, hsub1.trans hsub2, ?_⟩
    · simp only [Costed.foldlC, hs1, List.length_cons]
      dsimp only at hc1 hc2 ⊢
      have hsm : (l.length + 1) * (fuel + 5) = l.length * (fuel + 5) + (fuel + 5) := by ring
      rw [hsm]
      change cost1 + 1 + (Costed.foldlC (growCandidateC fuel) l (st1, e1)).cost +
        3 * ufPot rep (Costed.foldlC (growCandidateC fuel) l (st1, e1)).val.1 ≤ _
      have hc1' : cost1 + 3 * ufPot rep st1 ≤ 3 * ufPot rep st + fuel + 4 := hc1
      omega
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hsub2 (hrc1 hodd)
      · exact hrc2 x hx hodd
    · simp only [Costed.foldlC, hs1]; exact hi2

theorem fuseListC_spec {σ : V → F2} (edges : List (E × Bool))
    {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E}
    {cands : List (V ⊕ E)} (hinv : DSUInv ends O σ H rep st) :
    let fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    let res := Costed.foldlC (fuseStepC ends fuel) edges (st, cands)
    res.cost ≤ edges.length * (2 * fuel + 11) ∧
    res.val.1.grown = st.grown ∧
    res.val.2.length = cands.length + edges.length ∧
    ∃ rep',
      (∀ h ∈ edges, ∃ w ∈ res.val.2, rep' w = rep' (.inl (endOf ends h))) ∧
      (∀ w ∈ cands, w ∈ res.val.2) ∧
      ufPot rep' res.val.1 ≤ ufPot rep st ∧
      DSUInv ends O σ (H ∪ edges.toFinset) rep' res.val.1 := by
  induction edges generalizing H rep st cands with
  | nil =>
    exact ⟨by simp [Costed.foldlC], rfl, by simp [Costed.foldlC], rep,
      fun _ h => absurd h List.not_mem_nil, fun _ h => h, le_rfl, by simpa using hinv⟩
  | cons h l ih =>
    set fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    obtain ⟨hfc, hfg, rep1, hr1a, _, _, hpot1, hinv1⟩ := fuseHalfC_spec hinv h
    rcases hs1 : fuseHalfC ends fuel st h with ⟨⟨st1, w1⟩, cf1⟩
    rw [hs1] at hfc hfg hr1a hpot1 hinv1
    dsimp only at hfc hfg hr1a hpot1 hinv1
    have hstepEq : fuseStepC ends fuel (st, cands) h = ⟨(st1, w1 :: cands), cf1 + (1 + 0)⟩ := by
      dsimp only [fuseStepC, Costed.op, Bind.bind, Pure.pure]
      rw [hs1]
    obtain ⟨hcost2, hg2, hlen2, rep2, hedg2, hkeep2, hpot2, hinv2⟩ :=
      ih (cands := w1 :: cands) hinv1
    have hunion : insert h H ∪ l.toFinset = H ∪ (h :: l).toFinset := by
      ext x; simp
    have hreach2 : ∀ x y, rep1 x = rep1 y → rep2 x = rep2 y := by
      intro x y hxy
      exact (hinv2.reach_iff x y).2
        (reachable_mono_halfGraph Finset.subset_union_left ((hinv1.reach_iff x y).1 hxy))
    refine ⟨?_, ?_, ?_, rep2, fun e he => ?_, fun w hw => ?_, ?_, ?_⟩
    · simp only [Costed.foldlC, hstepEq, List.length_cons]
      have hsm : (l.length + 1) * (2 * fuel + 11) =
          l.length * (2 * fuel + 11) + (2 * fuel + 11) := by
        ring
      rw [hsm]
      have hfc' : cf1 ≤ 2 * fuel + 9 := hfc
      omega
    · simp only [Costed.foldlC, hstepEq]
      exact hg2.trans hfg
    · simp only [Costed.foldlC, hstepEq, List.length_cons] at hlen2 ⊢
      omega
    · simp only [Costed.foldlC, hstepEq]
      rcases List.mem_cons.1 he with rfl | he
      · have hrepw1 : rep1 w1 = rep1 (.inl (endOf ends e)) := by
          rw [← hr1a, hinv1.rep_idem]
        exact ⟨w1, hkeep2 w1 List.mem_cons_self, hreach2 w1 _ hrepw1⟩
      · exact hedg2 e he
    · simp only [Costed.foldlC, hstepEq]
      exact hkeep2 w (List.mem_cons_of_mem w1 hw)
    · simp only [Costed.foldlC, hstepEq]
      exact hpot2.trans hpot1
    · simp only [Costed.foldlC, hstepEq]
      rwa [hunion] at hinv2

/-- Active-candidate invariant between synchronous rounds: every odd cluster with an ungrown
incident half-edge has at least one representative in `cands`. -/
def ActiveCands (ends : E → V × V) (O : V → Prop) [DecidablePred O] (σ : V → F2)
    (H : Finset (E × Bool)) (rep : (V ⊕ E) → (V ⊕ E)) (cands : List (V ⊕ E)) : Prop :=
  ∀ r, rep r = r → IsOdd ends O H σ r →
    (∃ h ∉ H, ∃ p, rep p = r ∧ Incident ends h p) →
    ∃ c ∈ cands, rep c = r

theorem eq_iterate_of_fixed {α : Type*} (f : α → α) {s : α} {k m : ℕ}
    (hk : f (f^[k] s) = f^[k] s) (hm : f (f^[m] s) = f^[m] s) :
    f^[k] s = f^[m] s := by
  have hge : ∀ {a b : ℕ}, f (f^[a] s) = f^[a] s → a ≤ b → f^[b] s = f^[a] s := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right a d), ha]
  rcases le_total k m with hkm | hmk
  · exact (hge hk hkm).symm
  · exact hge hm hmk

/-- Main loop theorem for `ufGrowLoopC`: executes exact `UnionFind.grow` rounds until a fixed
point is reached, matching `finalHalves` in `O((|V| + |E|) (log₂(|V| + |E|) + 1))` operations. -/
theorem ufGrowLoopC_spec {σ : V → F2} {ε : Finset E} :
    ∀ (rounds k : ℕ) {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E} {cands : List (V ⊕ E)},
      let H := (grow ends O σ)^[k] (initHalves ε)
      grownSet st.grown = H →
      DSUInv ends O σ H rep st →
      ActiveCands ends O σ H rep cands →
      2 * Fintype.card E - H.card + 1 ≤ rounds →
      let fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
      let res := ufGrowLoopC ends fuel rounds st cands
      grownSet res.val.grown = finalHalves ends O σ ε ∧
      res.cost ≤
        3 * ufPot rep st + cands.length * (fuel + 5) +
          (2 * Fintype.card E - H.card) * (3 * fuel + 16) := by
  intro rounds
  induction rounds with
  | zero => intro k _ _ _ _ _ _ _ h; omega
  | succ rounds ih =>
    intro k rep st cands H hgrown hinv hact hrounds
    dsimp only
    set fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1 with hfuel
    have hD0 : DrainRoundInv ends O σ H rep ∅ st [] :=
      ⟨hinv, fun _ h => by simp at h, List.nodup_nil,
        fun h => by simp, fun h => by rw [← hgrown]; simp [grownSet]⟩
    obtain ⟨hgcCost, drained, hdrCands, _, hD1⟩ := growCandidatesC_spec cands hD0
    rw [← hfuel] at hgcCost
    rcases hgr : Costed.foldlC (growCandidateC fuel) cands (st, []) with ⟨⟨st1, roundEdges⟩, cgrow⟩
    rw [hgr] at hgcCost hD1
    dsimp only at hgcCost hD1
    have hroundEq : H ∪ roundEdges.toFinset = grow ends O σ H := by
      classical
      ext h
      simp only [mem_union, List.mem_toFinset, hD1.edges_mem]
      unfold grow
      simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (h0 | ⟨_, r, hr, p, hp, hinc⟩)
        · exact Or.inl h0
        · have hrId := (hD1.drained_sub r hr).1
          refine Or.inr ⟨r, (hD1.drained_sub r hr).2, ?_⟩
          rcases hinc with rfl | rfl
          · exact Or.inl ((hinv.reach_iff r _).1 (hrId.trans hp.symm))
          · exact Or.inr ((hinv.reach_iff r _).1 (hrId.trans hp.symm))
      · rintro (h0 | ⟨p, hodd, hreach⟩)
        · exact Or.inl h0
        · by_cases hh0 : h ∈ H
          · exact Or.inl hh0
          · refine Or.inr ⟨hh0, rep p, ?_, ?_⟩
            · have hq : ∃ q, rep q = rep p ∧ Incident ends h q := by
                rcases hreach with hr | hr
                · exact ⟨.inl (endOf ends h), ((hinv.reach_iff p _).2 hr).symm, Or.inl rfl⟩
                · exact ⟨.inr h.1, ((hinv.reach_iff p _).2 hr).symm, Or.inr rfl⟩
              have hoddR : IsOdd ends O H σ (rep p) := by
                have hrp : (halfGraph ends H).Reachable p (rep p) :=
                  (hinv.reach_iff p (rep p)).1 (hinv.rep_idem p).symm
                refine ⟨fun v hv => hodd.1 v (hrp.trans hv), ?_⟩
                rw [← hodd.2]
                congr 1; ext v
                simp only [mem_filter, mem_univ, true_and]
                exact ⟨fun hv => hrp.trans hv, fun hv => hrp.symm.trans hv⟩
              obtain ⟨c, hc, hcr⟩ := hact (rep p) (hinv.rep_idem p) hoddR ⟨h, hh0, hq⟩
              rw [← hcr]
              exact hdrCands c hc (hcr.symm ▸ hoddR)
            · rcases hreach with hr | hr
              · exact ⟨.inl (endOf ends h), ((hinv.reach_iff p _).2 hr).symm, Or.inl rfl⟩
              · exact ⟨.inr h.1, ((hinv.reach_iff p _).2 hr).symm, Or.inr rfl⟩
    cases roundEdges with
    | nil =>
      have hfix : grow ends O σ H = H := by simpa using hroundEq.symm
      have hEqFin : H = finalHalves ends O σ ε :=
        eq_iterate_of_fixed (grow ends O σ) hfix (grow_finalHalves σ ε)
      have hloopEq : ufGrowLoopC ends fuel (rounds + 1) st cands = ⟨st1, cgrow + 0⟩ := by
        conv_lhs => unfold ufGrowLoopC
        dsimp only [Bind.bind, Pure.pure]
        rw [hgr]
      rw [hloopEq]; dsimp only
      refine ⟨?_, ?_⟩
      · rw [← hEqFin]
        ext h; simp [grownSet, hD1.grown_iff]
      · omega
    | cons h0 hs =>
      set rE := h0 :: hs
      have hdisj : Disjoint H rE.toFinset :=
        Finset.disjoint_left.2 fun h hH hr => ((hD1.edges_mem h).1 (List.mem_toFinset.1 hr)).1 hH
      have hcardH1 : (grow ends O σ H).card = H.card + rE.length := by
        rw [← hroundEq, Finset.card_union_of_disjoint hdisj,
          List.toFinset_card_of_nodup hD1.edges_nodup]
      have hcardLe : (grow ends O σ H).card ≤ 2 * Fintype.card E := by
        have := Finset.card_le_univ (grow ends O σ H)
        rw [Fintype.card_prod, Fintype.card_bool] at this
        omega
      have hrEPos : 1 ≤ rE.length := by simp [rE]
      obtain ⟨hfCost, hfg, hlenNext, rep2, hedg2, _, hpot2, hinv2⟩ :=
        fuseListC_spec rE (cands := []) hD1.dsu
      rw [← hfuel] at hfCost
      rcases hfs : Costed.foldlC (fuseStepC ends fuel) rE (st1, []) with ⟨⟨st2, nextCands⟩, cfuse⟩
      rw [hfs] at hfCost hfg hlenNext hedg2 hpot2 hinv2
      dsimp only at hfCost hfg hlenNext hedg2 hpot2 hinv2
      rw [hroundEq] at hinv2
      have hH1 : grow ends O σ H = (grow ends O σ)^[k + 1] (initHalves ε) :=
        (Function.iterate_succ_apply' (grow ends O σ) k (initHalves ε)).symm
      have hgrown2 : grownSet st2.grown = (grow ends O σ)^[k + 1] (initHalves ε) := by
        rw [← hH1, ← hroundEq]
        ext h; simp [grownSet, hfg, hD1.grown_iff]
      have hact2 :
          ActiveCands ends O σ ((grow ends O σ)^[k + 1] (initHalves ε)) rep2 nextCands := by
        classical
        intro r hr hodd ⟨h', hh', p, hp, hinc⟩
        rw [← hH1] at hh' hodd
        by_cases htouch : ∃ e ∈ rE, rep2 (.inl (endOf ends e)) = r
        · obtain ⟨e, he, her⟩ := htouch
          obtain ⟨w, hw, hwe⟩ := hedg2 e he
          exact ⟨w, hw, hwe.trans her⟩
        · exfalso
          push Not at htouch
          -- `r`'s component contains no newly grown edge of `rE`, so it was unchanged from `H`.
          have hwalk : ∀ {a c}, (halfGraph ends (grow ends O σ H)).Walk a c →
              rep2 c = r → (halfGraph ends H).Reachable a c := by
            intro a c w
            induction w with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons a b c hab hrest ihw =>
              intro hcr
              have haR : rep2 a = r := by
                have hac : (halfGraph ends (grow ends O σ H)).Reachable a c :=
                  SimpleGraph.Walk.reachable (SimpleGraph.Walk.cons hab hrest)
                exact ((hinv2.reach_iff a c).2 hac).trans hcr
              obtain ⟨he, hhe, hpair⟩ := hab
              rw [← hroundEq, mem_union, List.mem_toFinset] at hhe
              rcases hhe with hH | hrE
              · have hadj : (halfGraph ends H).Adj a b := ⟨he, hH, hpair⟩
                exact hadj.reachable.trans (ihw hcr)
              · exfalso
                have h1 : rep2 (.inl (endOf ends he)) = rep2 a := by
                  rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
                  · rfl
                  · exact (hinv2.reach_iff _ _).2
                      (adj_of_mem (hroundEq ▸ mem_union_right _
                        (List.mem_toFinset.2 hrE))).reachable
                exact htouch he hrE (h1.trans haR)
          have hcompEq : ∀ x, rep2 x = r ↔ (halfGraph ends H).Reachable p x := by
            intro x
            constructor
            · intro hxr
              have hreach2 : (halfGraph ends (grow ends O σ H)).Reachable p x :=
                (hinv2.reach_iff p x).1 (hp.trans hxr.symm)
              obtain ⟨w⟩ := hreach2
              exact hwalk w hxr
            · intro hrH
              have hreach2 : (halfGraph ends (grow ends O σ H)).Reachable p x :=
                reachable_mono_halfGraph (subset_grow σ H) hrH
              exact ((hinv2.reach_iff p x).2 hreach2).symm.trans hp
          have hoddH : IsOdd ends O H σ p := by
            refine ⟨fun v hv => hodd.1 v ((hinv2.reach_iff r (.inl v)).1
                (hr.trans ((hcompEq (.inl v)).2 hv).symm)), ?_⟩
            rw [← hodd.2]
            congr 1; ext v
            simp only [mem_filter, mem_univ, true_and]
            rw [← hcompEq (.inl v), ← hinv2.reach_iff, hr, eq_comm]
          have hmemGrow : h' ∈ grow ends O σ H := by
            unfold grow
            refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, p, hoddH, ?_⟩)
            rcases hinc with rfl | rfl
            · exact Or.inl (SimpleGraph.Reachable.refl _)
            · exact Or.inr (SimpleGraph.Reachable.refl _)
          exact hh' hmemGrow
      have hrounds' : 2 * Fintype.card E - ((grow ends O σ)^[k + 1] (initHalves ε)).card + 1 ≤
          rounds := by
        rw [← hH1]; omega
      obtain ⟨hfin, htailCost⟩ := ih (k + 1) hgrown2 (hH1 ▸ hinv2) hact2 hrounds'
      have hloopEq : ufGrowLoopC ends fuel (rounds + 1) st cands =
          ⟨(ufGrowLoopC ends fuel rounds st2 nextCands).val,
           cgrow + (cfuse + (ufGrowLoopC ends fuel rounds st2 nextCands).cost)⟩ := by
        conv_lhs => unfold ufGrowLoopC
        dsimp only [Bind.bind]
        rw [hgr, hfs]
      rw [hloopEq]; dsimp only
      refine ⟨hfin, ?_⟩
      simp only [List.length_nil, zero_add] at hlenNext
      rw [← hH1, hlenNext] at htailCost
      have hsub : 2 * Fintype.card E - H.card =
          rE.length + (2 * Fintype.card E - (grow ends O σ H).card) := by omega
      rw [hsub, add_mul]
      have hmul : rE.length * (2 * fuel + 11) + rE.length * (fuel + 5) =
          rE.length * (3 * fuel + 16) := by ring
      omega

/-! ### Top-level theorems for `ufGrowC` and `decodeUFC` -/

theorem initEdgesC_spec (ends : E → V × V) (erased : E → Bool) {σ : V → F2}
    (l : List E) {H : Finset (E × Bool)} {rep : (V ⊕ E) → (V ⊕ E)} {st : UFState V E}
    (hgrown : grownSet st.grown = H) (hinv : DSUInv ends O σ H rep st) :
    let fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    let res := Costed.foldlC (initEdgeStepC ends erased fuel) l st
    let H' := H ∪ ((l.toFinset.filter fun e => erased e = true) ×ˢ univ)
    res.cost ≤ l.length * (4 * fuel + 21) ∧
    grownSet res.val.grown = H' ∧
    ∃ rep', ufPot rep' res.val ≤ ufPot rep st ∧ DSUInv ends O σ H' rep' res.val := by
  induction l generalizing H rep st with
  | nil =>
    exact ⟨by simp [Costed.foldlC], by simpa [Costed.foldlC] using hgrown, rep, le_rfl,
      by simpa [Costed.foldlC] using hinv⟩
  | cons e l ih =>
    set fuel := Nat.log 2 (Fintype.card (V ⊕ E)) + 1
    obtain ⟨hc1, hg1, rep1, hpot1, hinv1⟩ := initEdgeStepC_spec ends erased hgrown hinv e
    rcases hs1 : initEdgeStepC ends erased fuel st e with ⟨st1, c1⟩
    rw [hs1] at hc1 hg1 hpot1 hinv1
    obtain ⟨hc2, hg2, rep2, hpot2, hinv2⟩ := ih hg1 hinv1
    have hunion : (if erased e = true then insert (e, true) (insert (e, false) H) else H) ∪
        ((l.toFinset.filter fun e => erased e = true) ×ˢ univ) =
        H ∪ (((e :: l).toFinset.filter fun e => erased e = true) ×ˢ univ) := by
      ext ⟨e', side⟩
      by_cases hb : erased e = true
      · simp only [hb, ite_true, mem_union, mem_insert, mem_product, mem_filter, List.toFinset_cons,
          mem_univ, and_true, Prod.mk.injEq]
        cases side <;> by_cases he : e' = e <;> simp [he, hb]
      · simp only [hb, mem_union, mem_product, mem_filter, List.toFinset_cons,
          mem_univ, and_true]
        by_cases he : e' = e
        · subst he; simp [hb]
        · simp [he]
    refine ⟨?_, ?_, rep2, ?_, ?_⟩
    · simp only [Costed.foldlC, hs1, List.length_cons]
      dsimp only at hc1 hc2 ⊢
      have hsm : (l.length + 1) * (4 * fuel + 21) =
          l.length * (4 * fuel + 21) + (4 * fuel + 21) := by ring
      rw [hsm]
      have hc1' : c1 ≤ 4 * fuel + 20 := hc1
      omega
    · simp only [Costed.foldlC, hs1]
      rwa [hunion] at hg2
    · simp only [Costed.foldlC, hs1]
      exact hpot2.trans hpot1
    · simp only [Costed.foldlC, hs1]
      rwa [hunion] at hinv2

/-- **Main theorem for `ufGrowC`**: computes the exact grown erasure `UnionFind.ufErasure` in
`O((|V| + |E|) (log₂(|V| + |E|) + 1))` elementary RAM operations. -/
theorem ufGrowC_spec (ends : E → V × V) (O : V → Prop) [DecidablePred O]
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) (σ : V → F2) :
    let ε : Finset E := univ.filter fun e => erased e = true
    let res := ufGrowC ends O vList eList erased σ
    let N := Fintype.card V + Fintype.card E
    (univ.filter fun e => res.val e = true) = ufErasure ends O σ ε ∧
    res.cost ≤ 10 * N * (Nat.log 2 N + 1) + 86 * N + 2 := by
  dsimp only
  have hvLen : vList.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hvNodup]
    congr 1; ext v; simp [hvAll v]
  have heLen : eList.length = Fintype.card E := by
    rw [← List.toFinset_card_of_nodup heNodup]
    congr 1; ext e; simp [heAll e]
  have hcardSum : Fintype.card (V ⊕ E) = Fintype.card V + Fintype.card E := Fintype.card_sum
  set N := Fintype.card V + Fintype.card E
  set fuel := Nat.log 2 N + 1
  have hfuelEq : Nat.log 2 (vList.length + eList.length) + 1 = fuel := by rw [hvLen, heLen]
  have hfuelCard : Nat.log 2 (Fintype.card (V ⊕ E)) + 1 = fuel := by rw [hcardSum]
  set ε : Finset E := univ.filter fun e => erased e = true
  obtain ⟨hbCost, hbSum, hbMem⟩ := initBdryC_spec ends heAll
  set bdryC := Costed.foldlC (initBdryStepC ends) eList (fun _ => .nil)
  set st0 : UFState V E := {
    par := id
    sz := fun _ => 1
    parity := Sum.elim σ (fun _ => 0)
    hasOpen := Sum.elim (fun v => decide (O v)) (fun _ => false)
    bdry := bdryC.val
    grown := fun _ => false }
  have hgrown0 : grownSet st0.grown = ∅ := by ext h; simp [grownSet, st0]
  have hinv0 : DSUInv ends O σ ∅ id st0 := by
    refine ⟨fun _ => rfl, fun _ => by simp [st0], fun _ => rfl, fun _ => le_rfl,
      fun x => Fintype.card_pos_iff.2 ⟨x⟩, fun r _ => by simp [st0, Finset.filter_eq'],
      fun _ h => absurd rfl h,
      fun x y => ?_, fun r _ => ?_, fun r _ => ?_, fun r _ h hm => ?_,
      fun r _ h p hp hinc _ => ?_⟩
    · constructor
      · rintro rfl; exact SimpleGraph.Reachable.refl _
      · intro hr
        obtain ⟨w⟩ := hr
        cases w with
        | nil => rfl
        | cons hab _ => obtain ⟨_, hh, _⟩ := hab; cases hh
    · cases r with
      | inl v =>
        simp only [st0, Sum.elim_inl, id_eq]
        have hsing : (univ.filter fun v' : V => (Sum.inl v' : V ⊕ E) = .inl v) = {v} := by
          ext v'; simp
        rw [hsing, Finset.sum_singleton]
      | inr e =>
        simp only [st0, Sum.elim_inr, id_eq]
        have hemp : (univ.filter fun v' : V => (Sum.inl v' : V ⊕ E) = .inr e) = ∅ := by
          ext v'; simp
        rw [hemp, Finset.sum_empty]
    · cases r with
      | inl v => simp [st0]
      | inr e => simp [st0]
    · exact ⟨r, rfl, (hbMem r h).1 hm⟩
    · exact (hbMem r h).2 (hp ▸ hinc)
  have hpot0 : ufPot id st0 ≤ Fintype.card V + 8 * Fintype.card E := by
    unfold ufPot
    have h1 : (univ.filter fun x : V ⊕ E => id x = x) = univ := by ext x; simp
    rw [h1, Finset.card_univ, hcardSum]
    dsimp only [st0]
    omega
  obtain ⟨hieCost, hieGrown, rep1, hpot1, hinv1⟩ := initEdgesC_spec ends erased eList hgrown0 hinv0
  rw [hfuelCard] at hieCost hieGrown hpot1 hinv1
  have hinitEq :
      (∅ : Finset (E × Bool)) ∪ ((eList.toFinset.filter fun e => erased e = true) ×ˢ univ) =
      initHalves ε := by
    ext ⟨e, side⟩
    simp [initHalves, ε, heAll e]
  rw [hinitEq] at hieGrown hinv1
  set initC := Costed.foldlC (initEdgeStepC ends erased fuel) eList st0
  have hact1 : ActiveCands ends O σ (initHalves ε) rep1 (vList.map Sum.inl) := by
    classical
    intro r hr hodd _
    have hsum : ∑ v ∈ univ.filter (fun v => (halfGraph ends (initHalves ε)).Reachable r (.inl v)),
        σ v = 1 := hodd.2
    have hne :
        (univ.filter fun v => (halfGraph ends (initHalves ε)).Reachable r (.inl v)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    obtain ⟨v, hv⟩ := hne
    have hrv : rep1 (.inl v) = r :=
      (hr.symm.trans ((hinv1.reach_iff r (.inl v)).2 (mem_filter.1 hv).2)).symm
    exact ⟨.inl v, List.mem_map.2 ⟨v, hvAll v, rfl⟩, hrv⟩
  have hrounds1 : 2 * Fintype.card E - (initHalves ε).card + 1 ≤ 2 * eList.length + 1 := by
    rw [heLen]; omega
  obtain ⟨hfinGrown, hloopCost⟩ :=
    ufGrowLoopC_spec (σ := σ) (ε := ε) (2 * eList.length + 1) 0 hieGrown hinv1 hact1 hrounds1
  rw [hfuelCard] at hfinGrown hloopCost
  set loopC := ufGrowLoopC ends fuel (2 * eList.length + 1) initC.val (vList.map Sum.inl)
  have hgrowEq : ufGrowC ends O vList eList erased σ =
      ⟨fun e => loopC.val.grown (e, false) && loopC.val.grown (e, true),
       bdryC.cost + (initC.cost + (1 + (loopC.cost + 1)))⟩ := by
    dsimp only [ufGrowC, Costed.op, Bind.bind]
    rw [hfuelEq]
  rw [hgrowEq]
  refine ⟨?_, ?_⟩
  · ext e
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, ufErasure, grownEdges]
    have hmem : ∀ h, loopC.val.grown h = true ↔ h ∈ finalHalves ends O σ ε := by
      intro h; rw [← hfinGrown]; simp [grownSet, loopC]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hmem _).1 h1, (hmem _).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨(hmem _).2 h1, (hmem _).2 h2⟩⟩
  · dsimp only at hbCost hieCost hloopCost hpot1 ⊢
    have hlenMap : (vList.map (Sum.inl : V → V ⊕ E)).length = Fintype.card V := by
      simp [hvLen]
    rw [hlenMap] at hloopCost
    have hle1 : 2 * Fintype.card E - (initHalves ε).card ≤ 2 * Fintype.card E := Nat.sub_le _ _
    have hmul1 : (2 * Fintype.card E - (initHalves ε).card) * (3 * fuel + 16) ≤
        2 * Fintype.card E * (3 * fuel + 16) := Nat.mul_le_mul_right _ hle1
    have hinitCost : initC.cost ≤ Fintype.card E * (4 * fuel + 21) := by
      rw [← heLen]; exact hieCost
    have hloopCost' : loopC.cost ≤ 3 * ufPot rep1 initC.val + Fintype.card V * (fuel + 5) +
        (2 * Fintype.card E - (initHalves ε).card) * (3 * fuel + 16) := hloopCost
    have hbound :
        bdryC.cost + (initC.cost + (1 + (loopC.cost + 1))) ≤
          5 * Fintype.card E + Fintype.card E * (4 * fuel + 21) + 2 +
          (3 * (Fintype.card V + 8 * Fintype.card E) +
            Fintype.card V * (fuel + 5) + 2 * Fintype.card E * (3 * fuel + 16)) := by
      omega
    have hlin :
        5 * Fintype.card E + Fintype.card E * (4 * fuel + 21) + 2 +
          (3 * (Fintype.card V + 8 * Fintype.card E) +
            Fintype.card V * (fuel + 5) + 2 * Fintype.card E * (3 * fuel + 16)) ≤
          10 * N * fuel + 86 * N + 2 := by
      have hN : N = Fintype.card V + Fintype.card E := rfl
      have hF : Fintype.card V * fuel + 10 * Fintype.card E * fuel ≤ 10 * N * fuel := by
        rw [hN]; nlinarith
      nlinarith
    exact hbound.trans hlin

/-- **End-to-end specification of `UnionFind.decodeUFC`** (Algorithms 1 and 2 of
Delfosse–Nickerson + linear-time BFS peeling):
1. Runs in `≤ 10 N (log₂ N + 1) + 102 N + 2` RAM operations (`N = |V| + |E|`).
2. Executes an explicit `Peeling.Run` on a spanning relative forest of `UnionFind.ufErasure`.
3. Returns a consistent correction inside `UnionFind.ufErasure` for every realizable syndrome.
4. Corrects every error `z` with `|ε| + 2 |supp(z) \ ε| < d` (Theorem 1 of Delfosse–Nickerson)
   whenever every relative cycle of weight `< d` is a stabilizer. -/
theorem decodeUFC_spec (ends : E → V × V) (O : V → Prop) [DecidablePred O]
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) (σ : V → F2) :
    let ε : Finset E := univ.filter fun e => erased e = true
    let res := decodeUFC ends O vList eList erased σ
    let N := Fintype.card V + Fintype.card E
    res.cost ≤ 10 * N * (Nat.log 2 N + 1) + 102 * N + 2 ∧
    (∃ F σ', IsForest ends O F ∧ Spans ends O (ufErasure ends O σ ε) F ∧
      Run ends O (F, σ, 0) (∅, σ', res.val)) ∧
    (∀ z : E → F2, relBd ends O z = σ →
      res.val ∈ supp (ufErasure ends O σ ε) ∧ relBd ends O res.val = σ) := by
  set ε : Finset E := univ.filter fun e => erased e = true
  set growRes := ufGrowC ends O vList eList erased σ
  obtain ⟨hufEq, hgrowCost⟩ := ufGrowC_spec ends O hvNodup hvAll heNodup heAll erased σ
  obtain ⟨hF, hS, ⟨σ', hrun⟩, hpeelCost, hcons⟩ :=
    Peeling.decodeLinearC_spec ends O hvNodup hvAll heNodup heAll growRes.val σ
  rw [hufEq] at hS hcons
  refine ⟨?_, ⟨_, σ', hF, hS, hrun⟩, fun z hσ => ?_⟩
  · change growRes.cost +
      (Peeling.decodeLinearC ends O vList eList growRes.val σ).cost ≤ _
    have hgc : growRes.cost ≤
        10 * (Fintype.card V + Fintype.card E) *
          (Nat.log 2 (Fintype.card V + Fintype.card E) + 1) +
        86 * (Fintype.card V + Fintype.card E) + 2 := hgrowCost
    omega
  · subst hσ
    obtain ⟨w, hw, hwσ⟩ := realisable_ufErasure (ends := ends) (O := O) (z := z) ε
    exact hcons w hw hwσ

omit [Fintype V] in
/-- **Theorem 1 of Delfosse–Nickerson for `UnionFind.decodeUFC`**: whenever every relative cycle
of weight `< d` lies in the stabilizer space `S` and `|ε| + 2 |supp(z) \ ε| < d`, the computable
`O(N log N)` Union–Find decoder returns `C` with `z + C ∈ S`. -/
theorem decodeUFC_corrects (ends : E → V × V) (O : V → Prop) [DecidablePred O]
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → hammingNorm w < d → w ∈ S)
    {erased : E → Bool} {z : E → F2}
    (hts : #(univ.filter fun e => erased e = true) +
      2 * #(univ.filter (z · ≠ 0) \ univ.filter fun e => erased e = true) < d) :
    z + (decodeUFC ends O vList eList erased (relBd ends O z)).val ∈ S := by
  let _ : Fintype V := ⟨vList.toFinset, fun v => List.mem_toFinset.2 (hvAll v)⟩
  obtain ⟨_, ⟨F, σ', hF, hS, hrun⟩, _⟩ :=
    decodeUFC_spec ends O hvNodup hvAll heNodup heAll erased (relBd ends O z)
  exact uf_corrects hd hts hF hS hrun

end Proofs

end UnionFind
