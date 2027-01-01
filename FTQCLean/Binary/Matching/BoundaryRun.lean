/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Blossom.Run
import FTQCLean.Binary.Matching.DecoderReduction

/-!
# End-to-end computable polynomial-time boundary-graph matching decoder

`FTQCLean.Binary.Matching.DecoderReduction` proves that minimum-weight matching decoding on an
arbitrary finite graph `(V, E, ends)` with open boundary vertices `O` reduces to maximum-weight
matching on the corrected boundary graph `Edmonds.boundaryGraph` of `2m` nodes (`m` defects plus
`m` virtual boundary nodes), using `MatchingDecoder.chainOf` and `Blossom.algorithm_correct`.

This file replaces every noncomputable step—defect enumeration, all-pairs / boundary shortest-path
computation, boundary-graph weight construction, Edmonds' blossom algorithm, partner extraction,
and shortest-path chain routing—with a single **100% computable** function
`BoundaryMatching.decodeFullC` in the `Costed` RAM monad (`Costed`).

## Algorithm and cost breakdown

Given exhaustive nodup lists `vList : List V` (`|V|`) and `eList : List E` (`|E|`) and a raw
syndrome `σ : V → F2` with `m = |Defect σ|` defects:

1. **Defect extraction** (`defectsOfVertsC`): scans `vList` in `2 |V|` operations.
2. **Shortest-path tables** (`bfRunC`): runs unweighted Bellman–Ford (`|V|` passes over `eList`)
   once from the open vertices `O` and once from each defect `u`, building exact distances and
   parent-edge pointers in `≤ (m + 1) (12 |V| |E| + 5 |V| + 1)` operations.
3. **Blossom matching** (`Edmonds.Blossom.Impl.run`): runs the `O(n³)` primal-dual blossom
   implementation on `Edmonds.boundaryGraph` (`2m` vertices) with table-backed rational weights
   `C - d` (`C = m (|E| + 1) + 1`), taking `≤ 20000 (2m)³ = 160000 m³` operations.
4. **Partner extraction and parent-pointer routing** (`routeMatchedC`, `traceChainC`): scans the
   `m` defects, traces each internal pair `(u, v)` along `u`'s parent tree and each
   boundary-matched defect `u` along `O`'s parent tree, and toggles edges into the output chain in
   `≤ m (2 m + 3 |V| + 6)` operations.

## Main statements

* `BoundaryMatching.decodeFullC`: 100% computable end-to-end `Costed` minimum-weight matching
  decoder on any finite graph with open vertices.
* `BoundaryMatching.decodeFullC_cost_le`: unconditional polynomial RAM step-count bound in
  `(m, |V|, |E|)`.
* `BoundaryMatching.decodeFullC_spec`: whenever `σ` is realizable (`∃ w₀, relBd ends O w₀ = σ`),
  `decodeFullC` returns a chain of exact syndrome `σ` and globally minimum Hamming weight within
  the polynomial RAM step bound.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.1–§17.2.2 (Algorithm 17.6); E. Dennis, A. Kitaev, A. Landahl and J. Preskill,
arXiv:quant-ph/0110143, §5.1; A. G. Fowler, arXiv:1206.0800v2.
-/

open Finset Edmonds Peeling MatchingDecoder

namespace BoundaryMatching

section Computable

variable {V E : Type}

/-! ### Stage 1: Defect extraction -/

/-- Scan `vs` to collect the defects of `σ` in `2 * vs.length` elementary operations. -/
def defectsOfVertsC (σ : V → F2) : List V → Costed (List (Defect σ))
  | [] => pure []
  | v :: vs => do
    let _val ← Costed.op (σ v)
    let rest ← defectsOfVertsC σ vs
    if h : σ v ≠ 0 then
      Costed.op (⟨v, h⟩ :: rest)
    else
      Costed.op rest

theorem mem_defectsOfVertsC (σ : V → F2) (vs : List V) (d : Defect σ) :
    d ∈ (defectsOfVertsC σ vs).val ↔ d.val ∈ vs := by
  induction vs with
  | nil => simp [defectsOfVertsC]
  | cons v vs ih =>
    unfold defectsOfVertsC
    simp only [Costed.bind_val]
    by_cases h : σ v ≠ 0
    · rw [dite_eq_left h]
      simp only [Costed.op_val, List.mem_cons, ih]
      exact ⟨fun h' => h'.imp (fun h1 => by rw [h1]) id,
        fun h' => h'.imp (fun h1 => Subtype.ext h1) id⟩
    · rw [dite_eq_right h]
      simp only [Costed.op_val, List.mem_cons, ih]
      exact ⟨fun h' => Or.inr h', fun h' => h'.resolve_left (fun h1 => h (h1 ▸ d.property))⟩

theorem nodup_defectsOfVertsC (σ : V → F2) {vs : List V} (hnd : vs.Nodup) :
    (defectsOfVertsC σ vs).val.Nodup := by
  induction vs with
  | nil => simp [defectsOfVertsC]
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    unfold defectsOfVertsC
    simp only [Costed.bind_val]
    by_cases h : σ v ≠ 0
    · rw [dite_eq_left h]
      simp only [Costed.op_val, List.nodup_cons]
      exact ⟨fun hm => hnd.1 ((mem_defectsOfVertsC σ vs ⟨v, h⟩).mp hm), ih hnd.2⟩
    · rw [dite_eq_right h]
      exact ih hnd.2

theorem defectsOfVertsC_cost (σ : V → F2) (vs : List V) :
    (defectsOfVertsC σ vs).cost = 2 * vs.length := by
  induction vs with
  | nil => simp [defectsOfVertsC]
  | cons v vs ih =>
    unfold defectsOfVertsC
    simp only [Costed.bind_cost, Costed.op_cost, List.length_cons]
    by_cases h : σ v ≠ 0
    · rw [dite_eq_left h]; simp only [Costed.op_cost]; omega
    · rw [dite_eq_right h]; simp only [Costed.op_cost]; omega

/-! ### Stage 2: Unweighted multi-source Bellman–Ford shortest-path tree -/

/-- Distance and parent-edge arrays for an unweighted shortest-path tree. -/
structure BFState (V E : Type) where
  /-- Shortest distance found so far from the source set (`none` = unreachable so far). -/
  dist : V → Option ℕ
  /-- Parent edge and predecessor vertex along a strictly shorter path. -/
  par : V → Option (E × V)

/-- Initialize a Bellman–Ford state from a computable source predicate `isSource`. -/
def bfInitC (vList : List V) (isSource : V → Bool) : Costed (BFState V E) := do
  let dist ← Costed.tab vList fun v => do
    let b ← Costed.op (isSource v)
    Costed.op (if b then some 0 else none)
  let par ← Costed.tab vList fun _ => Costed.op (none : Option (E × V))
  pure ⟨dist, par⟩

theorem bfInitC_cost_le (vList : List V) (isSource : V → Bool) :
    (bfInitC (E := E) vList isSource).cost ≤ 5 * vList.length := by
  unfold bfInitC
  simp only [Costed.bind_cost, Costed.pure_cost, add_zero]
  have h1 : (Costed.tab vList fun v => do
      let b ← Costed.op (isSource v)
      Costed.op (if b then some 0 else none)).cost ≤ vList.length * 3 :=
    Costed.tab_cost_le vList _ fun _ _ => by simp
  have h2 : (Costed.tab vList fun _ => Costed.op (none : Option (E × V))).cost ≤
      vList.length * 2 :=
    Costed.tab_cost_le vList _ fun _ _ => by simp
  omega

/-- Relax one directed orientation `u → v` of edge `e`. -/
def relaxDirC [DecidableEq V] (u v : V) (e : E) (st : BFState V E) : Costed (BFState V E) := do
  let du ← Costed.op (st.dist u)
  match du with
  | none => pure st
  | some d => do
    let dv ← Costed.op (st.dist v)
    let better ← Costed.op (match dv with | none => true | some d' => decide (d + 1 < d'))
    if better then do
      let dist' ← Costed.op (Function.update st.dist v (some (d + 1)))
      let par' ← Costed.op (Function.update st.par v (some (e, u)))
      pure ⟨dist', par'⟩
    else
      pure st

theorem relaxDirC_cost_le [DecidableEq V] (u v : V) (e : E) (st : BFState V E) :
    (relaxDirC u v e st).cost ≤ 5 := by
  unfold relaxDirC
  simp only [Costed.bind_cost, Costed.op_cost, Costed.op_val]
  cases st.dist u with
  | none => simp
  | some d =>
    simp only [Costed.bind_cost, Costed.op_cost, Costed.op_val]
    cases st.dist v with
    | none => simp
    | some d' =>
      by_cases h : d + 1 < d' <;> simp [h]

/-- Relax both orientations of edge `e`. -/
def relaxEdgeC [DecidableEq V] (ends : E → V × V) (st : BFState V E) (e : E) :
    Costed (BFState V E) := do
  let p ← Costed.op (ends e)
  let st1 ← relaxDirC p.1 p.2 e st
  relaxDirC p.2 p.1 e st1

theorem relaxEdgeC_cost_le [DecidableEq V] (ends : E → V × V) (st : BFState V E) (e : E) :
    (relaxEdgeC ends st e).cost ≤ 11 := by
  unfold relaxEdgeC
  simp only [Costed.bind_cost, Costed.op_cost, Costed.op_val]
  have h1 := relaxDirC_cost_le (ends e).1 (ends e).2 e st
  have h2 := relaxDirC_cost_le (ends e).2 (ends e).1 e
    (relaxDirC (ends e).1 (ends e).2 e st).val
  omega

/-- One full pass over `eList`, relaxing every edge in both directions. -/
def bfPassC [DecidableEq V] (ends : E → V × V) (eList : List E) (st : BFState V E) :
    Costed (BFState V E) :=
  Costed.foldlC (relaxEdgeC ends) eList st

theorem bfPassC_cost_le [DecidableEq V] (ends : E → V × V) (eList : List E) (st : BFState V E) :
    (bfPassC ends eList st).cost ≤ 12 * eList.length := by
  have h := Costed.foldlC_cost_le (relaxEdgeC ends) (l := eList) (k := 11)
    (fun s e _ => relaxEdgeC_cost_le ends s e) st
  have : eList.length * (11 + 1) = 12 * eList.length := by ring
  exact this ▸ h

/-- Iterate `bfPassC` `k` times. -/
def bfIterC [DecidableEq V] (ends : E → V × V) (eList : List E) :
    ℕ → BFState V E → Costed (BFState V E)
  | 0, st => pure st
  | k + 1, st => do
    let st1 ← bfPassC ends eList st
    bfIterC ends eList k st1

theorem bfIterC_cost_le [DecidableEq V] (ends : E → V × V) (eList : List E) (k : ℕ)
    (st : BFState V E) : (bfIterC ends eList k st).cost ≤ 12 * k * eList.length := by
  induction k generalizing st with
  | zero => simp [bfIterC]
  | succ k ih =>
    unfold bfIterC
    simp only [Costed.bind_cost]
    have h1 := bfPassC_cost_le ends eList st
    have h2 := ih (bfPassC ends eList st).val
    have : 12 * (k + 1) * eList.length = 12 * eList.length + 12 * k * eList.length := by ring
    omega

/-- Run multi-source unweighted Bellman–Ford for `rounds` passes from `isSource`. -/
def bfRunC [DecidableEq V] (ends : E → V × V) (vList : List V) (eList : List E) (rounds : ℕ)
    (isSource : V → Bool) : Costed (BFState V E) := do
  let st0 ← bfInitC vList isSource
  bfIterC ends eList rounds st0

theorem bfRunC_cost_le [DecidableEq V] (ends : E → V × V) (vList : List V) (eList : List E)
    (rounds : ℕ) (isSource : V → Bool) :
    (bfRunC ends vList eList rounds isSource).cost ≤
      5 * vList.length + 12 * rounds * eList.length := by
  unfold bfRunC
  simp only [Costed.bind_cost]
  have h1 := bfInitC_cost_le (E := E) vList isSource
  have h2 := bfIterC_cost_le ends eList rounds (bfInitC vList isSource).val
  omega

/-! ### Stage 3: Computable parent-pointer chain routing -/

/-- Trace parent pointers from `v` for at most `fuel` steps, toggling each traversed edge in
`ch`. -/
def traceChainC [DecidableEq E] (par : V → Option (E × V)) :
    ℕ → V → (E → F2) → Costed (E → F2)
  | 0, _, ch => pure ch
  | fuel + 1, v, ch => do
    let p ← Costed.op (par v)
    match p with
    | none => pure ch
    | some (e, u) => do
      let cur ← Costed.op (ch e)
      let ch' ← Costed.op (Function.update ch e (cur + 1))
      traceChainC par fuel u ch'

theorem traceChainC_cost_le [DecidableEq E] (par : V → Option (E × V)) (fuel : ℕ) (v : V)
    (ch : E → F2) : (traceChainC par fuel v ch).cost ≤ 3 * fuel := by
  induction fuel generalizing v ch with
  | zero => simp [traceChainC]
  | succ fuel ih =>
    unfold traceChainC
    simp only [Costed.bind_cost, Costed.op_cost, Costed.op_val]
    cases par v with
    | none => simp only [Costed.pure_cost]; omega
    | some p =>
      simp only [Costed.bind_cost, Costed.op_cost, Costed.op_val]
      have hrec := ih p.2 (Function.update ch p.1 (ch p.1 + 1))
      omega

/-! ### Stage 4: Table-backed boundary weights and partner routing -/

/-- Symmetrized pairwise distance read from the precomputed Bellman–Ford tables. -/
def tablePairDist {σ : V → F2} (bfD : Defect σ → BFState V E) (penalty : ℕ)
    (a b : Defect σ) : ℕ :=
  min (((bfD a).dist b.val).getD penalty) (((bfD b).dist a.val).getD penalty)

/-- Unordered pairwise distance on defects read from the Bellman–Ford tables. -/
def tableDefectDist {σ : V → F2} (bfD : Defect σ → BFState V E) (penalty : ℕ) :
    Sym2 (Defect σ) → ℚ :=
  Sym2.lift ⟨fun a b => (tablePairDist bfD penalty a b : ℚ), fun a b => by
    dsimp only; rw [tablePairDist, tablePairDist, min_comm]⟩

/-- Boundary distance of a defect read from the open-vertex Bellman–Ford table. -/
def tableDefectBdist {σ : V → F2} (bfO : BFState V E) (penalty : ℕ) (a : Defect σ) : ℚ :=
  ((bfO.dist a.val).getD penalty : ℚ)

/-- Computable weight function of `Edmonds.boundaryGraph` backed by the precomputed Bellman–Ford
tables, with offset `C = m * penalty + 1`. -/
def tableBoundaryWeight {σ : V → F2} (bfD : Defect σ → BFState V E) (bfO : BFState V E)
    (m penalty : ℕ) : Sym2 (Defect σ ⊕ Defect σ) → ℚ :=
  let C : ℚ := (m : ℚ) * (penalty : ℚ) + 1
  fun e => C - boundaryCost (tableDefectDist bfD penalty) (tableDefectBdist bfO penalty) e

/-- Build the `2m`-element vertex list of `Edmonds.boundaryGraph` from `dList`. -/
def bvsOfDefectsC {α : Type} (l : List α) : Costed (List (α ⊕ α)) :=
  ⟨l.map Sum.inl ++ l.map Sum.inr, 2 * l.length⟩

/-- Process one defect `u` during partner extraction and shortest-path routing. -/
def routeStepC [DecidableEq V] [DecidableEq E] {σ : V → F2} (bfD : Defect σ → BFState V E)
    (bfO : BFState V E) (maxFuel : ℕ)
    (mate : Defect σ ⊕ Defect σ → Option (Defect σ ⊕ Defect σ))
    (st : List (Defect σ) × (E → F2)) (u : Defect σ) :
    Costed (List (Defect σ) × (E → F2)) := do
  let already ← Costed.memL u st.1
  if already then
    pure st
  else do
    let mo ← Costed.op (mate (Sum.inl u))
    match mo with
    | none => pure st
    | some (Sum.inl v) => do
      let seen' ← Costed.op (u :: v :: st.1)
      let duv ← Costed.op ((bfD u).dist v.val)
      let fuel ← Costed.op (min (duv.getD 0) maxFuel)
      let ch' ← traceChainC (bfD u).par fuel v.val st.2
      pure (seen', ch')
    | some (Sum.inr _) => do
      let seen' ← Costed.op (u :: st.1)
      let duO ← Costed.op (bfO.dist u.val)
      let fuel ← Costed.op (min (duO.getD 0) maxFuel)
      let ch' ← traceChainC bfO.par fuel u.val st.2
      pure (seen', ch')

/-- Extract matched pairs and boundary-matched defects from `mate` and route all paths. -/
def routeMatchedC [DecidableEq V] [DecidableEq E] {σ : V → F2} (bfD : Defect σ → BFState V E)
    (bfO : BFState V E) (maxFuel : ℕ)
    (mate : Defect σ ⊕ Defect σ → Option (Defect σ ⊕ Defect σ)) (dList : List (Defect σ)) :
    Costed (List (Defect σ) × (E → F2)) :=
  Costed.foldlC (routeStepC bfD bfO maxFuel mate) dList ([], 0)

theorem routeMatchedC_cost_le [DecidableEq V] [DecidableEq E] {σ : V → F2}
    (bfD : Defect σ → BFState V E) (bfO : BFState V E) (maxFuel : ℕ)
    (mate : Defect σ ⊕ Defect σ → Option (Defect σ ⊕ Defect σ)) (dList : List (Defect σ)) :
    (routeMatchedC bfD bfO maxFuel mate dList).cost ≤
      dList.length * (2 * dList.length + 3 * maxFuel + 6) := by
  have haux : ∀ (l : List (Defect σ)) (st : List (Defect σ) × (E → F2)),
      (Costed.foldlC (routeStepC bfD bfO maxFuel mate) l st).cost ≤
        l.length * (st.1.length + 2 * l.length + 3 * maxFuel + 6) := by
    intro l
    induction l with
    | nil => intro st; simp [Costed.foldlC]
    | cons u l ih =>
      intro st
      have hlen : (routeStepC bfD bfO maxFuel mate st u).val.1.length ≤ st.1.length + 2 := by
        unfold routeStepC
        by_cases hu : u ∈ st.1
        · simp [hu]
        · cases mate (Sum.inl u) with
          | none => simp [hu]
          | some y => cases y <;> simp [hu]
      have hstep : (routeStepC bfD bfO maxFuel mate st u).cost ≤
          st.1.length + 3 * maxFuel + 5 := by
        unfold routeStepC
        simp only [Costed.bind_cost, Costed.memL_val, Costed.memL_cost]
        by_cases hu : u ∈ st.1
        · simp only [hu, decide_true, ↓reduceIte, Costed.pure_cost]; omega
        · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte, Costed.bind_cost,
            Costed.op_cost, Costed.op_val]
          cases mate (Sum.inl u) with
          | none => simp only [Costed.pure_cost]; omega
          | some y =>
            cases y with
            | inl v =>
              simp only [Costed.bind_cost, Costed.op_cost, Costed.op_val, Costed.pure_cost,
                add_zero]
              have ht := traceChainC_cost_le (bfD u).par
                (min (((bfD u).dist v.val).getD 0) maxFuel) v.val st.2
              have hmin : min (((bfD u).dist v.val).getD 0) maxFuel ≤ maxFuel := min_le_right _ _
              omega
            | inr _ =>
              simp only [Costed.bind_cost, Costed.op_cost, Costed.op_val, Costed.pure_cost,
                add_zero]
              have ht := traceChainC_cost_le bfO.par
                (min ((bfO.dist u.val).getD 0) maxFuel) u.val st.2
              have hmin : min ((bfO.dist u.val).getD 0) maxFuel ≤ maxFuel := min_le_right _ _
              omega
      have hrec := ih (routeStepC bfD bfO maxFuel mate st u).val
      have hrec' :
          (Costed.foldlC (routeStepC bfD bfO maxFuel mate) l
            (routeStepC bfD bfO maxFuel mate st u).val).cost ≤
          l.length * (st.1.length + 2 + 2 * l.length + 3 * maxFuel + 6) :=
        hrec.trans (Nat.mul_le_mul_left _ (by omega))
      simp only [Costed.foldlC, List.length_cons]
      have hcalc : (l.length + 1) * (st.1.length + 2 * (l.length + 1) + 3 * maxFuel + 6) =
          (st.1.length + 3 * maxFuel + 6) +
            l.length * (st.1.length + 2 + 2 * l.length + 3 * maxFuel + 6) +
            (2 * l.length + 2) := by ring
      omega
  simpa [routeMatchedC] using haux dList ([], 0)

/-! ### Stage 5: Full end-to-end computable decoder -/

/-- **End-to-end computable boundary-graph matching decoder in the `Costed` RAM model**:
given a finite graph `(V, E, ends)` with open vertices `O`, exhaustive nodup lists `vList`,
`eList`, and a raw syndrome `σ : V → F2`:
1. extracts the defects of `σ`,
2. runs unweighted Bellman–Ford from `O` and from each defect,
3. runs Edmonds' `O(n³)` primal-dual blossom algorithm (`Edmonds.Blossom.Impl.run`) on
   `Edmonds.boundaryGraph` with table-backed weights, and
4. extracts matched pairs / boundary defects and routes every path along the Bellman–Ford
   parent pointers. -/
def decodeFullC [Fintype V] [DecidableEq V] [DecidableEq E] (ends : E → V × V) (O : V → Prop)
    [DecidablePred O] (vList : List V) (eList : List E) (σ : V → F2) : Costed (E → F2) := do
  let lenV ← Costed.lengthC vList
  let lenE ← Costed.lengthC eList
  let dList ← defectsOfVertsC σ vList
  match dList with
  | [] => pure 0
  | r :: rest =>
    let all := r :: rest
    let mLen ← Costed.lengthC all
    let penalty ← Costed.op (lenE + 1)
    let bfO ← bfRunC ends vList eList lenV (fun v => decide (O v))
    let bfD ← Costed.tab all fun u =>
      bfRunC ends vList eList lenV (fun v => decide (v = u.val))
    let bvs ← bvsOfDefectsC all
    let w := tableBoundaryWeight bfD bfO mLen penalty
    let c ← Blossom.Impl.run boundaryGraph w bvs (Sum.inl r)
    let res ← routeMatchedC bfD bfO lenV c.mate all
    pure res.2

end Computable

/-! ### Correctness of Bellman–Ford and parent-pointer routing -/

section BellmanFordProofs

variable {V E : Type} (ends : E → V × V)

/-- Invariant of an in-place unweighted Bellman–Ford state from source predicate `S`. -/
structure BFInv (S : V → Prop) (st : BFState V E) : Prop where
  source_zero : ∀ v, S v → st.dist v = some 0
  zero_source : ∀ v, st.dist v = some 0 → S v ∧ st.par v = none
  pos_parent : ∀ v d, st.dist v = some d → 0 < d →
    ∃ e u d', st.par v = some (e, u) ∧ st.dist u = some d' ∧ d' < d ∧
      (ends e = (u, v) ∨ ends e = (v, u))

theorem bfInv_init (vList : List V) (isSource : V → Bool) :
    BFInv ends (fun v => isSource v = true) (bfInitC (E := E) vList isSource).val := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv; simp [bfInitC, hv]
  · intro v hv
    simp only [bfInitC, Costed.bind_val, Costed.tab_val, Costed.op_val, Costed.pure_val] at hv ⊢
    by_cases h : isSource v = true
    · exact ⟨h, trivial⟩
    · simp [h] at hv
  · intro v d hd hpos
    simp only [bfInitC, Costed.bind_val, Costed.tab_val, Costed.op_val, Costed.pure_val] at hd
    by_cases h : isSource v = true
    · simp only [h, ↓reduceIte, Option.some.injEq] at hd; omega
    · simp [h] at hd

theorem bfInv_relaxDir [DecidableEq V] {S : V → Prop} {st : BFState V E} (hI : BFInv ends S st)
    {u v : V} {e : E} (he : ends e = (u, v) ∨ ends e = (v, u)) :
    BFInv ends S (relaxDirC u v e st).val := by
  unfold relaxDirC
  simp only [Costed.bind_val, Costed.op_val]
  cases hdu : st.dist u with
  | none => simpa using hI
  | some d =>
    simp only [Costed.bind_val, Costed.op_val]
    set better : Bool := match st.dist v with | none => true | some d' => decide (d + 1 < d')
    by_cases hb : better = true
    · have hne_uv : u ≠ v := by
        intro huv; subst huv
        simp only [better, hdu, decide_eq_true_eq] at hb
        omega
      have hlt_old : ∀ d_old, st.dist v = some d_old → d + 1 < d_old := by
        intro d_old hdv
        simpa [better, hdv] using hb
      have hnotS : ¬ S v := fun hSv => by
        have := hlt_old 0 (hI.source_zero v hSv); omega
      simp only [hb, ↓reduceIte, Costed.bind_val, Costed.op_val, Costed.pure_val]
      refine ⟨?_, ?_, ?_⟩
      · intro w hSw
        dsimp only
        have hwv : w ≠ v := fun h => hnotS (h ▸ hSw)
        rw [Function.update_of_ne hwv]
        exact hI.source_zero w hSw
      · intro w hw0
        dsimp only at hw0 ⊢
        by_cases hwv : w = v
        · subst hwv; simp at hw0
        · rw [Function.update_of_ne hwv] at hw0 ⊢
          exact hI.zero_source w hw0
      · intro w dw hdw hpos
        dsimp only at hdw ⊢
        by_cases hwv : w = v
        · subst hwv
          simp only [Function.update_self, Option.some.injEq] at hdw
          subst hdw
          refine ⟨e, u, d, by simp, ?_, by omega, he⟩
          rw [Function.update_of_ne hne_uv]
          exact hdu
        · rw [Function.update_of_ne hwv] at hdw
          obtain ⟨e', u', d', hpar, hdu', hlt', he'⟩ := hI.pos_parent w dw hdw hpos
          by_cases hu'v : u' = v
          · subst hu'v
            have hlt_v := hlt_old d' hdu'
            refine ⟨e', u', d + 1, ?_, ?_, by omega, he'⟩
            · rw [Function.update_of_ne hwv]; exact hpar
            · simp
          · refine ⟨e', u', d', ?_, ?_, hlt', he'⟩
            · rw [Function.update_of_ne hwv]; exact hpar
            · rw [Function.update_of_ne hu'v]; exact hdu'
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Costed.pure_val]; exact hI

theorem bfInv_relaxEdge [DecidableEq V] {S : V → Prop} {st : BFState V E} (hI : BFInv ends S st)
    (e : E) : BFInv ends S (relaxEdgeC ends st e).val := by
  unfold relaxEdgeC
  simp only [Costed.bind_val, Costed.op_val]
  have h1 : BFInv ends S (relaxDirC (ends e).1 (ends e).2 e st).val :=
    bfInv_relaxDir ends hI (Or.inl rfl)
  exact bfInv_relaxDir ends h1 (Or.inr rfl)

theorem bfInv_bfPass [DecidableEq V] {S : V → Prop} {st : BFState V E} (hI : BFInv ends S st)
    (eList : List E) : BFInv ends S (bfPassC ends eList st).val := by
  unfold bfPassC
  induction eList generalizing st with
  | nil => simpa [Costed.foldlC] using hI
  | cons e l ih =>
    simp only [Costed.foldlC_val, List.foldl_cons] at ih ⊢
    exact ih (bfInv_relaxEdge ends hI e)

theorem bfInv_bfIter [DecidableEq V] {S : V → Prop} {st : BFState V E} (hI : BFInv ends S st)
    (eList : List E) (k : ℕ) : BFInv ends S (bfIterC ends eList k st).val := by
  induction k generalizing st with
  | zero => simpa [bfIterC] using hI
  | succ k ih =>
    simp only [bfIterC, Costed.bind_val]
    exact ih (bfInv_bfPass ends hI eList)

theorem bfInv_bfRun [DecidableEq V] (vList : List V) (eList : List E) (rounds : ℕ)
    (isSource : V → Bool) :
    BFInv ends (fun v => isSource v = true)
      (bfRunC ends vList eList rounds isSource).val :=
  bfInv_bfIter ends (bfInv_init ends vList isSource) eList rounds

/-- Soundness of `BFInv`: every finite distance `d` witnesses a path from some source `s` of
length at most `d` in `LabelledCycles.graph ends univ`. -/
theorem bfInv_reachable [Fintype E] {S : V → Prop} {st : BFState V E} (hI : BFInv ends S st) :
    ∀ d v, st.dist v = some d →
      ∃ s, S s ∧ (LabelledCycles.graph ends univ).Reachable s v ∧
        (LabelledCycles.graph ends univ).dist s v ≤ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro v hdv
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · exact ⟨v, (hI.zero_source v hdv).1, SimpleGraph.Reachable.refl v, by simp⟩
  · obtain ⟨e, u, d', _, hdu, hlt, he⟩ := hI.pos_parent v d hdv hpos
    obtain ⟨s, hSs, hreach, hdist⟩ := ih d' hlt u hdu
    have hne : u ≠ v := fun huv => by rw [huv, hdv] at hdu; cases hdu; omega
    have hadj : (LabelledCycles.graph ends univ).Adj u v := by
      refine ⟨hne, e, mem_univ e, ?_⟩
      unfold LabelledCycles.footprint
      rcases he with he | he
      · rw [he]
      · rw [he, Sym2.eq_swap]
    have hreach' : (LabelledCycles.graph ends univ).Reachable s v := hreach.trans hadj.reachable
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hdist' : (LabelledCycles.graph ends univ).dist s v ≤ p.length + 1 := by
      have := SimpleGraph.dist_le (p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil))
      simpa [SimpleGraph.Walk.length_append] using this
    exact ⟨s, hSs, hreach', by omega⟩

/-- Soundness of computable parent-pointer routing `traceChainC`: starting from `v` with
`st.dist v = some d` and `d ≤ fuel`, `traceChainC st.par fuel v ch` adds a chain `p` of weight
`≤ d` whose unmasked boundary is `{s, v}` for some source `s` with `S s`. -/
theorem traceChainC_spec [DecidableEq V] [Fintype E] [DecidableEq E] {S : V → Prop}
    {st : BFState V E} (hI : BFInv ends S st) :
    ∀ d fuel v ch, st.dist v = some d → d ≤ fuel →
      ∃ (s : V) (p : E → F2), S s ∧
        (traceChainC st.par fuel v ch).val = ch + p ∧
        bd ends p = EndpointPairing.mark s v ∧
        hammingNorm p ≤ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro fuel v ch hdv hle
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · obtain ⟨hSv, hpar⟩ := hI.zero_source v hdv
    refine ⟨v, 0, hSv, ?_, by rw [map_zero, mark_self], by simp⟩
    cases fuel with
    | zero => simp [traceChainC]
    | succ fuel => simp [traceChainC, hpar]
  · obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    obtain ⟨e, u, d', hpar, hdu, hlt, he⟩ := hI.pos_parent v d hdv hpos
    have hch' : Function.update ch e (ch e + 1) = ch + Pi.single e 1 := by
      funext e'
      by_cases h : e' = e
      · subst h; simp [Function.update_self, Pi.single_eq_same]
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    obtain ⟨s, p, hSs, hval, hbd, hwt⟩ :=
      ih d' hlt fuel' u (ch + Pi.single e 1) hdu (by omega)
    refine ⟨s, Pi.single e 1 + p, hSs, ?_, ?_, ?_⟩
    · simp only [traceChainC, Costed.bind_val, Costed.op_val, hpar, hch', hval, add_assoc]
    · rw [map_add, bd_single, hbd]
      have hmark : EndpointPairing.mark (ends e).1 (ends e).2 = EndpointPairing.mark u v := by
        rcases he with he | he
        · rw [he]
        · rw [he, EndpointPairing.mark_comm]
      rw [hmark, add_comm, mark_add_mark]
    · refine (hammingNorm_add_le _ _).trans ?_
      rw [hammingNorm_single e one_ne_zero]
      omega

/-- Helper predicate: an `Option ℕ` distance is at most `n`. -/
def optLe : Option ℕ → ℕ → Prop
  | none, _ => False
  | some d, n => d ≤ n

theorem optLe_relaxDir_mono [DecidableEq V] (u v : V) (e : E) (st : BFState V E) (w : V) (n : ℕ)
    (h : optLe (st.dist w) n) : optLe ((relaxDirC u v e st).val.dist w) n := by
  unfold relaxDirC
  simp only [Costed.bind_val, Costed.op_val]
  cases hdu : st.dist u with
  | none => simpa using h
  | some d =>
    simp only [Costed.bind_val, Costed.op_val]
    set better : Bool := match st.dist v with | none => true | some d' => decide (d + 1 < d')
    by_cases hb : better = true
    · simp only [hb, ↓reduceIte, Costed.bind_val, Costed.op_val, Costed.pure_val]
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self, optLe]
        cases hdv : st.dist w with
        | none => simp [hdv, optLe] at h
        | some d' =>
          simp only [hdv, optLe] at h
          have : d + 1 < d' := by simpa [better, hdv] using hb
          omega
      · rw [Function.update_of_ne hwv]; exact h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Costed.pure_val]; exact h

theorem optLe_relaxDir_step [DecidableEq V] (u v : V) (e : E) (st : BFState V E) (k : ℕ)
    (hu : optLe (st.dist u) k) : optLe ((relaxDirC u v e st).val.dist v) (k + 1) := by
  cases hdu : st.dist u with
  | none => simp [hdu, optLe] at hu
  | some d =>
    simp only [hdu, optLe] at hu
    unfold relaxDirC
    simp only [Costed.bind_val, Costed.op_val, hdu]
    set better : Bool := match st.dist v with | none => true | some d' => decide (d + 1 < d')
    by_cases hb : better = true
    · simp only [hb, ↓reduceIte, Costed.bind_val, Costed.op_val, Costed.pure_val,
        Function.update_self, optLe]
      omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Costed.pure_val]
      cases hdv : st.dist v with
      | none => simp [better, hdv] at hb
      | some d' =>
        simp only [better, hdv, decide_eq_true_eq, not_lt] at hb
        simp only [optLe]; omega

theorem optLe_relaxEdge_mono [DecidableEq V] (st : BFState V E) (e : E) (w : V) (n : ℕ)
    (h : optLe (st.dist w) n) : optLe ((relaxEdgeC ends st e).val.dist w) n := by
  unfold relaxEdgeC
  simp only [Costed.bind_val, Costed.op_val]
  exact optLe_relaxDir_mono _ _ _ _ _ _ (optLe_relaxDir_mono _ _ _ _ _ _ h)

theorem optLe_foldl_relaxEdge_mono [DecidableEq V] (l : List E) (st : BFState V E) (w : V)
    (n : ℕ) (h : optLe (st.dist w) n) :
    optLe ((Costed.foldlC (relaxEdgeC ends) l st).val.dist w) n := by
  induction l generalizing st with
  | nil => simpa [Costed.foldlC] using h
  | cons e l ih =>
    simp only [Costed.foldlC_val, List.foldl_cons] at ih ⊢
    exact ih _ (optLe_relaxEdge_mono ends st e w n h)

theorem optLe_relaxEdge_adj [DecidableEq V] (st : BFState V E) {e : E} {u v : V}
    (he : ends e = (u, v) ∨ ends e = (v, u)) {k : ℕ} (hu : optLe (st.dist u) k) :
    optLe ((relaxEdgeC ends st e).val.dist v) (k + 1) := by
  unfold relaxEdgeC
  simp only [Costed.bind_val, Costed.op_val]
  rcases he with he | he
  · rw [he]
    exact optLe_relaxDir_mono _ _ _ _ _ _ (optLe_relaxDir_step u v e st k hu)
  · rw [he]
    exact optLe_relaxDir_step u v e _ k (optLe_relaxDir_mono _ _ _ _ _ _ hu)

theorem optLe_foldl_relaxEdge_mem [DecidableEq V] {l : List E} {e : E} (hmem : e ∈ l)
    {u v : V} (he : ends e = (u, v) ∨ ends e = (v, u)) (st : BFState V E) {k : ℕ}
    (hu : optLe (st.dist u) k) :
    optLe ((Costed.foldlC (relaxEdgeC ends) l st).val.dist v) (k + 1) := by
  induction l generalizing st with
  | nil => simp at hmem
  | cons e' l ih =>
    simp only [Costed.foldlC_val, List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hml
    · simpa [Costed.foldlC_val] using
        optLe_foldl_relaxEdge_mono ends l _ v (k + 1) (optLe_relaxEdge_adj ends st he hu)
    · simpa [Costed.foldlC_val] using ih hml _ (optLe_relaxEdge_mono ends st e' u k hu)

theorem optLe_bfPass_adj [DecidableEq V] [Fintype E] {eList : List E} (he_all : ∀ e, e ∈ eList)
    (st : BFState V E) {u v : V} (hadj : (LabelledCycles.graph ends univ).Adj u v) {k : ℕ}
    (hu : optLe (st.dist u) k) :
    optLe ((bfPassC ends eList st).val.dist v) (k + 1) := by
  obtain ⟨-, e, -, hfp⟩ := hadj
  have he : ends e = (u, v) ∨ ends e = (v, u) := by
    unfold LabelledCycles.footprint at hfp
    rcases Sym2.eq_iff.mp hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  exact optLe_foldl_relaxEdge_mem ends (he_all e) he st hu

theorem optLe_bfPass_mono [DecidableEq V] (eList : List E) (st : BFState V E) (w : V) (n : ℕ)
    (h : optLe (st.dist w) n) : optLe ((bfPassC ends eList st).val.dist w) n :=
  optLe_foldl_relaxEdge_mono ends eList st w n h

theorem optLe_bfIter_mono [DecidableEq V] (eList : List E) (k : ℕ) (st : BFState V E) (w : V)
    (n : ℕ) (h : optLe (st.dist w) n) : optLe ((bfIterC ends eList k st).val.dist w) n := by
  induction k generalizing st with
  | zero => simpa [bfIterC] using h
  | succ k ih =>
    simp only [bfIterC, Costed.bind_val]
    exact ih _ (optLe_bfPass_mono ends eList st w n h)

/-- Completeness of `k` passes of Bellman–Ford: every walk of length `≤ k` starting from a vertex
with distance `≤ d₀` upper-bounds the computed distance at its endpoint by `d₀ + p.length`. -/
theorem optLe_bfIter_walk [DecidableEq V] [Fintype E] {eList : List E} (he_all : ∀ e, e ∈ eList) :
    ∀ {a b : V} (p : (LabelledCycles.graph ends univ).Walk a b) (k d₀ : ℕ) (st : BFState V E),
      optLe (st.dist a) d₀ → p.length ≤ k →
      optLe ((bfIterC ends eList k st).val.dist b) (d₀ + p.length) := by
  intro a b p
  induction p with
  | nil =>
    intro k d₀ st ha _
    simpa using optLe_bfIter_mono ends eList k st _ d₀ ha
  | @cons a b c hadj q ih =>
    intro k d₀ st ha hk
    rw [SimpleGraph.Walk.length_cons] at hk ⊢
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp only [bfIterC, Costed.bind_val]
    have hb : optLe ((bfPassC ends eList st).val.dist b) (d₀ + 1) :=
      optLe_bfPass_adj ends he_all st hadj ha
    have hrec := ih k' (d₀ + 1) (bfPassC ends eList st).val hb (by omega)
    have heq : d₀ + 1 + q.length = d₀ + (q.length + 1) := by ring
    exact heq ▸ hrec

/-- Every shortest path between reachable vertices has length strictly less than `|V|`. -/
theorem dist_lt_card_vert [Fintype V] [Fintype E] {s v : V}
    (h : (LabelledCycles.graph ends univ).Reachable s v) :
    (LabelledCycles.graph ends univ).dist s v < Fintype.card V := by
  classical
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist
  have hle1 : (LabelledCycles.graph ends univ).dist s v ≤ q.bypass.length :=
    SimpleGraph.dist_le q.bypass
  have hle2 : q.bypass.length ≤ q.length := q.length_bypass_le_length
  have hnd : q.bypass.support.Nodup := q.bypass_isPath.support_nodup
  have hsup : q.bypass.support.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact card_le_univ _
  have hlen : q.bypass.support.length = q.bypass.length + 1 := q.bypass.length_support
  omega

/-- Exactness of single-source `bfRunC`: after `|V|` passes from `{u}`, `dist v` equals
`some (pairDist ends u v)` if `v` is reachable from `u`, and `none` otherwise. -/
theorem bfRunC_dist_single [Finite V] [DecidableEq V] [Fintype E] {vList : List V}
    (hv_all : ∀ v, v ∈ vList) (hv_nd : vList.Nodup) {eList : List E} (he_all : ∀ e, e ∈ eList)
    (u v : V) :
    let st := (bfRunC ends vList eList vList.length (fun x => decide (x = u))).val
    (st.dist v).getD (Fintype.card E + 1) = pairDist ends u v ∧
      ((LabelledCycles.graph ends univ).Reachable u v → st.dist v = some (pairDist ends u v)) := by
  classical
  have := Fintype.ofFinite V
  dsimp only
  set st := (bfRunC ends vList eList vList.length (fun x => decide (x = u))).val
  have hI : BFInv ends (fun x => decide (x = u) = true) st :=
    bfInv_bfRun ends vList eList vList.length (fun x => decide (x = u))
  have hlenV : vList.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hv_nd, ← card_univ]
    congr 1; exact eq_univ_of_forall fun x => List.mem_toFinset.mpr (hv_all x)
  by_cases hr : (LabelledCycles.graph ends univ).Reachable u v
  · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    have hq_le : q.length ≤ vList.length := by
      rw [hq, hlenV]; exact (dist_lt_card_vert ends hr).le
    have hst0 : optLe ((bfInitC (E := E) vList (fun x => decide (x = u))).val.dist u) 0 := by
      simp [bfInitC, optLe]
    have hopt : optLe (st.dist v) (0 + q.length) :=
      optLe_bfIter_walk ends he_all q vList.length 0 _ hst0 hq_le
    cases hdv : st.dist v with
    | none => simp [hdv, optLe] at hopt
    | some d =>
      simp only [hdv, optLe, zero_add] at hopt
      obtain ⟨s, hsu, _, hdist⟩ := bfInv_reachable ends hI d v hdv
      simp only [decide_eq_true_eq] at hsu
      subst hsu
      have hdeq : d = (LabelledCycles.graph ends univ).dist s v := by omega
      have hpd : pairDist ends s v = (LabelledCycles.graph ends univ).dist s v := by
        unfold pairDist; rw [ite_eq_left hr]
      rw [hpd, ← hdeq]
      exact ⟨rfl, fun _ => rfl⟩
  · have hnone : st.dist v = none := by
      cases hdv : st.dist v with
      | none => rfl
      | some d =>
        obtain ⟨s, hsu, hreach, _⟩ := bfInv_reachable ends hI d v hdv
        simp only [decide_eq_true_eq] at hsu
        subst hsu
        exact absurd hreach hr
    have hpd : pairDist ends u v = Fintype.card E + 1 := by
      unfold pairDist; rw [ite_eq_right hr]
    rw [hnone, hpd]
    exact ⟨rfl, fun h => absurd h hr⟩

/-- Exactness of multi-source `bfRunC` from open vertices `O`: after `|V|` passes, `dist v`
equals `some (openDist ends O v)` whenever an open vertex is reachable from `v`, and `none`
otherwise. -/
theorem bfRunC_dist_open [Fintype V] [DecidableEq V] [Fintype E] (O : V → Prop) [DecidablePred O]
    {vList : List V} (hv_all : ∀ v, v ∈ vList) (hv_nd : vList.Nodup) {eList : List E}
    (he_all : ∀ e, e ∈ eList) (v : V) :
    let st := (bfRunC ends vList eList vList.length (fun x => decide (O x))).val
    (st.dist v).getD (Fintype.card E + 1) = openDist ends O v ∧
      (openDist ends O v < Fintype.card E + 1 → st.dist v = some (openDist ends O v)) := by
  classical
  dsimp only
  set st := (bfRunC ends vList eList vList.length (fun x => decide (O x))).val
  have hI : BFInv ends (fun x => decide (O x) = true) st :=
    bfInv_bfRun ends vList eList vList.length (fun x => decide (O x))
  have hlenV : vList.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hv_nd, ← card_univ]
    congr 1; exact eq_univ_of_forall fun x => List.mem_toFinset.mpr (hv_all x)
  by_cases hlt : openDist ends O v < Fintype.card E + 1
  · obtain ⟨o, hOo, hpo⟩ := exists_open_of_openDist_lt hlt
    have hpo_lt : pairDist ends v o < Fintype.card E + 1 := hpo.trans_lt hlt
    have hreach : (LabelledCycles.graph ends univ).Reachable o v :=
      (reachable_of_pairDist_lt hpo_lt).symm
    obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
    have hq_le : q.length ≤ vList.length := by
      rw [hq, hlenV]; exact (dist_lt_card_vert ends hreach).le
    have hst0 : optLe ((bfInitC (E := E) vList (fun x => decide (O x))).val.dist o) 0 := by
      simp [bfInitC, hOo, optLe]
    have hopt : optLe (st.dist v) (0 + q.length) :=
      optLe_bfIter_walk ends he_all q vList.length 0 _ hst0 hq_le
    cases hdv : st.dist v with
    | none => simp [hdv, optLe] at hopt
    | some d =>
      simp only [hdv, optLe, zero_add] at hopt
      obtain ⟨s, hOs, hrs, hds⟩ := bfInv_reachable ends hI d v hdv
      simp only [decide_eq_true_eq] at hOs
      have hge : openDist ends O v ≤ d := by
        have h1 : openDist ends O v ≤ pairDist ends v s := openDist_le hOs
        have h2 : pairDist ends v s = (LabelledCycles.graph ends univ).dist s v := by
          rw [pairDist_comm]; unfold pairDist; rw [ite_eq_left hrs]
        omega
      have hle' : d ≤ openDist ends O v := by
        have h2 : pairDist ends v o = (LabelledCycles.graph ends univ).dist o v := by
          rw [pairDist_comm]; unfold pairDist; rw [ite_eq_left hreach]
        omega
      have hdeq : d = openDist ends O v := le_antisymm hle' hge
      rw [hdeq]
      exact ⟨rfl, fun _ => rfl⟩
  · have hge : Fintype.card E + 1 ≤ openDist ends O v := not_lt.mp hlt
    have heq : openDist ends O v = Fintype.card E + 1 :=
      le_antisymm (openDist_le_card v) hge
    have hnone : st.dist v = none := by
      cases hdv : st.dist v with
      | none => rfl
      | some d =>
        obtain ⟨s, hOs, hrs, _⟩ := bfInv_reachable ends hI d v hdv
        simp only [decide_eq_true_eq] at hOs
        have h1 : openDist ends O v ≤ pairDist ends v s := openDist_le hOs
        have h2 : pairDist ends v s ≤ Fintype.card E := by
          have := pairDist_le_card (ends := ends) (X := univ) hrs.symm
          simpa using this
        omega
    rw [hnone, heq]
    exact ⟨rfl, fun h => absurd h (Nat.lt_irrefl _)⟩

end BellmanFordProofs

/-! ### Correctness and polynomial cost of `decodeFullC` -/

section MainProofs

variable {V E : Type}

private theorem list_length_eq_card {α : Type*} [Fintype α] {l : List α}
    (hall : ∀ x, x ∈ l) (hnd : l.Nodup) : l.length = Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup hnd, ← card_univ]
  congr 1
  exact eq_univ_of_forall fun x => List.mem_toFinset.mpr (hall x)

private theorem relBd_of_bd_pair [DecidableEq V] [Fintype E] {ends : E → V × V} {O : V → Prop}
    [DecidablePred O] {p : E → F2} {a b : V} (ha : ¬ O a) (hb : ¬ O b)
    (hbd : bd ends p = EndpointPairing.mark a b) :
    relBd ends O p = Pi.single a 1 + Pi.single b 1 := by
  funext v
  rw [relBd_eq_ite, hbd]
  by_cases hv : O v
  · have hva : v ≠ a := fun h => ha (h ▸ hv)
    have hvb : v ≠ b := fun h => hb (h ▸ hv)
    simp [hv, hva, hvb]
  · simp [hv, EndpointPairing.mark]

private theorem relBd_of_bd_open [DecidableEq V] [Fintype E] {ends : E → V × V} {O : V → Prop}
    [DecidablePred O] {p : E → F2} {o u : V} (ho : O o) (hu : ¬ O u)
    (hbd : bd ends p = EndpointPairing.mark o u) :
    relBd ends O p = Pi.single u 1 := by
  funext v
  rw [relBd_eq_ite, hbd]
  by_cases hv : O v
  · have hvu : v ≠ u := fun h => hu (h ▸ hv)
    simp [hv, hvu]
  · have hvo : v ≠ o := fun h => hv (h ▸ ho)
    simp [hv, EndpointPairing.mark, hvo]

/-- Routing invariant maintained across `routeMatchedC`. -/
private def RouteInv [Fintype V] [DecidableEq V] [Fintype E] (ends : E → V × V)
    (O : V → Prop) [DecidablePred O] {σ : V → F2} (P : Finset (Sym2 (Defect σ)))
    (seen : List (Defect σ)) (ch : E → F2) : Prop :=
  ∃ (P_done : Finset (Sym2 (Defect σ))) (U_done : Finset (Defect σ)),
    P_done ⊆ P ∧
    U_done ⊆ univ \ cover P ∧
    seen.toFinset = cover P_done ∪ U_done ∧
    relBd ends O ch = ∑ d ∈ seen.toFinset, Pi.single d.val 1 ∧
    (hammingNorm ch : ℚ) ≤
      weight (defectDist ends σ) P_done + ∑ u ∈ U_done, defectBdist ends O σ u

private theorem routeStepC_inv [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → V × V} {O : V → Prop} [DecidablePred O] {σ : V → F2} {vList : List V}
    (hv_all : ∀ v, v ∈ vList) (hv_nd : vList.Nodup) {eList : List E} (he_all : ∀ e, e ∈ eList)
    (hσ : ∀ v, O v → σ v = 0)
    {c : Blossom.Impl.Conc (Defect σ ⊕ Defect σ)}
    (hsymm : ∀ x y, c.mate x = some y → c.mate y = some x)
    (hperf : IsPerfect boundaryGraph c.abs.M)
    (hlt : pairingCost (defectDist ends σ) (defectBdist ends O σ) (pullPairing c.abs.M) <
      Fintype.card E + 1)
    (st : List (Defect σ) × (E → F2)) (u : Defect σ)
    (hI : RouteInv ends O (pullPairing c.abs.M) st.1 st.2) :
    let bfO := (bfRunC ends vList eList vList.length (fun x => decide (O x))).val
    let bfD : Defect σ → BFState V E := fun u =>
      (bfRunC ends vList eList vList.length (fun x => decide (x = u.val))).val
    let res := (routeStepC bfD bfO vList.length c.mate st u).val
    RouteInv ends O (pullPairing c.abs.M) res.1 res.2 ∧
      u ∈ res.1 ∧ ∀ x ∈ st.1, x ∈ res.1 := by
  classical
  dsimp only
  set bfO := (bfRunC ends vList eList vList.length (fun x => decide (O x))).val
  set bfD : Defect σ → BFState V E := fun u =>
    (bfRunC ends vList eList vList.length (fun x => decide (x = u.val))).val
  set P := pullPairing c.abs.M
  have hP : IsMatching completeEdges P := pullPairing_isMatching hperf.1
  have hlenV : vList.length = Fintype.card V := list_length_eq_card hv_all hv_nd
  have hIO : BFInv ends (fun x => decide (O x) = true) bfO :=
    bfInv_bfRun ends vList eList vList.length _
  have hID : ∀ d : Defect σ, BFInv ends (fun x => decide (x = d.val) = true) (bfD d) := fun d =>
    bfInv_bfRun ends vList eList vList.length _
  obtain ⟨hPd, hUd⟩ := lt_of_pairingCost_lt hlt
  unfold routeStepC
  simp only [Costed.bind_val, Costed.memL_val]
  by_cases hu : u ∈ st.1
  · simp only [hu, decide_true, ↓reduceIte, Costed.pure_val]
    exact ⟨hI, trivial, fun _ hx => hx⟩
  · rcases hI with ⟨P_done, U_done, hP_sub, hU_sub, hseen_eq, hsyn, hwt_le⟩
    simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte, Costed.bind_val, Costed.op_val]
    have hcov : Sum.inl u ∈ cover c.abs.M := hperf.2 ▸ mem_univ (Sum.inl u)
    obtain ⟨eM, heM, huM⟩ := mem_cover.mp hcov
    obtain ⟨x, y, hxy, rfl⟩ := Blossom.Impl.Conc.mem_Medges.mp heM
    have hmate : ∃ z, c.mate (Sum.inl u) = some z ∧ s(Sum.inl u, z) ∈ c.abs.M := by
      rcases Sym2.mem_iff.mp huM with h1 | h2
      · rw [h1]; exact ⟨y, hxy, (Blossom.Impl.Conc.mk_mem_Medges hsymm).mpr hxy⟩
      · rw [h2]; exact ⟨x, hsymm x y hxy,
          (Blossom.Impl.Conc.mk_mem_Medges hsymm).mpr (hsymm x y hxy)⟩
    obtain ⟨z, hzm, hez⟩ := hmate
    rw [hzm]
    have hnotOu : ¬ O u.val := fun hO => u.property (hσ u.val hO)
    have hezB := hperf.1.subset hez
    cases z with
    | inl v =>
      simp only [Costed.bind_val, Costed.op_val, Costed.pure_val]
      have huv : u ≠ v := fun h => by
        subst h
        exact boundaryGraph_loopless _ hezB (Sym2.mk_isDiag_iff.mpr rfl)
      have heP : s(u, v) ∈ P := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [Sym2.mk_isDiag_iff]; exact huv
        · exact hez
      have hdist_lt : pairDist ends u.val v.val < Fintype.card E + 1 := by
        have h := hPd s(u, v) heP
        have hEq : defectDist ends σ s(u, v) = pairDist ends (s(u, v)).out.1.val
            (s(u, v)).out.2.val := by
          conv_lhs => rw [← Sym2.mk_fst_out_snd_out s(u, v)]
          rfl
        rw [defectDist_mk] at hEq
        have hEq' : pairDist ends u.val v.val =
            pairDist ends (s(u, v)).out.1.val (s(u, v)).out.2.val := by
          exact_mod_cast hEq
        omega
      have hreach : (LabelledCycles.graph ends univ).Reachable u.val v.val :=
        reachable_of_pairDist_lt hdist_lt
      have hbf_uv : (bfD u).dist v.val = some (pairDist ends u.val v.val) :=
        (bfRunC_dist_single ends hv_all hv_nd he_all u.val v.val).2 hreach
      have hfuel_le : pairDist ends u.val v.val ≤ vList.length := by
        rw [hlenV]
        unfold pairDist; rw [ite_eq_left hreach]
        exact (dist_lt_card_vert ends hreach).le
      have hmin_eq : min (((bfD u).dist v.val).getD 0) vList.length =
          pairDist ends u.val v.val := by
        rw [hbf_uv]; exact min_eq_left hfuel_le
      rw [hmin_eq]
      obtain ⟨s, p, hsu, hval, hbd, hwt⟩ :=
        traceChainC_spec ends (hID u) (pairDist ends u.val v.val)
          (pairDist ends u.val v.val) v.val st.2 hbf_uv le_rfl
      simp only [decide_eq_true_eq] at hsu
      subst hsu
      have hnotOv : ¬ O v.val := fun hO => v.property (hσ v.val hO)
      have hrel_p : relBd ends O p = Pi.single u.val 1 + Pi.single v.val 1 :=
        relBd_of_bd_pair hnotOu hnotOv hbd
      have hu_ns : u ∉ st.1.toFinset := by simpa using hu
      have he_not_done : s(u, v) ∉ P_done := fun hmem =>
        hu_ns (hseen_eq ▸ mem_union_left _ (mem_cover.mpr ⟨s(u, v), hmem,
          Sym2.mem_mk_left _ _⟩))
      have hv_ns : v ∉ st.1.toFinset := by
        rw [hseen_eq, mem_union]
        rintro (hcov' | hU')
        · obtain ⟨e', he', hve'⟩ := mem_cover.mp hcov'
          have hEq := hP.disjoint e' (hP_sub he') s(u, v) heP v hve' (Sym2.mem_mk_right _ _)
          exact he_not_done (hEq ▸ he')
        · exact (mem_sdiff.mp (hU_sub hU')).2 (mem_cover.mpr ⟨s(u, v), heP,
            Sym2.mem_mk_right _ _⟩)
      refine ⟨⟨insert s(u, v) P_done, U_done, insert_subset heP hP_sub, hU_sub,
        ?_, ?_, ?_⟩, List.mem_cons_self,
        fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)⟩
      · rw [List.toFinset_cons, List.toFinset_cons, hseen_eq, cover_insert]
        ext w; simp
      · rw [hval, map_add, hsyn, hrel_p, List.toFinset_cons, List.toFinset_cons,
          sum_insert (by simp [huv, hu_ns]), sum_insert hv_ns]
        abel
      · have h1 : (hammingNorm (st.2 + p) : ℚ) ≤
            (hammingNorm st.2 : ℚ) + (hammingNorm p : ℚ) := by
          exact_mod_cast hammingNorm_add_le st.2 p
        have h2 : (hammingNorm p : ℚ) ≤ defectDist ends σ s(u, v) := by
          rw [defectDist_mk]; exact_mod_cast hwt
        rw [hval, weight, sum_insert he_not_done]
        rw [weight] at hwt_le
        linarith
    | inr w =>
      simp only [Costed.bind_val, Costed.op_val, Costed.pure_val]
      have hu_unm : u ∈ univ \ cover P := by
        refine mem_sdiff.mpr ⟨mem_univ u, fun hcovP => ?_⟩
        obtain ⟨e₀, he₀, hue₀⟩ := mem_cover.mp hcovP
        have hmemM : e₀.map Sum.inl ∈ c.abs.M := (mem_filter.mp he₀).2
        have hEq := hperf.1.disjoint _ hmemM _ hez (Sum.inl u) (mem_map_inl.mpr hue₀)
          (Sym2.mem_mk_left _ _)
        exact inr_notMem_map_inl (hEq ▸ Sym2.mem_mk_right _ _)
      have hopen_lt : openDist ends O u.val < Fintype.card E + 1 := hUd u hu_unm
      have hbf_uO : bfO.dist u.val = some (openDist ends O u.val) :=
        (bfRunC_dist_open ends O hv_all hv_nd he_all u.val).2 hopen_lt
      have hfuel_le : openDist ends O u.val ≤ vList.length := by
        obtain ⟨o, hOo, hpo⟩ := exists_open_of_openDist_lt hopen_lt
        have hle_op : openDist ends O u.val ≤ pairDist ends u.val o := openDist_le hOo
        have hreach := reachable_of_pairDist_lt (hpo.trans_lt hopen_lt)
        rw [hlenV]
        have hpd : pairDist ends u.val o = (LabelledCycles.graph ends univ).dist u.val o := by
          unfold pairDist; rw [ite_eq_left hreach]
        have hltV := dist_lt_card_vert ends hreach
        omega
      have hmin_eq : min ((bfO.dist u.val).getD 0) vList.length = openDist ends O u.val := by
        rw [hbf_uO]; exact min_eq_left hfuel_le
      rw [hmin_eq]
      obtain ⟨o, q, hOo, hval, hbd, hwt⟩ :=
        traceChainC_spec ends hIO (openDist ends O u.val) (openDist ends O u.val) u.val st.2
          hbf_uO le_rfl
      simp only [decide_eq_true_eq] at hOo
      have hrel_q : relBd ends O q = Pi.single u.val 1 := relBd_of_bd_open hOo hnotOu hbd
      have hu_ns : u ∉ st.1.toFinset := by simpa using hu
      have hu_not_U : u ∉ U_done := fun hmem =>
        hu_ns (hseen_eq ▸ mem_union_right _ hmem)
      refine ⟨⟨P_done, insert u U_done, hP_sub, insert_subset hu_unm hU_sub,
        ?_, ?_, ?_⟩, List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
      · rw [List.toFinset_cons, hseen_eq]
        ext x; simp
      · rw [hval, map_add, hsyn, hrel_q, List.toFinset_cons, sum_insert hu_ns, add_comm]
      · have h1 : (hammingNorm (st.2 + q) : ℚ) ≤
            (hammingNorm st.2 : ℚ) + (hammingNorm q : ℚ) := by
          exact_mod_cast hammingNorm_add_le st.2 q
        have h2 : (hammingNorm q : ℚ) ≤ defectBdist ends O σ u := by
          unfold defectBdist; exact_mod_cast hwt
        rw [hval, sum_insert hu_not_U]
        linarith

private theorem routeMatchedC_spec [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → V × V} {O : V → Prop} [DecidablePred O] {σ : V → F2} {vList : List V}
    (hv_all : ∀ v, v ∈ vList) (hv_nd : vList.Nodup) {eList : List E} (he_all : ∀ e, e ∈ eList)
    (hσ : ∀ v, O v → σ v = 0) {dList : List (Defect σ)} (hd_all : ∀ d : Defect σ, d ∈ dList)
    {c : Blossom.Impl.Conc (Defect σ ⊕ Defect σ)}
    (hsymm : ∀ x y, c.mate x = some y → c.mate y = some x)
    (hperf : IsPerfect boundaryGraph c.abs.M)
    (hlt : pairingCost (defectDist ends σ) (defectBdist ends O σ) (pullPairing c.abs.M) <
      Fintype.card E + 1) :
    let bfO := (bfRunC ends vList eList vList.length (fun x => decide (O x))).val
    let bfD : Defect σ → BFState V E := fun u =>
      (bfRunC ends vList eList vList.length (fun x => decide (x = u.val))).val
    let ch := (routeMatchedC bfD bfO vList.length c.mate dList).val.2
    relBd ends O ch = σ ∧
      (hammingNorm ch : ℚ) ≤
        pairingCost (defectDist ends σ) (defectBdist ends O σ) (pullPairing c.abs.M) := by
  classical
  set bfO := (bfRunC ends vList eList vList.length (fun x => decide (O x))).val
  set bfD : Defect σ → BFState V E := fun u =>
    (bfRunC ends vList eList vList.length (fun x => decide (x = u.val))).val
  set P := pullPairing c.abs.M
  have hfold : ∀ (l : List (Defect σ)) (st : List (Defect σ) × (E → F2)),
      RouteInv ends O P st.1 st.2 →
      let res := (Costed.foldlC (routeStepC bfD bfO vList.length c.mate) l st).val
      RouteInv ends O P res.1 res.2 ∧
        (∀ u ∈ l, u ∈ res.1) ∧ (∀ x ∈ st.1, x ∈ res.1) := by
    intro l
    induction l with
    | nil => intro st hI; exact ⟨hI, fun _ h => by simp at h, fun _ hx => hx⟩
    | cons u l ih =>
      intro st hI
      obtain ⟨hI1, hu1, hsub1⟩ :=
        routeStepC_inv hv_all hv_nd he_all hσ hsymm hperf hlt st u hI
      obtain ⟨hI2, hl2, hsub2⟩ := ih _ hI1
      refine ⟨hI2, fun x hx => ?_, fun x hx => hsub2 x (hsub1 x hx)⟩
      rcases List.mem_cons.mp hx with hxu | hx'
      · exact hxu ▸ hsub2 u hu1
      · exact hl2 x hx'
  have hI0 : RouteInv ends O P [] 0 :=
    ⟨∅, ∅, empty_subset _, empty_subset _, by simp [cover], by simp, by simp [weight]⟩
  obtain ⟨⟨P_done, U_done, hP_sub, hU_sub, _, hsyn, hwt_le⟩, hall, _⟩ := hfold dList ([], 0) hI0
  have hseen_univ : (routeMatchedC bfD bfO vList.length c.mate dList).val.1.toFinset = univ := by
    ext d; exact ⟨fun _ => mem_univ d, fun _ => List.mem_toFinset.mpr (hall d (hd_all d))⟩
  refine ⟨?_, ?_⟩
  · unfold routeMatchedC at hseen_univ ⊢
    rw [hsyn, hseen_univ]
    funext v
    rw [Finset.sum_apply]
    by_cases hσv : σ v = 0
    · rw [hσv]
      refine sum_eq_zero fun d _ => ?_
      have hne : v ≠ d.val := fun h => d.property (h ▸ hσv)
      simp [hne]
    · rw [sum_eq_single ⟨v, hσv⟩, F2.eq_one_of_ne_zero hσv]
      · simp
      · intro d _ hd
        have hne : v ≠ d.val := fun h => hd (Subtype.ext h.symm)
        simp [hne]
      · simp
  · refine hwt_le.trans ?_
    unfold pairingCost weight
    refine add_le_add ?_ ?_
    · exact sum_le_sum_of_subset_of_nonneg hP_sub fun e _ _ => defectDist_nonneg σ e
    · exact sum_le_sum_of_subset_of_nonneg hU_sub fun u _ _ => by simp [defectBdist]

/-- **Unconditional polynomial RAM step-count bound** for `BoundaryMatching.decodeFullC`,
expressed directly in `m = |Defect σ|`, `|V|`, and `|E|`. -/
theorem decodeFullC_cost_le [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → V × V} {O : V → Prop} [DecidablePred O] {vList : List V}
    (hv_all : ∀ v, v ∈ vList) (hv_nd : vList.Nodup) {eList : List E} (he_all : ∀ e, e ∈ eList)
    (he_nd : eList.Nodup) (σ : V → F2) :
    let m := Fintype.card (Defect σ)
    let nV := Fintype.card V
    let nE := Fintype.card E
    (decodeFullC ends O vList eList σ).cost ≤
      160000 * m ^ 3 + 12 * (m + 1) * nV * nE + 2 * m ^ 2 +
        8 * (m + 1) * nV + 11 * m + nE + 5 := by
  dsimp only
  set m := Fintype.card (Defect σ)
  set nV := Fintype.card V
  set nE := Fintype.card E
  have hlenV : vList.length = nV := list_length_eq_card hv_all hv_nd
  have hlenE : eList.length = nE := list_length_eq_card he_all he_nd
  have hd_mem : ∀ d : Defect σ, d ∈ (defectsOfVertsC σ vList).val := fun d =>
    (mem_defectsOfVertsC σ vList d).mpr (hv_all d.val)
  have hd_nd : (defectsOfVertsC σ vList).val.Nodup := nodup_defectsOfVertsC σ hv_nd
  have hdef_cost : (defectsOfVertsC σ vList).cost = 2 * nV := by
    rw [defectsOfVertsC_cost, hlenV]
  unfold decodeFullC
  simp only [Costed.bind_cost, Costed.lengthC_val, Costed.lengthC_cost]
  cases hd_eq : (defectsOfVertsC σ vList).val with
  | nil =>
    simp only [Costed.pure_cost, add_zero, hlenV, hlenE, hdef_cost]
    have h8 : 3 * nV ≤ 8 * (m + 1) * nV := by
      have : 3 ≤ 8 * (m + 1) := by omega
      exact Nat.mul_le_mul_right nV this
    omega
  | cons r rest =>
    simp only [Costed.bind_cost, Costed.lengthC_val, Costed.lengthC_cost,
      Costed.op_val, Costed.op_cost, Costed.pure_cost, add_zero]
    set all := r :: rest
    have hall_mem : ∀ d : Defect σ, d ∈ all := fun d => hd_eq ▸ hd_mem d
    have hall_nd : all.Nodup := hd_eq ▸ hd_nd
    have hall_len : all.length = m := list_length_eq_card hall_mem hall_nd
    have hbvs_mem : ∀ x : Defect σ ⊕ Defect σ, x ∈ (bvsOfDefectsC all).val := fun x => by
      unfold bvsOfDefectsC
      cases x with
      | inl d => exact List.mem_append_left _ (List.mem_map_of_mem (hall_mem d))
      | inr d => exact List.mem_append_right _ (List.mem_map_of_mem (hall_mem d))
    have hbvs_nd : (bvsOfDefectsC all).val.Nodup := by
      unfold bvsOfDefectsC
      refine List.nodup_append.mpr ⟨hall_nd.map Sum.inl_injective, hall_nd.map Sum.inr_injective,
        ?_⟩
      intro x hx y hy hxy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      cases hxy
    have hbfO_cost : (bfRunC ends vList eList vList.length (fun v => decide (O v))).cost ≤
        5 * nV + 12 * nV * nE :=
      (bfRunC_cost_le ends vList eList vList.length (fun v => decide (O v))).trans
        (by rw [hlenV, hlenE])
    have hbfD_cost : (Costed.tab all fun u =>
        bfRunC ends vList eList vList.length (fun v => decide (v = u.val))).cost ≤
        m * (5 * nV + 12 * nV * nE + 1) := by
      have h := Costed.tab_cost_le all
        (fun u : Defect σ => bfRunC ends vList eList vList.length (fun v => decide (v = u.val)))
        (k := 5 * nV + 12 * nV * nE)
        (fun u _ => (bfRunC_cost_le ends vList eList vList.length
          (fun v => decide (v = u.val))).trans (by rw [hlenV, hlenE]))
      rwa [hall_len] at h
    have hbvs_cost : (bvsOfDefectsC all).cost = 2 * m := by
      simp [bvsOfDefectsC, hall_len]
    set bfO_c := bfRunC ends vList eList vList.length (fun v => decide (O v))
    set bfD_c := Costed.tab all fun u =>
      bfRunC ends vList eList vList.length (fun v => decide (v = u.val))
    set w := tableBoundaryWeight bfD_c.val bfO_c.val all.length (eList.length + 1)
    set run_c := Blossom.Impl.run boundaryGraph w (bvsOfDefectsC all).val (Sum.inl r)
    set rt_c := routeMatchedC bfD_c.val bfO_c.val vList.length run_c.val.mate all
    have hrun_cost : run_c.cost ≤ 160000 * m ^ 3 := by
      calc run_c.cost ≤ 20000 * Fintype.card (Defect σ ⊕ Defect σ) ^ 3 :=
            Blossom.Impl.run_cost_le boundaryGraph_loopless hbvs_mem hbvs_nd (Sum.inl r)
        _ = 160000 * m ^ 3 := by rw [Fintype.card_sum]; ring
    have hrt_cost : rt_c.cost ≤ m * (2 * m + 3 * nV + 6) :=
      (routeMatchedC_cost_le bfD_c.val bfO_c.val vList.length run_c.val.mate all).trans
        (by rw [hall_len, hlenV])
    have hlin1 : 12 * (m + 1) * nV * nE = 12 * nV * nE + m * (12 * nV * nE) := by ring
    have hlin2 : m * (5 * nV + 12 * nV * nE + 1) =
        5 * m * nV + m * (12 * nV * nE) + m := by ring
    have hlin3 : m * (2 * m + 3 * nV + 6) = 2 * m ^ 2 + 3 * m * nV + 6 * m := by ring
    have hlin4 : 8 * (m + 1) * nV = 5 * m * nV + 3 * m * nV + 8 * nV := by ring
    change vList.length + (eList.length + ((defectsOfVertsC σ vList).cost +
      (all.length + (1 + (bfO_c.cost + (bfD_c.cost + ((bvsOfDefectsC all).cost +
        (run_c.cost + rt_c.cost)))))))) ≤ _
    omega

private theorem decodeFullC_val_spec [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → V × V} {O : V → Prop} [DecidablePred O] {vList : List V}
    (hv_all : ∀ v, v ∈ vList) (hv_nd : vList.Nodup) {eList : List E} (he_all : ∀ e, e ∈ eList)
    (he_nd : eList.Nodup) {σ : V → F2} {w₀ : E → F2} (hw₀ : relBd ends O w₀ = σ) :
    relBd ends O (decodeFullC ends O vList eList σ).val = σ ∧
      (∀ w, relBd ends O w = σ →
        hammingNorm (decodeFullC ends O vList eList σ).val ≤ hammingNorm w) := by
  have hlenE : eList.length = Fintype.card E := list_length_eq_card he_all he_nd
  have hd_mem : ∀ d : Defect σ, d ∈ (defectsOfVertsC σ vList).val := fun d =>
    (mem_defectsOfVertsC σ vList d).mpr (hv_all d.val)
  have hd_nd : (defectsOfVertsC σ vList).val.Nodup := nodup_defectsOfVertsC σ hv_nd
  unfold decodeFullC
  simp only [Costed.bind_val, Costed.lengthC_val]
  cases hd_eq : (defectsOfVertsC σ vList).val with
  | nil =>
    have hσ0 : σ = 0 := by
      funext v; by_contra hv
      have := hd_mem ⟨v, hv⟩; rw [hd_eq] at this; simp at this
    exact ⟨by simp [hσ0], fun _ _ => by simp [hammingNorm]⟩
  | cons r rest =>
    simp only [Costed.bind_val, Costed.lengthC_val, Costed.op_val, Costed.pure_val]
    set all := r :: rest
    have hall_mem : ∀ d : Defect σ, d ∈ all := fun d => hd_eq ▸ hd_mem d
    have hall_nd : all.Nodup := hd_eq ▸ hd_nd
    have hall_len : all.length = Fintype.card (Defect σ) := list_length_eq_card hall_mem hall_nd
    have hbvs_mem : ∀ x : Defect σ ⊕ Defect σ, x ∈ (bvsOfDefectsC all).val := fun x => by
      unfold bvsOfDefectsC
      cases x with
      | inl d => exact List.mem_append_left _ (List.mem_map_of_mem (hall_mem d))
      | inr d => exact List.mem_append_right _ (List.mem_map_of_mem (hall_mem d))
    have hbvs_nd : (bvsOfDefectsC all).val.Nodup := by
      unfold bvsOfDefectsC
      refine List.nodup_append.mpr ⟨hall_nd.map Sum.inl_injective, hall_nd.map Sum.inr_injective,
        ?_⟩
      intro x hx y hy hxy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      cases hxy
    set bfO := (bfRunC ends vList eList vList.length (fun v => decide (O v))).val
    set bfD : Defect σ → BFState V E := fun u =>
      (bfRunC ends vList eList vList.length (fun v => decide (v = u.val))).val
    set C : ℚ := (Fintype.card (Defect σ) : ℚ) * ((Fintype.card E : ℚ) + 1) + 1
    have hw_eq : tableBoundaryWeight bfD bfO all.length (eList.length + 1) =
        fun e => C - boundaryCost (defectDist ends σ) (defectBdist ends O σ) e := by
      funext e
      have hdd : tableDefectDist bfD (eList.length + 1) = defectDist ends σ := by
        funext e'
        induction e' using Sym2.ind with
        | mk a b =>
          simp only [tableDefectDist, defectDist, Sym2.lift_mk, tablePairDist, hlenE]
          have h1 := (bfRunC_dist_single ends hv_all hv_nd he_all a.val b.val).1
          have h2 := (bfRunC_dist_single ends hv_all hv_nd he_all b.val a.val).1
          have hnat : min (((bfD a).dist b.val).getD (Fintype.card E + 1))
              (((bfD b).dist a.val).getD (Fintype.card E + 1)) = pairDist ends a.val b.val := by
            rw [h1, h2, pairDist_comm b.val a.val, min_self]
          exact_mod_cast hnat
      have hbd : tableDefectBdist bfO (eList.length + 1) = defectBdist ends O σ := by
        funext a
        unfold tableDefectBdist defectBdist
        rw [hlenE]
        exact_mod_cast (bfRunC_dist_open ends O hv_all hv_nd he_all a.val).1
      unfold tableBoundaryWeight
      rw [hdd, hbd, hall_len, hlenE]
      push_cast; rfl
    set wfn := tableBoundaryWeight bfD bfO all.length (eList.length + 1)
    set c := (Blossom.Impl.run boundaryGraph wfn (bvsOfDefectsC all).val (Sum.inl r)).val
    have hrel : Blossom.Impl.Rel boundaryGraph wfn c :=
      Blossom.Impl.run_rel boundaryGraph_loopless hbvs_mem hbvs_nd (Sum.inl r)
    have hmax : IsMaxWeight boundaryGraph wfn c.abs.M :=
      Blossom.Impl.run_isMaxWeight boundaryGraph_loopless hbvs_mem hbvs_nd (Sum.inl r)
    rw [hw_eq] at hmax
    have hC : (Fintype.card (Defect σ) : ℚ) * ((Fintype.card E : ℚ) + 1) < C := by
      dsimp only [C]; linarith
    have hk : Fintype.card (Defect σ ⊕ Defect σ) = 2 * Fintype.card (Defect σ) := by
      rw [Fintype.card_sum]; ring
    have hb' := fun e (he : e ∈ (boundaryGraph : Finset (Sym2 (Defect σ ⊕ Defect σ)))) =>
      boundaryCost_bounds (bdist := defectBdist ends O σ) (defectDist_nonneg (ends := ends) σ)
        (fun u => by simp [defectBdist]) (defectDist_le (ends := ends) σ)
        (fun u => by
          simpa [defectBdist] using (Nat.cast_le (α := ℚ)).2
            (openDist_le_card (ends := ends) (O := O) u.val))
        (by positivity) he
    have hperf : IsPerfect boundaryGraph c.abs.M :=
      ((isMaxWeight_iff_minCost boundaryGraph_loopless hk (by positivity)
        (fun e he => (hb' e he).1) (fun e he => (hb' e he).2) hC
        ⟨_, liftPairing_isPerfect (IsMatching.empty _)⟩ c.abs.M).mp hmax).1
    have hmin := fun P (hP : IsMatching completeEdges P) =>
      boundary_maxWeight_minPairing (defectDist_nonneg (ends := ends) σ)
        (fun u => by simp [defectBdist]) (defectDist_le (ends := ends) σ)
        (fun u => by
          simpa [defectBdist] using (Nat.cast_le (α := ℚ)).2
            (openDist_le_card (ends := ends) (O := O) u.val))
        (by positivity) hC hmax P hP
    have hσO : ∀ v, O v → σ v = 0 := fun v hv => hw₀ ▸ relBd_apply_of_open _ _ _ hv
    have hlt0 : pairingCost (defectDist ends σ) (defectBdist ends O σ) (pullPairing c.abs.M) <
        Fintype.card E + 1 := by
      obtain ⟨P₀, hP₀, hc₀⟩ := exists_matching_le hw₀
      exact ((hmin P₀ hP₀).trans hc₀).trans_lt (hammingNorm_lt_card_succ w₀)
    have hrt := routeMatchedC_spec (ends := ends) (O := O) hv_all hv_nd he_all hσO hall_mem
      hrel.mate_symm hperf hlt0
    refine ⟨hrt.1, fun w hw => ?_⟩
    obtain ⟨Pw, hPw, hcw⟩ := exists_matching_le hw
    exact_mod_cast hrt.2.trans ((hmin Pw hPw).trans hcw)

/-- **End-to-end correctness and polynomial RAM cost of `BoundaryMatching.decodeFullC`**
(Gottesman §17.2.1–§17.2.2, Algorithm 17.6; DKLP §5.1): whenever `σ` is realizable
(`relBd ends O w₀ = σ`), `decodeFullC ends O vList eList σ` returns a chain with exact syndrome
`σ` and globally minimum Hamming weight among all chains with syndrome `σ`, in at most
`160000 m³ + 12 (m + 1) |V| |E| + 2 m² + 8 (m + 1) |V| + 11 m + |E| + 5` elementary RAM
operations. -/
theorem decodeFullC_spec [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → V × V} {O : V → Prop} [DecidablePred O] {vList : List V}
    (hv_all : ∀ v, v ∈ vList) (hv_nd : vList.Nodup) {eList : List E} (he_all : ∀ e, e ∈ eList)
    (he_nd : eList.Nodup) {σ : V → F2} {w₀ : E → F2} (hw₀ : relBd ends O w₀ = σ) :
    let m := Fintype.card (Defect σ)
    let nV := Fintype.card V
    let nE := Fintype.card E
    relBd ends O (decodeFullC ends O vList eList σ).val = σ ∧
      (∀ w, relBd ends O w = σ →
        hammingNorm (decodeFullC ends O vList eList σ).val ≤ hammingNorm w) ∧
      (decodeFullC ends O vList eList σ).cost ≤
        160000 * m ^ 3 + 12 * (m + 1) * nV * nE + 2 * m ^ 2 +
          8 * (m + 1) * nV + 11 * m + nE + 5 :=
  let h := decodeFullC_val_spec hv_all hv_nd he_all he_nd hw₀
  ⟨h.1, h.2, decodeFullC_cost_le hv_all hv_nd he_all he_nd σ⟩

end MainProofs

end BoundaryMatching
