/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BlossomImpl.State

/-!
# Edmonds' algorithm with explicit data structures: new outer vertices

Growing the tree, collapsing a blossom and expanding one make a set `U` of vertices outer. This
file updates the three least-slack arrays of `Edmonds.Blossom.Impl.Conc` for such a change in
`O(n (|U| + 1))` operations on `n` vertices (`Edmonds.Blossom.Impl.addOuter`):

* for a vertex outside the outer part, the old least-slack edge is compared with the edges to
  `U`;
* for a new outer vertex, its column of the row array is filled in one pass over the vertices;
* for an old outer vertex, the entries of its column at the new outer nodes are reset to a given
  value (the merged rows of the old outer nodes of a collapsed cycle), then updated in a pass
  over `U`;
* for an old outer node, the least-slack edge to another outer node is compared with the edges to
  `U`; for a new outer node it is a pass over its row.

The arrays are updated in place: the entries not listed keep their value.
`Edmonds.Blossom.Impl.addOuterC` is the update with its operation count.

`Edmonds.Blossom.Impl.slackOK_addOuter` proves the result correct, and
`Edmonds.Blossom.Impl.outN_add` counts `U` as the decrease of the number of vertices outside the
outer part, against which the cost is charged.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2; the slack arrays are those of the cubic implementation (Lawler, *Combinatorial
Optimization*, Ch. 6).
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ)

section Defs

variable (c c1 : Conc V) (vs Ul : List V) (base : V → Finset V → Option V)

/-- The column of `v` in the row arrays: for every outer node, a vertex of it joined to `v` by
an edge of least slack, filled in one pass over the vertices. -/
def colArr (v : V) : Finset V → Option V :=
  vs.foldl (fun g a => if c1.top a ∈ c1.O ∧ s(a, v) ∈ E then
    Function.update g (c1.top a) (pick (fun a => c1.slk w a v) (g (c1.top a)) a) else g)
    fun _ => none

/-- The column of an old outer vertex `v`: its entries at the new outer nodes reset to `base v`,
then one pass over the new outer vertices. -/
def rowNew (v : V) : Finset V → Option V :=
  Ul.foldl (fun g a => if s(a, v) ∈ E then
    Function.update g (c1.top a) (pick (fun a => c1.slk w a v) (g (c1.top a)) a) else g)
    fun X => if X ∈ c1.O \ c.O then base v X else c.row X v

/-- The new row array: the columns of the new outer vertices are filled, the other columns are
updated at the new outer nodes. -/
def rowArr (X : Finset V) (v : V) : Option V :=
  if v ∈ Ul then colArr E w c1 vs v X else rowNew E w c c1 Ul base v X

/-- The new least-slack edges between outer nodes: a pass over its row for a new outer node, a
pass over the new outer vertices for an old one. -/
def best3Arr (X : Finset V) : Option (V × V) :=
  if X ∈ c1.O \ c.O then
    foldOpt vs (fun v => c1.top v ∈ c1.O ∧ c1.top v ≠ X) (fun v => rowArr E w c c1 vs Ul base X v)
      (fun v a => (a, v)) (fun p => c1.slk w p.1 p.2) none
  else if X ∈ c.O then
    foldOpt Ul (fun _ => True) (fun u => rowArr E w c c1 vs Ul base X u) (fun u a => (a, u))
      (fun p => c1.slk w p.1 p.2) (c.best3 X)
  else c.best3 X

/-- The state `c1` with the least-slack arrays of `c` updated for the new outer vertices `Ul`. -/
def addOuter : Conc V :=
  { c1 with
    best2 := fun v => argminL Ul (fun u => s(u, v) ∈ E) (fun u => c1.slk w u v) (c.best2 v)
    row := rowArr E w c c1 vs Ul base
    best3 := best3Arr E w c c1 vs Ul base }

end Defs

section Spec

variable {E w}

omit [DecidableEq V] in
theorem Conc.slk_congr {c c1 : Conc V} (hx : c1.x = c.x) : c1.slk w = c.slk w := by
  funext a b; simp [Conc.slk, hx]

variable {c c1 : Conc V} {vs Ul : List V} {base : V → Finset V → Option V}

theorem colArr_apply (v : V) (X : Finset V) :
    colArr E w c1 vs v X = argminL vs (fun a => (c1.top a ∈ c1.O ∧ s(a, v) ∈ E) ∧ c1.top a = X)
      (fun a => c1.slk w a v) none := by
  unfold colArr argminL
  rw [foldl_update_apply]

theorem rowNew_apply (v : V) (X : Finset V) :
    rowNew E w c c1 Ul base v X = argminL Ul (fun a => s(a, v) ∈ E ∧ c1.top a = X)
      (fun a => c1.slk w a v) (if X ∈ c1.O \ c.O then base v X else c.row X v) := by
  unfold rowNew argminL
  rw [foldl_update_apply]

omit [DecidableEq V] in
theorem argminL_of_forall_not {l : List V} {Q : V → Prop} [DecidablePred Q] {f : V → ℚ}
    {o : Option V} (h : ∀ a ∈ l, ¬ Q a) : argminL l Q f o = o := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih =>
    have ha : ¬ Q a := h a List.mem_cons_self
    change List.foldl (fun o a => if Q a then pick f o a else o)
      (if Q a then pick f o a else o) l = o
    simp only [ha, ↓reduceIte]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- The new row array holds least-slack edges. -/
theorem rowArr_spec (hvs : ∀ v, v ∈ vs) (hx : c1.x = c.x)
    (H1 : ∀ v, c1.top v ∈ c1.O ↔ c.top v ∈ c.O ∨ v ∈ Ul)
    (H2 : ∀ u ∈ Ul, c.top u ∉ c.O)
    (H3 : ∀ X ∈ c.O, X ∈ c1.O → ∀ a, c1.top a = X ↔ c.top a = X)
    (H6 : ∀ X ∈ c1.O, X ∉ c.O → ∀ v, v ∉ Ul → c1.top v ∈ c1.O → c1.top v ≠ X →
      IsArg (base v X) (fun a => s(a, v) ∈ E ∧ c1.top a = X ∧ a ∉ Ul) fun a => c.slk w a v)
    (hS : SlackOK E w c) {X : Finset V} (hX : X ∈ c1.O) {v : V}
    (hv : c1.top v ∈ c1.O) (hvX : c1.top v ≠ X) :
    IsArg (rowArr E w c c1 vs Ul base X v) (fun a => s(a, v) ∈ E ∧ c1.top a = X)
      fun a => c1.slk w a v := by
  rw [Conc.slk_congr hx]
  unfold rowArr
  split_ifs with hU
  · rw [colArr_apply, Conc.slk_congr hx]
    refine isArg_argminL_none _ _ fun a => ?_
    constructor
    · rintro ⟨he, ha⟩; exact ⟨hvs a, ⟨ha ▸ hX, he⟩, ha⟩
    · rintro ⟨-, ⟨-, he⟩, ha⟩; exact ⟨he, ha⟩
  rw [rowNew_apply, Conc.slk_congr hx]
  by_cases hXO : X ∈ c.O
  · have hnot : X ∉ c1.O \ c.O := fun h => (mem_sdiff.mp h).2 hXO
    have hno : ∀ a ∈ Ul, ¬ (s(a, v) ∈ E ∧ c1.top a = X) := fun a ha h =>
      H2 a ha (by rw [← (H3 X hXO hX a).mp h.2] at hXO; exact hXO)
    simp only [hnot, ↓reduceIte]
    rw [argminL_of_forall_not hno]
    have hvO : c.top v ∈ c.O := ((H1 v).mp hv).resolve_right hU
    have hvX' : c.top v ≠ X := fun h => hvX ((H3 X hXO hX v).mpr h)
    exact (hS.row X hXO v hvO hvX').congr fun a => by rw [H3 X hXO hX a]
  · have hin : X ∈ c1.O \ c.O := mem_sdiff.mpr ⟨hX, hXO⟩
    simp only [hin, ↓reduceIte]
    refine (isArg_argminL (H6 X hX hXO v hU hv hvX) Ul _).congr fun a => ?_
    constructor
    · rintro (⟨he, ha, -⟩ | ⟨-, he, ha⟩) <;> exact ⟨he, ha⟩
    · rintro ⟨he, ha⟩
      by_cases haU : a ∈ Ul
      · exact Or.inr ⟨haU, he, ha⟩
      · exact Or.inl ⟨he, ha, haU⟩

/-- The new least-slack edges between outer nodes. -/
theorem best3Arr_spec (hvs : ∀ v, v ∈ vs) (hx : c1.x = c.x)
    (H1 : ∀ v, c1.top v ∈ c1.O ↔ c.top v ∈ c.O ∨ v ∈ Ul)
    (H2 : ∀ u ∈ Ul, c.top u ∉ c.O)
    (H3 : ∀ X ∈ c.O, X ∈ c1.O → ∀ a, c1.top a = X ↔ c.top a = X)
    (H6 : ∀ X ∈ c1.O, X ∉ c.O → ∀ v, v ∉ Ul → c1.top v ∈ c1.O → c1.top v ≠ X →
      IsArg (base v X) (fun a => s(a, v) ∈ E ∧ c1.top a = X ∧ a ∉ Ul) fun a => c.slk w a v)
    (hS : SlackOK E w c) {X : Finset V} (hX : X ∈ c1.O) :
    IsArg (best3Arr E w c c1 vs Ul base X)
      (fun p => s(p.1, p.2) ∈ E ∧ c1.top p.1 = X ∧ c1.top p.2 ∈ c1.O ∧ c1.top p.2 ≠ X)
      fun p => c1.slk w p.1 p.2 := by
  have hUX : ∀ u ∈ Ul, c1.top u ∈ c1.O ∧ c1.top u ≠ X → IsArg
      (rowArr E w c c1 vs Ul base X u) (fun a => s(a, u) ∈ E ∧ c1.top a = X)
      fun a => c1.slk w a u := fun u _ hu => rowArr_spec hvs hx H1 H2 H3 H6 hS hX hu.1 hu.2
  have hvX : ∀ v ∈ vs, c1.top v ∈ c1.O ∧ c1.top v ≠ X → IsArg
      (rowArr E w c c1 vs Ul base X v) (fun a => s(a, v) ∈ E ∧ c1.top a = X)
      fun a => c1.slk w a v := fun u _ hu => rowArr_spec hvs hx H1 H2 H3 H6 hS hX hu.1 hu.2
  unfold best3Arr
  by_cases hXO : X ∈ c.O
  · have hnot : X ∉ c1.O \ c.O := fun h => (mem_sdiff.mp h).2 hXO
    simp only [hnot, hXO, ↓reduceIte]
    have hU' : ∀ u ∈ Ul, c1.top u ∈ c1.O ∧ c1.top u ≠ X := fun u hu =>
      ⟨(H1 u).mpr (Or.inr hu), fun h => H2 u hu ((H3 X hXO hX u).mp h ▸ hXO)⟩
    have h0 : IsArg (c.best3 X)
        (fun p => s(p.1, p.2) ∈ E ∧ c.top p.1 = X ∧ c.top p.2 ∈ c.O ∧ c.top p.2 ≠ X)
        fun p => c1.slk w p.1 p.2 := by
      rw [Conc.slk_congr hx]; exact hS.best3 X hXO
    have h1 := isArg_foldOpt h0 Ul (fun _ => True)
      (g := fun u => rowArr E w c c1 vs Ul base X u) (h := fun u a => (a, u))
      (Q := fun u a => s(a, u) ∈ E ∧ c1.top a = X) fun u hu _ => hUX u hu (hU' u hu)
    refine h1.congr fun p => ?_
    constructor
    · rintro (⟨he, h1, h2, h3⟩ | ⟨u, hu, -, a, ⟨he, ha⟩, rfl⟩)
      · refine ⟨he, (H3 X hXO hX _).mpr h1, (H1 _).mpr (Or.inl h2), fun h => h3 ?_⟩
        exact (H3 X hXO hX _).mp h
      · exact ⟨he, ha, (hU' u hu).1, (hU' u hu).2⟩
    · rintro ⟨he, h1, h2, h3⟩
      by_cases hpU : p.2 ∈ Ul
      · exact Or.inr ⟨p.2, hpU, trivial, p.1, ⟨he, h1⟩, rfl⟩
      · exact Or.inl ⟨he, (H3 X hXO hX _).mp h1, ((H1 _).mp h2).resolve_right hpU,
          fun h => h3 ((H3 X hXO hX _).mpr h)⟩
  · have hin : X ∈ c1.O \ c.O := mem_sdiff.mpr ⟨hX, hXO⟩
    simp only [hin, ↓reduceIte]
    have h1 := isArg_foldOpt (P := fun _ => False) (o := none) (f := fun p => c1.slk w p.1 p.2)
      (fun _ h => h) vs (fun v => c1.top v ∈ c1.O ∧ c1.top v ≠ X)
      (g := fun u => rowArr E w c c1 vs Ul base X u) (h := fun u a => (a, u))
      (Q := fun u a => s(a, u) ∈ E ∧ c1.top a = X) hvX
    refine h1.congr fun p => ?_
    constructor
    · rintro (h | ⟨u, -, ⟨hu1, hu2⟩, a, ⟨he, ha⟩, rfl⟩)
      · exact h.elim
      · exact ⟨he, ha, hu1, hu2⟩
    · rintro ⟨he, h1, h2, h3⟩
      exact Or.inr ⟨p.2, hvs _, ⟨h2, h3⟩, p.1, ⟨he, h1⟩, rfl⟩

/-- **The least-slack arrays after new vertices become outer.** -/
theorem slackOK_addOuter (hvs : ∀ v, v ∈ vs) (hx : c1.x = c.x)
    (H1 : ∀ v, c1.top v ∈ c1.O ↔ c.top v ∈ c.O ∨ v ∈ Ul)
    (H2 : ∀ u ∈ Ul, c.top u ∉ c.O)
    (H3 : ∀ X ∈ c.O, X ∈ c1.O → ∀ a, c1.top a = X ↔ c.top a = X)
    (H6 : ∀ X ∈ c1.O, X ∉ c.O → ∀ v, v ∉ Ul → c1.top v ∈ c1.O → c1.top v ≠ X →
      IsArg (base v X) (fun a => s(a, v) ∈ E ∧ c1.top a = X ∧ a ∉ Ul) fun a => c.slk w a v)
    (hS : SlackOK E w c) : SlackOK E w (addOuter E w c c1 vs Ul base) := by
  refine ⟨fun v hv => ?_, fun X hX v hv hvX => ?_, fun X hX => ?_⟩
  · change IsArg (argminL Ul _ _ (c.best2 v)) (fun u => s(u, v) ∈ E ∧ c1.top u ∈ c1.O)
      fun u => c1.slk w u v
    change c1.top v ∉ c1.O at hv
    have hv' : c.top v ∉ c.O := fun h => hv ((H1 v).mpr (Or.inl h))
    rw [Conc.slk_congr hx]
    refine (isArg_argminL (hS.best2 v hv') Ul _).congr fun u => ?_
    rw [H1 u]
    constructor
    · rintro (⟨he, hu⟩ | ⟨hu, he⟩)
      · exact ⟨he, Or.inl hu⟩
      · exact ⟨he, Or.inr hu⟩
    · rintro ⟨he, hu | hu⟩
      · exact Or.inl ⟨he, hu⟩
      · exact Or.inr ⟨hu, he⟩
  · exact rowArr_spec hvs hx H1 H2 H3 H6 hS hX hv hvX
  · exact best3Arr_spec hvs hx H1 H2 H3 H6 hS hX

end Spec

section Count

variable [Fintype V] {E w}

/-- The new outer vertices are counted by the decrease of the number of vertices outside the
outer part. -/
theorem outN_add {σ τ : State V} {c c1 : Conc V} {Ul : List V} (hnd : Ul.Nodup)
    (h1 : ∀ v, v ∈ σ.Overt ↔ c.top v ∈ c.O) (h2 : ∀ v, v ∈ τ.Overt ↔ c1.top v ∈ c1.O)
    (H1 : ∀ v, c1.top v ∈ c1.O ↔ c.top v ∈ c.O ∨ v ∈ Ul) (H2 : ∀ u ∈ Ul, c.top u ∉ c.O) :
    outN τ + Ul.length = outN σ := by
  unfold outN
  rw [← List.toFinset_card_of_nodup hnd, ← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_sdiff, mem_univ, true_and, mem_union, List.mem_toFinset, h1, h2, H1]
    constructor
    · rintro (h | h)
      · exact fun h' => h (Or.inl h')
      · exact H2 v h
    · intro h
      by_cases hv : v ∈ Ul
      · exact Or.inr hv
      · exact Or.inl fun h' => h'.elim h hv
  · rw [disjoint_left]
    intro v hv hvU
    simp only [mem_sdiff, mem_univ, true_and, h2, H1] at hv
    exact hv (Or.inr (List.mem_toFinset.mp hvU))

omit [Fintype V] in
/-- The new outer nodes are at most as many as the new outer vertices, when every outer node is
the node of one of its vertices. -/
theorem card_sdiff_O_le {c c1 : Conc V} {Ul : List V}
    (hex : ∀ X ∈ c1.O, ∃ a, c1.top a = X) (H1 : ∀ v, c1.top v ∈ c1.O ↔ c.top v ∈ c.O ∨ v ∈ Ul)
    (H3 : ∀ X ∈ c.O, X ∈ c1.O → ∀ a, c1.top a = X ↔ c.top a = X) (hsub : c.O ⊆ c1.O) :
    (c1.O \ c.O).card ≤ Ul.length := by
  refine (card_le_card_of_surjOn c1.top fun X hX => ?_).trans (List.toFinset_card_le Ul)
  obtain ⟨hX1, hX0⟩ := mem_sdiff.mp (mem_coe.mp hX)
  obtain ⟨a, ha⟩ := hex X hX1
  refine ⟨a, mem_coe.mpr (List.mem_toFinset.mpr ?_), ha⟩
  have h2 : c1.top a ∈ c1.O := by rw [ha]; exact hX1
  rcases (H1 a).mp h2 with h | h
  · exfalso
    have h3 := (H3 _ h (hsub h) a).mpr rfl
    rw [ha] at h3
    exact hX0 (h3 ▸ h)
  · exact h

end Count

/-! ### The update with its operation count -/

section Costed

open Costed

variable (c c1 : Conc V) (vs Ul : List V)

/-- `colArr` with its operation count: a fresh column, written at the node of each vertex, then
one pass over the vertices. -/
def colArrC (v : V) : Costed (Finset V → Option V) := do
  let g0 ← tab (vs.map c1.top) fun _ => op (none : Option V)
  foldlC (fun g a => do
    let t ← op (c1.top a)
    let bO ← op (decide (t ∈ c1.O))
    let bE ← op (decide (s(a, v) ∈ E))
    if bO && bE then do
      let ga ← op (g t)
      let p ← pickC (fun a => c1.slkC w a v) ga a
      op (Function.update g t p)
    else pure g) vs g0

/-- `rowNew` with its operation count: the entries at the new outer nodes `N` reset to the values
computed by `baseC`, then one pass over the new outer vertices. -/
def rowNewC (N : Finset (Finset V)) (baseC : V → Finset V → Costed (Option V)) (v : V) :
    Costed (Finset V → Option V) := do
  let g0 ← patch N (baseC v) fun X => c.row X v
  foldlC (fun g a => do
    let bE ← op (decide (s(a, v) ∈ E))
    if bE then do
      let t ← op (c1.top a)
      let ga ← op (g t)
      let p ← pickC (fun a => c1.slkC w a v) ga a
      op (Function.update g t p)
    else pure g) Ul g0

/-- The new column of a vertex: the filled column `cols v` of a new outer vertex, `rowNewC` for
the other vertices. -/
def colC (N : Finset (Finset V)) (baseC : V → Finset V → Costed (Option V))
    (cols : V → Finset V → Option V) (v : V) : Costed (Finset V → Option V) := do
  let b ← memL v Ul
  if b then op (cols v) else rowNewC E w c c1 Ul N baseC v

/-- The new least-slack edge of an old outer node `X`, from the new row array `col`. -/
def best3OldC (col : V → Finset V → Option V) (X : Finset V) : Costed (Option (V × V)) := do
  let o ← op (c.best3 X)
  foldOptC Ul (fun _ => op true) (fun u => op (col u X)) (fun u a => (a, u))
    (fun p => c1.slkC w p.1 p.2) o

/-- The least-slack edge of a new outer node `X`, from the new row array `col`. -/
def best3NewC (col : V → Finset V → Option V) (X : Finset V) : Costed (Option (V × V)) :=
  foldOptC vs (fun v => do
      let t ← op (c1.top v)
      let bO ← op (decide (t ∈ c1.O))
      let bX ← op (decide (t ≠ X))
      op (bO && bX)) (fun v => op (col v X)) (fun v a => (a, v)) (fun p => c1.slkC w p.1 p.2)
    none

/-- `addOuter` with its operation count, for the new outer nodes `N` and the values `baseC` of
`base`: the vertex array `best2` in one pass, the columns of the new outer vertices, the other
columns at the new outer nodes, and the array `best3` at the old and at the new outer nodes. -/
def addOuterC (N : Finset (Finset V)) (baseC : V → Finset V → Costed (Option V)) :
    Costed (Conc V) := do
  let b2 ← tab vs fun v => do
    let o ← op (c.best2 v)
    argminLC Ul (fun u => op (decide (s(u, v) ∈ E))) (fun u => c1.slkC w u v) o
  let cols ← tab Ul (colArrC E w c1 vs)
  let col ← tab vs (colC E w c c1 Ul N baseC cols)
  let b3 ← patch c.O (best3OldC w c c1 Ul col) c.best3
  let b3' ← patch N (best3NewC w c1 vs col) b3
  pure { c1 with best2 := b2, row := fun X v => col v X, best3 := b3' }

/-- The test that a vertex lies in the node `Y`: a read of its node and a comparison. -/
def nodeTestC (Y : Finset V) (a : V) : Costed Bool := do
  let t ← op (c.top a)
  op (decide (t = Y))

variable {E w c c1 vs Ul}

theorem nodeTestC_val (Y : Finset V) (a : V) : (nodeTestC c Y a).val = decide (c.top a = Y) :=
  rfl

theorem nodeTestC_cost (Y : Finset V) (a : V) : (nodeTestC c Y a).cost = 2 :=
  rfl

theorem colArrC_val (v : V) : (colArrC E w c1 vs v).val = colArr E w c1 vs v := by
  simp only [colArrC, colArr, bind_val, tab_val, op_val, foldlC_val]
  congr 1
  funext g a
  by_cases h1 : c1.top a ∈ c1.O <;> by_cases h2 : s(a, v) ∈ E <;> simp [h1, h2, pickC_val]

theorem rowNewC_val {N : Finset (Finset V)} {baseC : V → Finset V → Costed (Option V)}
    {base : V → Finset V → Option V} (hN : N = c1.O \ c.O)
    (hb : ∀ v X, (baseC v X).val = base v X) (v : V) :
    (rowNewC E w c c1 Ul N baseC v).val = rowNew E w c c1 Ul base v := by
  simp only [rowNewC, rowNew, bind_val, patch_val, op_val, foldlC_val, hN, hb]
  congr 1
  funext g a
  by_cases h2 : s(a, v) ∈ E <;> simp [h2, pickC_val]

theorem addOuterC_val {N : Finset (Finset V)} {baseC : V → Finset V → Costed (Option V)}
    {base : V → Finset V → Option V} (hN : N = c1.O \ c.O)
    (hb : ∀ v X, (baseC v X).val = base v X) :
    (addOuterC E w c c1 vs Ul N baseC).val = addOuter E w c c1 vs Ul base := by
  have hcol : ∀ X v, (colC E w c c1 Ul N baseC (fun v => (colArrC E w c1 vs v).val) v).val X =
      rowArr E w c c1 vs Ul base X v := by
    intro X v
    by_cases hv : v ∈ Ul
    · simp [colC, rowArr, hv, colArrC_val]
    · simp [colC, rowArr, hv, rowNewC_val hN hb]
  simp only [addOuterC, addOuter, bind_val, pure_val, tab_val, patch_val]
  congr 1
  · funext v
    simp only [op_val]
    exact argminLC_val _ _ _ _ _ fun u => rfl
  · funext X v
    exact hcol X v
  · funext X
    unfold best3Arr
    rw [← hN]
    split_ifs with hXN hXO
    · simp only [best3NewC]
      rw [foldOptC_val (R' := fun v => c1.top v ∈ c1.O ∧ c1.top v ≠ X) _ _ _ _ _ _
        fun v => by
          simp only [bind_val, op_val]
          by_cases h1 : c1.top v ∈ c1.O <;> by_cases h2 : c1.top v = X <;> simp [h1, h2]]
      simp only [op_val, hcol, Conc.slkC_val]
    · simp only [best3OldC, bind_val, op_val]
      rw [foldOptC_val (R' := fun _ => True) _ _ _ _ _ _ fun _ => rfl]
      simp only [op_val, hcol, Conc.slkC_val]
    · rfl

theorem colArrC_cost_le (v : V) : (colArrC E w c1 vs v).cost ≤ 20 * vs.length := by
  have h1 := tab_cost_le (vs.map c1.top) (fun _ => op (none : Option V)) (k := 1)
    fun _ _ => le_refl 1
  have h2 := foldlC_cost_le (l := vs) (k := 17) (fun g a => (do
    let t ← op (c1.top a)
    let bO ← op (decide (t ∈ c1.O))
    let bE ← op (decide (s(a, v) ∈ E))
    if bO && bE then do
      let ga ← op (g t)
      let p ← pickC (fun a => c1.slkC w a v) ga a
      op (Function.update g t p)
    else pure g : Costed (Finset V → Option V))) (fun g a _ => by
      have := pickC_cost_le (fun a => c1.slkC w a v) (g (c1.top a)) a (k := 5) fun _ => by simp
      simp only [bind_cost, op_cost]
      split
      · simp only [bind_cost, op_cost, op_val]; omega
      · simp) (tab (vs.map c1.top) fun _ => op (none : Option V)).val
  simp only [colArrC, bind_cost]
  simp only [List.length_map] at h1
  omega

theorem rowNewC_cost_le {N : Finset (Finset V)} {baseC : V → Finset V → Costed (Option V)}
    {kb : ℕ} (hb : ∀ v X, (baseC v X).cost ≤ kb) (v : V) :
    (rowNewC E w c c1 Ul N baseC v).cost ≤ N.card * (kb + 1) + 17 * Ul.length := by
  have h1 := patch_cost_le N (baseC v) (fun X => c.row X v) (k := kb) fun X _ => hb v X
  have h2 := foldlC_cost_le (l := Ul) (k := 16) (fun g a => (do
    let bE ← op (decide (s(a, v) ∈ E))
    if bE then do
      let t ← op (c1.top a)
      let ga ← op (g t)
      let p ← pickC (fun a => c1.slkC w a v) ga a
      op (Function.update g t p)
    else pure g : Costed (Finset V → Option V))) (fun g a _ => by
      have := pickC_cost_le (fun a => c1.slkC w a v) (g (c1.top a)) a (k := 5) fun _ => by simp
      simp only [bind_cost, op_cost]
      split
      · simp only [bind_cost, op_cost, op_val]; omega
      · simp) (patch N (baseC v) fun X => c.row X v).val
  simp only [rowNewC, bind_cost]
  omega

theorem addOuterC_cost_le {N : Finset (Finset V)} {baseC : V → Finset V → Costed (Option V)}
    {n u k kb : ℕ} (hn : vs.length = n) (hu : Ul.length ≤ u) (hO : c.O.card ≤ n)
    (hk : N.card ≤ k) (hb : ∀ v X, (baseC v X).cost ≤ kb) :
    (addOuterC E w c c1 vs Ul N baseC).cost ≤ 70 * (n + 1) * (u + 1) + n * k * (kb + 20) + k := by
  have e1 := tab_cost_le vs (fun v => (do
    let o ← op (c.best2 v)
    argminLC Ul (fun u => op (decide (s(u, v) ∈ E))) (fun u => c1.slkC w u v) o :
      Costed (Option V))) (k := 14 * Ul.length + 1) fun v _ => by
    have := argminLC_cost_le Ul (fun u => op (decide (s(u, v) ∈ E))) (fun u => c1.slkC w u v)
      (c.best2 v) (kq := 1) (kf := 5) (fun _ _ => le_refl 1) fun _ => by simp
    simp only [bind_cost, op_cost, op_val]
    omega
  have e2 := tab_cost_le Ul (colArrC E w c1 vs) (k := 20 * vs.length) fun v _ =>
    colArrC_cost_le v
  have e3 := tab_cost_le vs (colC E w c c1 Ul N baseC (tab Ul (colArrC E w c1 vs)).val)
    (k := Ul.length + 2 + N.card * (kb + 1) + 17 * Ul.length) fun v _ => by
    have := rowNewC_cost_le (c := c) (c1 := c1) (E := E) (w := w) (Ul := Ul) (N := N) hb v
    simp only [colC, bind_cost, memL_cost]
    split
    · simp only [op_cost]; omega
    · omega
  have e4 := patch_cost_le c.O (best3OldC w c c1 Ul (tab vs (colC E w c c1 Ul N baseC
    (tab Ul (colArrC E w c1 vs)).val)).val) c.best3 (k := 15 * Ul.length + 1) fun X _ => by
    have := foldOptC_cost_le Ul (fun _ => op true)
      (fun u => op ((tab vs (colC E w c c1 Ul N baseC (tab Ul (colArrC E w c1 vs)).val)).val u X))
      (fun u a => (a, u)) (fun p => c1.slkC w p.1 p.2) (c.best3 X) (kr := 1) (kg := 1) (kf := 5)
      (fun _ _ => le_refl 1) (fun _ _ => le_refl 1) fun _ => by simp
    simp only [best3OldC, bind_cost, op_cost, op_val]
    omega
  have e5 := patch_cost_le N (best3NewC w c1 vs (tab vs (colC E w c c1 Ul N baseC
    (tab Ul (colArrC E w c1 vs)).val)).val) (patch c.O (best3OldC w c c1 Ul (tab vs (colC E w c c1
    Ul N baseC (tab Ul (colArrC E w c1 vs)).val)).val) c.best3).val (k := 18 * vs.length)
    fun X _ => by
    have := foldOptC_cost_le vs (fun v => (do
        let t ← op (c1.top v)
        let bO ← op (decide (t ∈ c1.O))
        let bX ← op (decide (t ≠ X))
        op (bO && bX) : Costed Bool))
      (fun v => op ((tab vs (colC E w c c1 Ul N baseC (tab Ul (colArrC E w c1 vs)).val)).val v X))
      (fun v a => (a, v)) (fun p => c1.slkC w p.1 p.2) none (kr := 4) (kg := 1) (kf := 5)
      (fun _ _ => by simp) (fun _ _ => le_refl 1) fun _ => by simp
    simp only [best3NewC]
    omega
  simp only [addOuterC, bind_cost, pure_cost]
  rw [hn] at e1 e2 e3 e5
  have f2 : Ul.length * (20 * n + 1) ≤ u * (20 * n + 1) := Nat.mul_le_mul_right _ hu
  have f1 : n * (14 * Ul.length + 1 + 1) ≤ n * (14 * u + 2) := Nat.mul_le_mul_left _ (by omega)
  have f3 : n * (Ul.length + 2 + N.card * (kb + 1) + 17 * Ul.length + 1) ≤
      n * (18 * u + 3 + k * (kb + 1)) := Nat.mul_le_mul_left _ (by
    have := Nat.mul_le_mul_right (kb + 1) hk
    omega)
  have f4 : c.O.card * (15 * Ul.length + 1 + 1) ≤ n * (15 * u + 2) :=
    Nat.mul_le_mul hO (by omega)
  have f5 : N.card * (18 * n + 1) ≤ k * (18 * n + 1) := Nat.mul_le_mul_right _ hk
  have g : n * (14 * u + 2) + u * (20 * n + 1) + n * (18 * u + 3 + k * (kb + 1)) +
      n * (15 * u + 2) + k * (18 * n + 1) ≤ 70 * (n + 1) * (u + 1) + n * k * (kb + 20) + k := by
    have := Nat.zero_le (n * u)
    have := Nat.zero_le (n * k)
    nlinarith
  linarith

end Costed

end Impl

end Blossom

end Edmonds
