/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomImpl.Basic

/-!
# Edmonds' algorithm with explicit data structures: new outer vertices

Growing the tree, collapsing a blossom and expanding one make a set `U` of vertices outer. This
file updates the three least-slack arrays of `Edmonds.Blossom.Impl.Conc` for such a change in
`O(n (|U| + 1))` operations on `n` vertices (`Edmonds.Blossom.Impl.addOuter`):

* for a vertex outside the outer part, the old least-slack edge is compared with the edges to
  `U`;
* for a new outer vertex, its column of the row array is filled in one pass over the vertices;
* for an old outer vertex and a new outer node, the row entry is a pass over `U`, started from
  a given value (the merged rows of the old outer nodes of a collapsed cycle);
* for an old outer node, the least-slack edge to another outer node is compared with the edges to
  `U`; for a new outer node it is a pass over its row.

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

variable {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ)

section Defs

variable (c c1 : Conc V) (vs Ul : List V) (base : V → Finset V → Option V)

/-- The column of `v` in the row arrays: for every outer node, a vertex of it joined to `v` by
an edge of least slack, filled in one pass over the vertices. -/
def colArr (v : V) : Finset V → Option V :=
  vs.foldl (fun g a => if c1.top a ∈ c1.O ∧ s(a, v) ∈ E then
    Function.update g (c1.top a) (pick (fun a => c1.slk w a v) (g (c1.top a)) a) else g)
    fun _ => none

/-- The row entries of the new outer nodes at an old outer vertex `v`: one pass over the new
outer vertices, started from `base v`. -/
def rowNew (v : V) : Finset V → Option V :=
  Ul.foldl (fun g a => if s(a, v) ∈ E then
    Function.update g (c1.top a) (pick (fun a => c1.slk w a v) (g (c1.top a)) a) else g)
    (base v)

/-- The new row array. -/
def rowArr (X : Finset V) (v : V) : Option V :=
  if v ∈ Ul then colArr E w c1 vs v X else if X ∈ c.O then c.row X v
  else rowNew E w c1 Ul base v X

/-- The new least-slack edges between outer nodes. -/
def best3Arr (X : Finset V) : Option (V × V) :=
  if X ∈ c.O then
    foldOpt Ul (fun _ => True) (fun u => rowArr E w c c1 vs Ul base X u) (fun u a => (a, u))
      (fun p => c1.slk w p.1 p.2) (c.best3 X)
  else
    foldOpt vs (fun v => c1.top v ∈ c1.O ∧ c1.top v ≠ X) (fun v => rowArr E w c c1 vs Ul base X v)
      (fun v a => (a, v)) (fun p => c1.slk w p.1 p.2) none

/-- The state `c1` with the least-slack arrays of `c` updated for the new outer vertices `Ul`. -/
def addOuter : Conc V :=
  { c1 with
    best2 := fun v => argminL Ul (fun u => s(u, v) ∈ E) (fun u => c1.slk w u v) (c.best2 v)
    row := rowArr E w c c1 vs Ul base
    best3 := best3Arr E w c c1 vs Ul base }

/-- The operations charged for `addOuter` on `n` vertices with `u` new outer vertices: at most
eight operations (an edge test, a slack, a comparison, an array write) for each pair of a vertex
and a new outer vertex in each of the five passes (the vertex arrays, the columns of the new
vertices, the rows of the new nodes, and the node arrays of the old and of the at most `u` new
outer nodes), and `8 n` for the passes over the vertices. -/
def outerCost (n u : ℕ) : ℕ := 48 * n * (u + 1)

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
    rowNew E w c1 Ul base v X = argminL Ul (fun a => s(a, v) ∈ E ∧ c1.top a = X)
      (fun a => c1.slk w a v) (base v X) := by
  unfold rowNew argminL
  rw [foldl_update_apply]

/-- The new row array holds least-slack edges. -/
theorem rowArr_spec (hvs : ∀ v, v ∈ vs) (hx : c1.x = c.x)
    (H1 : ∀ v, c1.top v ∈ c1.O ↔ c.top v ∈ c.O ∨ v ∈ Ul)
    (H3 : ∀ X ∈ c.O, X ∈ c1.O → ∀ a, c1.top a = X ↔ c.top a = X)
    (H6 : ∀ X ∈ c1.O, X ∉ c.O → ∀ v, v ∉ Ul → c1.top v ∈ c1.O → c1.top v ≠ X →
      IsArg (base v X) (fun a => s(a, v) ∈ E ∧ c1.top a = X ∧ a ∉ Ul) fun a => c.slk w a v)
    (hS : SlackOK E w c) {X : Finset V} (hX : X ∈ c1.O) {v : V}
    (hv : c1.top v ∈ c1.O) (hvX : c1.top v ≠ X) :
    IsArg (rowArr E w c c1 vs Ul base X v) (fun a => s(a, v) ∈ E ∧ c1.top a = X)
      fun a => c1.slk w a v := by
  rw [Conc.slk_congr hx]
  unfold rowArr
  split_ifs with hU hXO
  · rw [colArr_apply, Conc.slk_congr hx]
    refine isArg_argminL_none _ _ fun a => ?_
    constructor
    · rintro ⟨he, ha⟩; exact ⟨hvs a, ⟨ha ▸ hX, he⟩, ha⟩
    · rintro ⟨-, ⟨-, he⟩, ha⟩; exact ⟨he, ha⟩
  · have hvO : c.top v ∈ c.O := ((H1 v).mp hv).resolve_right hU
    have hvX' : c.top v ≠ X := fun h => hvX ((H3 X hXO hX v).mpr h)
    exact (hS.row X hXO v hvO hvX').congr fun a => by rw [H3 X hXO hX a]
  · rw [rowNew_apply, Conc.slk_congr hx]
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
      fun a => c1.slk w a u := fun u _ hu => rowArr_spec hvs hx H1 H3 H6 hS hX hu.1 hu.2
  have hvX : ∀ v ∈ vs, c1.top v ∈ c1.O ∧ c1.top v ≠ X → IsArg
      (rowArr E w c c1 vs Ul base X v) (fun a => s(a, v) ∈ E ∧ c1.top a = X)
      fun a => c1.slk w a v := fun u _ hu => rowArr_spec hvs hx H1 H3 H6 hS hX hu.1 hu.2
  unfold best3Arr
  split_ifs with hXO
  · have hU' : ∀ u ∈ Ul, c1.top u ∈ c1.O ∧ c1.top u ≠ X := fun u hu =>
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
  · have h1 := isArg_foldOpt (P := fun _ => False) (o := none) (f := fun p => c1.slk w p.1 p.2)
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
  · exact rowArr_spec hvs hx H1 H3 H6 hS hX hv hvX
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

end Count

end Impl

end Blossom

end Edmonds
