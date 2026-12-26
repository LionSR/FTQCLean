/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import FTQCLean.FT.Generic.KitPlane

/-!
# The layout of a block on a square grid (Section 15.2.2)

A block with `m` qubits, ancillas of its gadgets included, fills a rectangle of `2 m × 2` sites of
the square grid. The qubit `i` is at the site `(2 i, 0)`; the other sites of the cell
`{2 i, 2 i + 1} × {0, 1}` hold three ancillas for routing. The upper row of ancillas connects the
cells of a block and of two blocks side by side; the ancilla at `(2 i + 1, 0)` connects a block with
the block below it. So any two qubits of a connected set of blocks are joined by a path of ancillas.

## Main definitions

* `KitPlane.cellSite`: the sites of a block.
* `KitPlane.wireSite`: the sites of several blocks.

## Main statements

* `KitPlane.exists_path`: two qubits of a connected set of blocks are joined by a path of ancillas.
* `KitPlane.exists_dirPos`: two neighbours have the relative positions of a direction.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2, Figure 15.2.
-/

namespace HilbertMB

open HilbertStrip

namespace KitPlane

open Kit Geometry

/-! ### Neighbours -/

/-- Neighbours are neighbours in both orders. -/
theorem gridAdj_comm {u v : ℕ × ℕ} (h : GridAdj u v) : GridAdj v u := by
  simp only [GridAdj] at h ⊢
  omega

/-- **Two neighbours have the relative positions of a direction.** -/
theorem exists_dirPos {u v : ℕ × ℕ} (h : GridAdj u v) :
    ∃ (d : Fin 4) (o : ℕ × ℕ), u = o + dirPos d 0 ∧ v = o + dirPos d 1 := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  simp only [GridAdj] at h
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact ⟨2, (x, y), rfl, rfl⟩
  · exact ⟨3, (x, y'), rfl, rfl⟩
  · exact ⟨0, (x, y), rfl, rfl⟩
  · exact ⟨1, (x', y), rfl, rfl⟩

/-! ### The sites of a block -/

section Sites

variable {V : Type} {m : ℕ} (e : V ≃ Fin m)

/-- **The sites of a block**: the qubit number `i` is at `(2 i, 0)` and its three ancillas are at
`(2 i + 1, 0)`, `(2 i, 1)` and `(2 i + 1, 1)`. -/
def cellSite : V ⊕ V × Fin 3 → ℕ × ℕ
  | .inl v => (2 * (e v).val, 0)
  | .inr (v, 0) => (2 * (e v).val + 1, 0)
  | .inr (v, 1) => (2 * (e v).val, 1)
  | .inr (v, 2) => (2 * (e v).val + 1, 1)

/-- The qubits of a block are at different sites. -/
theorem cellSite_injective : Function.Injective (cellSite e) := by
  have key : ∀ {v v' : V}, (e v).val = (e v').val → v = v' := fun h => e.injective (Fin.ext h)
  rintro (v | ⟨v, j⟩) (v' | ⟨v', j'⟩) h
  · simp only [cellSite, Prod.mk.injEq] at h
    rw [key (by omega : (e v).val = (e v').val)]
  · fin_cases j' <;> simp only [cellSite, Prod.mk.injEq] at h <;> omega
  · fin_cases j <;> simp only [cellSite, Prod.mk.injEq] at h <;> omega
  · fin_cases j <;> fin_cases j' <;> simp only [cellSite, Prod.mk.injEq] at h <;>
      first
        | omega
        | rw [key (by omega : (e v).val = (e v').val)]

/-- A block is in a rectangle of `2 m × 2` sites. -/
theorem cellSite_lt (w : V ⊕ V × Fin 3) : (cellSite e w).1 < 2 * m ∧ (cellSite e w).2 < 2 := by
  rcases w with v | ⟨v, j⟩
  · have := (e v).isLt
    simp only [cellSite]
    omega
  · have := (e v).isLt
    fin_cases j <;> simp only [cellSite] <;> omega

variable {B : Type} (bs : B → ℕ × ℕ)

/-- **The sites of several blocks** at the positions `bs` of the grid of blocks. -/
def wireSite (x : B × (V ⊕ V × Fin 3)) : ℕ × ℕ := blockSite (2 * m) 2 (bs x.1) (cellSite e x.2)

/-! ### Paths of ancillas -/

/-- The graph of the ancillas of several blocks: two ancillas are joined if they are neighbours. -/
def ancGraph : SimpleGraph (B × V × Fin 3) where
  Adj x y := GridAdj (wireSite e bs (x.1, .inr x.2)) (wireSite e bs (y.1, .inr y.2))
  symm := ⟨fun _ _ => gridAdj_comm⟩
  loopless := ⟨fun x h => by
    simp only [GridAdj] at h
    omega⟩

variable {e bs}

/-- The ancillas of a cell are connected. -/
theorem reachable_cell (b : B) (v : V) (j : Fin 3) :
    (ancGraph e bs).Reachable (b, v, 2) (b, v, j) := by
  have h0 : (ancGraph e bs).Adj (b, v, 2) (b, v, 0) := .inl ⟨rfl, .inr rfl⟩
  have h1 : (ancGraph e bs).Adj (b, v, 2) (b, v, 1) := .inr ⟨rfl, .inr rfl⟩
  match j with
  | 0 => exact h0.reachable
  | 1 => exact h1.reachable
  | 2 => exact .refl _

/-- The ancillas of a block are connected. -/
theorem reachable_block (b : B) (v v' : V) :
    (ancGraph e bs).Reachable (b, v, 2) (b, v', 2) := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt (e v).isLt
  have key : ∀ k (hk : k < m),
      (ancGraph e bs).Reachable (b, e.symm ⟨0, hm⟩, 2) (b, e.symm ⟨k, hk⟩, 2) := by
    intro k
    induction k with
    | zero => exact fun _ => .refl _
    | succ k ih =>
      intro hk
      have h1 : (ancGraph e bs).Adj (b, e.symm ⟨k, by omega⟩, 2) (b, e.symm ⟨k + 1, hk⟩, 1) := by
        refine .inr ⟨rfl, .inl ?_⟩
        change 2 * m * (bs b).1 + (2 * (e (e.symm ⟨k, _⟩)).val + 1) + 1 =
          2 * m * (bs b).1 + 2 * (e (e.symm ⟨k + 1, hk⟩)).val
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change 2 * m * (bs b).1 + (2 * k + 1) + 1 = 2 * m * (bs b).1 + 2 * (k + 1)
        omega
      exact ((ih (by omega)).trans h1.reachable).trans (reachable_cell b _ 1).symm
  have h : ∀ v : V, (ancGraph e bs).Reachable (b, e.symm ⟨0, hm⟩, 2) (b, v, 2) := fun v => by
    have := key (e v).val (e v).isLt
    rwa [Fin.eta, Equiv.symm_apply_apply] at this
  exact (h v).symm.trans (h v')

/-- The ancillas of two neighbouring blocks are connected. -/
theorem reachable_adj [Nonempty V] {b b' : B} (h : GridAdj (bs b) (bs b')) (v v' : V) :
    (ancGraph e bs).Reachable (b, v, 2) (b', v', 2) := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt (e v).isLt
  have hmul : ∀ x, 2 * m * (x + 1) = 2 * m * x + 2 * m := fun x => by ring
  -- a block and the block to its right
  have h1 : ∀ {b b' : B}, (bs b).1 + 1 = (bs b').1 → (bs b).2 = (bs b').2 →
      (ancGraph e bs).Reachable (b, v, 2) (b', v, 2) := fun {b b'} hx hy => by
    have h3 : (ancGraph e bs).Adj (b, e.symm ⟨m - 1, by omega⟩, 2) (b', e.symm ⟨0, hm⟩, 1) := by
      refine .inr ⟨congrArg (2 * · + 1) hy, .inl ?_⟩
      change 2 * m * (bs b).1 + (2 * (e (e.symm ⟨m - 1, _⟩)).val + 1) + 1 =
        2 * m * (bs b').1 + 2 * (e (e.symm ⟨0, hm⟩)).val
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hx, hmul]
      change 2 * m * (bs b).1 + (2 * (m - 1) + 1) + 1 = 2 * m * (bs b).1 + 2 * m + 2 * 0
      omega
    exact ((reachable_block b v _).trans h3.reachable).trans
      ((reachable_cell b' _ 1).symm.trans (reachable_block b' _ v))
  -- a block and the block above it
  have h2 : ∀ {b b' : B}, (bs b).2 + 1 = (bs b').2 → (bs b).1 = (bs b').1 →
      (ancGraph e bs).Reachable (b, v, 2) (b', v, 2) := fun {b b'} hy hx => by
    have h3 : (ancGraph e bs).Adj (b, v, 2) (b', v, 0) :=
      .inl ⟨congrArg (2 * m * · + (2 * (e v).val + 1)) hx, .inl (congrArg (2 * ·) hy)⟩
    exact h3.reachable.trans (reachable_cell b' v 0).symm
  refine .trans ?_ (reachable_block b' v v')
  rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
  · exact h2 h' h
  · exact (h2 h' h.symm).symm
  · exact h1 h' h
  · exact (h1 h' h.symm).symm

/-- **The ancillas of a connected set of blocks are connected.** -/
theorem reachable_anc [Nonempty V]
    (hconn : ∀ b b', Relation.ReflTransGen (fun b b' => GridAdj (bs b) (bs b')) b b')
    (x y : B × V × Fin 3) : (ancGraph e bs).Reachable x y := by
  obtain ⟨b, v, j⟩ := x
  obtain ⟨b', v', j'⟩ := y
  have h : (ancGraph e bs).Reachable (b, v, 2) (b', v, 2) := by
    induction hconn b b' with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans (reachable_adj h v v)
  exact ((reachable_cell b v j).symm.trans h).trans
    ((reachable_block b' v v').trans (reachable_cell b' v' j'))

/-- The sites of a walk between two qubits next to its ends. -/
theorem isChain_walk {x y : B × V × Fin 3} (p : (ancGraph e bs).Walk x y)
    {d : B × (V ⊕ V × Fin 3)} (hd : GridAdj (wireSite e bs (y.1, .inr y.2)) (wireSite e bs d)) :
    List.IsChain (fun u v => GridAdj (wireSite e bs u) (wireSite e bs v))
      ((p.support.map fun z => (z.1, .inr z.2)) ++ [d]) := by
  induction p with
  | nil => exact .cons_cons hd (.singleton _)
  | cons h p ih =>
    have h1 := ih hd
    rw [SimpleGraph.Walk.support_cons, List.map_cons, List.cons_append]
    rw [← p.cons_tail_support, List.map_cons, List.cons_append] at h1 ⊢
    exact .cons_cons h h1

/-- **Two qubits of a connected set of blocks are joined by a path of ancillas** (Gottesman,
Section 15.2.2). -/
theorem exists_path [Nonempty V]
    (hconn : ∀ b b', Relation.ReflTransGen (fun b b' => GridAdj (bs b) (bs b')) b b')
    (x y : B × V) : ∃ l : List (B × (V ⊕ V × Fin 3)), l.Nodup ∧ (∀ z ∈ l, ∃ a, z.2 = .inr a) ∧
      ((y.1, Sum.inl y.2) :: l ++ [(x.1, Sum.inl x.2)]).IsChain
        fun u v => GridAdj (wireSite e bs u) (wireSite e bs v) := by
  classical
  obtain ⟨p, hp⟩ := (reachable_anc hconn (y.1, y.2, 1) (x.1, x.2, 1)).exists_isPath
  have hd : ∀ x : B × V, GridAdj (wireSite e bs (x.1, .inr (x.2, 1)))
      (wireSite e bs (x.1, .inl x.2)) := fun _ => .inl ⟨rfl, .inr rfl⟩
  refine ⟨p.support.map fun z => (z.1, .inr z.2), hp.support_nodup.map fun a b h => ?_,
    fun z hz => ?_, ?_⟩
  · exact Prod.ext (Prod.ext_iff.1 h).1 (Sum.inr.inj (Prod.ext_iff.1 h).2)
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    exact ⟨_, rfl⟩
  · have h := isChain_walk p (hd x)
    rw [← p.cons_tail_support, List.map_cons, List.cons_append] at h
    rw [← p.cons_tail_support, List.map_cons, List.cons_append, List.cons_append]
    exact .cons_cons (gridAdj_comm (hd y)) h

end Sites

end KitPlane

end HilbertMB
