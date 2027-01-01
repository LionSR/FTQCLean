/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.SparseLayout

/-!
# Sites specified by three nonempty Pauli classes

The commutator at one site is the adjacency matrix of a complete
tripartite graph, valued in `F2`. The three single-error labels are
unions of pairs of classes. This interface will let a triangle
decomposition cancel commutators without losing separation.
-/

open Finset Function

namespace Symp.Checks

/-- The local Pauli types of the incident rows. -/
structure Classes (V : Type*) where
  a : Finset V
  b : Finset V
  c : Finset V
  ab : Disjoint a b
  ac : Disjoint a c
  bc : Disjoint b c
  ha : a.Nonempty
  hb : b.Nonempty
  hc : c.Nonempty

namespace Classes

variable {V W : Type*} (P : Classes V)

/-- Relabel all rows. -/
def map (e : V ↪ W) : Classes W :=
  ⟨P.a.map e, P.b.map e, P.c.map e, (disjoint_map _).mpr P.ab,
    (disjoint_map _).mpr P.ac,
    (disjoint_map _).mpr P.bc, P.ha.map, P.hb.map, P.hc.map⟩

variable [DecidableEq V]

def active := P.a ∪ P.b ∪ P.c

def mask : Fin 3 → Finset V := ![P.a ∪ P.c, P.b ∪ P.c, P.a ∪ P.b]

def neighbors (j : V) : Finset V :=
  if j ∈ P.a then P.b ∪ P.c else if j ∈ P.b then P.a ∪ P.c
  else if j ∈ P.c then P.a ∪ P.b else ∅

def X (j : V) : F2 := if j ∈ P.a ∨ j ∈ P.c then 1 else 0

def Z (j : V) : F2 := if j ∈ P.b ∨ j ∈ P.c then 1 else 0

def adj (j k : V) := P.X j * P.Z k + P.X k * P.Z j

theorem active_card : #P.active = #P.a + #P.b + #P.c := by
  rw [active, card_union_of_disjoint (disjoint_union_left.mpr ⟨P.ac, P.bc⟩),
    card_union_of_disjoint P.ab]

theorem active_map [DecidableEq W] (e : V ↪ W) :
    (P.map e).active = P.active.map e := by simp only [active, map, map_union]

omit [DecidableEq V] in
theorem which (j : V) :
    (j ∈ P.a ∧ j ∉ P.b ∧ j ∉ P.c) ∨ (j ∉ P.a ∧ j ∈ P.b ∧ j ∉ P.c) ∨
    (j ∉ P.a ∧ j ∉ P.b ∧ j ∈ P.c) ∨ (j ∉ P.a ∧ j ∉ P.b ∧ j ∉ P.c) := by
  classical
  by_cases ha : j ∈ P.a
  · exact .inl ⟨ha, disjoint_left.mp P.ab ha, disjoint_left.mp P.ac ha⟩
  by_cases hb : j ∈ P.b
  · exact .inr (.inl ⟨ha, hb, disjoint_left.mp P.bc hb⟩)
  by_cases hc : j ∈ P.c
  · exact .inr (.inr (.inl ⟨ha, hb, hc⟩))
  exact .inr (.inr (.inr ⟨ha, hb, hc⟩))

theorem adj_eq (j k : V) : P.adj j k = if k ∈ P.neighbors j then 1 else 0 := by
  rcases P.which j with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    rcases P.which k with ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩ <;>
    simp [adj, neighbors, X, Z, a, b, c, u, v, w, F2.add_self]

theorem adj_comm (j k : V) : P.adj j k = P.adj k j := add_comm _ _

theorem inside {j k : V} (h : P.adj j k ≠ 0) : j ∈ P.active ∧ k ∈ P.active ∧ j ≠ k := by
  have hi (x y : V) (hh : P.adj x y ≠ 0) : x ∈ P.active := by
    by_contra hn
    simp only [active, mem_union, not_or] at hn
    simp [adj, X, Z, hn] at hh
  refine ⟨hi _ _ h, hi _ _ (by rwa [adj_comm]), ?_⟩
  rintro rfl
  exact h (F2.add_self _)

theorem mask_subset (t : Fin 3) : P.mask t ⊆ P.active := by
  intro j hj
  fin_cases t <;> simp [mask, active] at hj ⊢ <;> tauto

theorem mask_inj : Injective P.mask := by
  obtain ⟨x, hx⟩ := P.ha
  obtain ⟨y, hy⟩ := P.hb
  have hx₁ := disjoint_left.mp P.ab hx
  have hx₂ := disjoint_left.mp P.ac hx
  have hy₁ := disjoint_left.mp P.ab.symm hy
  have hy₂ := disjoint_left.mp P.bc hy
  intro i j he
  have hx' := congrArg (x ∈ ·) he
  have hy' := congrArg (y ∈ ·) he
  fin_cases i <;> fin_cases j <;>
    simp [mask, hx, hy, hx₁, hx₂, hy₁, hy₂] at hx' hy' ⊢

theorem mask_size {m : ℕ} (ha : m ≤ #P.a) (hb : m ≤ #P.b) (hc : m ≤ #P.c)
    (t : Fin 3) : 2 * m ≤ #(P.mask t) := by
  fin_cases t <;> simp [mask, card_union_of_disjoint P.ab, card_union_of_disjoint P.ac,
    card_union_of_disjoint P.bc] <;> omega

theorem triple_mask (t : Fin 3) (j : V) :
    triple P.X P.Z t j ≠ 0 ↔ j ∈ P.mask t := by
  fin_cases t <;>
    rcases P.which j with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [mask, triple, X, Z, a, b, c, F2.add_self]

theorem adj_map [DecidableEq W] (e : V ↪ W) (x y : V) :
    (P.map e).adj (e x) (e y) = P.adj x y := by
  simp only [adj, X, Z, map, mem_map']

/-- Count directed edges, using both orders of each pair. -/
theorem count [Fintype V] :
    ∑ j, ∑ k, (if P.adj j k ≠ 0 then 1 else 0 : ℕ) =
      2 * (#P.a * #P.b + #P.a * #P.c + #P.b * #P.c) := by
  have he (j : V) :
      ∑ k, (if P.adj j k ≠ 0 then 1 else 0 : ℕ) =
        (if j ∈ P.a then #P.b + #P.c else 0) +
        (if j ∈ P.b then #P.a + #P.c else 0) +
        (if j ∈ P.c then #P.a + #P.b else 0) := by
    have ht (k : V) : P.adj j k ≠ 0 ↔ k ∈ P.neighbors j := by simp [adj_eq]
    simp only [ht, ← card_filter, filter_mem_eq_inter, univ_inter]
    rcases P.which j with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      simp [neighbors, a, b, c, card_union_of_disjoint P.ab, card_union_of_disjoint P.ac,
        card_union_of_disjoint P.bc]
  simp only [he, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, smul_eq_mul]
  ring

end Classes
end Symp.Checks
