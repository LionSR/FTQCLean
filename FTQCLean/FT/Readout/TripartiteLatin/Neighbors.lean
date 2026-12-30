/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Axes

/-!
# A shared timetable for pairs and triples

Each symbol involved in a panel reserves three windows indexed
by its neighbors. The neighbor determines a unique triangle.
The three choices of window allow the three rows there to act
in any specified order. The panels themselves use the sum of
a vertex index and a panel index, allowing shared vertices.
-/

open Finset Function Symp.Checks.TripartiteLatin
open Symp.Checks.PairedLatin (Piece Trio ends sides ends_eq board free outer)
open Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.TripartiteLatin

variable {H X D J R : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] [Fintype J] [Fintype R]
  {M : Pairs H X (Slots H X D ρ)} {n : ℕ}

variable (L : Layout M J R)

/-- The triangle serving a given edge may be anchored at
one of the axes or internal to the symbol register. -/
def serves (h k : Hub H X) (i : Site H X D J R ρ) : Prop :=
  (∃ b w, i = chord b w ∧ ends (h, k) = ends (M.x b w, M.y b w)) ∨
    ∃ r a, i = inside r ∧ ends (h, k) = ends (sides (L.extra r) a)

theorem serves_unique {h k : Hub H X} {i l : Site H X D J R ρ}
    (hi : serves L h k i) (hl : serves L h k l) : i = l := by
  rcases hi with ⟨b, w, rfl, he⟩ | ⟨r, a, rfl, he⟩ <;>
    rcases hl with ⟨c, v, rfl, hf⟩ | ⟨s, d, rfl, hf⟩
  · have hh : (b, w) = (c, v) := M.simple (he.symm.trans hf)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    rfl
  · exact (L.apart s d b w (hf.symm.trans he)).elim
  · exact (L.apart r a c v (he.symm.trans hf)).elim
  have hh : (r, a) = (s, d) := L.simple (he.symm.trans hf)
  rw [(Prod.mk.inj hh).1]

namespace Numbering

variable (N : Numbering H X D J n ρ)

def edgeTime (k : Hub H X) (a : Fin 3) :=
  n + 10 + ρ + Fintype.card (Hub H X) * a.val + N.key.num k

def panelTime (h : Hub H X) (j : J) :=
  n + 10 + ρ + 3 * Fintype.card (Hub H X) + N.key.num h + N.panel.num j

def viaEdge (z : Alphabet H X D ρ) (i : Site H X D J R ρ) (t : ℕ) : Prop :=
  ∃ h k : Hub H X, z = hub h ∧ serves L h k i ∧ ∃ a, t = N.edgeTime k a

def viaPanel (z : Alphabet H X D ρ) (i : Site H X D J R ρ) (t : ℕ) : Prop :=
  ∃ h : Hub H X, z = hub h ∧ ∃ j, i = .inr (some j) ∧ t = N.panelTime h j

omit [DecidableEq H] [DecidableEq X] [DecidableEq D] [Fintype R] in
theorem edgeTime_lt (h k : Hub H X) {a b : Fin 3} (hab : a < b) :
    N.edgeTime h a < N.edgeTime k b := by
  have := N.key.bound h
  have hh := Nat.mul_le_mul_left (Fintype.card (Hub H X)) (show a.val + 1 ≤ b.val from hab)
  rw [Nat.mul_succ] at hh
  unfold edgeTime
  omega

theorem edge_bounds {z : Alphabet H X D ρ} {i : Site H X D J R ρ} {t : ℕ}
    (hi : N.viaEdge L z i t) :
    n + 10 + ρ ≤ t ∧ t < n + 10 + ρ + 3 * Fintype.card (Hub H X) := by
  obtain ⟨_, k, _, _, a, rfl⟩ := hi
  have := N.key.bound k
  unfold edgeTime
  have hh := Nat.mul_le_mul_left (Fintype.card (Hub H X)) (show a.val + 1 ≤ 3 from a.isLt)
  rw [Nat.mul_succ, mul_comm _ 3] at hh
  omega

omit [Fintype R] in
theorem panel_bounds {z : Alphabet H X D ρ} {i : Site H X D J R ρ} {t : ℕ}
    (hi : N.viaPanel z i t) :
    n + 10 + ρ + 3 * Fintype.card (Hub H X) ≤ t ∧
      t < n + 10 + ρ + 4 * Fintype.card (Hub H X) + Fintype.card J := by
  obtain ⟨h, _, j, _, rfl⟩ := hi
  have := N.key.bound h
  have := N.panel.bound j
  unfold panelTime
  omega

theorem edge_exclusive {z : Alphabet H X D ρ} {i l : Site H X D J R ρ} {t : ℕ}
    (hi : N.viaEdge L z i t) (hl : N.viaEdge L z l t) : i = l := by
  obtain ⟨h, k, rfl, hi, a, rfl⟩ := hi
  obtain ⟨u, v, he, hl, b, ht⟩ := hl
  obtain rfl := hub.injective he
  have hk : k = v := by
    apply N.key.inj
    rcases lt_trichotomy a b with ha | ha | ha
    · exact ((N.edgeTime_lt k v ha).ne ht).elim
    · subst b
      exact Nat.add_left_cancel ht
    exact ((N.edgeTime_lt v k ha).ne ht.symm).elim
  subst v
  exact serves_unique L hi hl

omit [Fintype R] in
theorem panel_exclusive {z : Alphabet H X D ρ} {i l : Site H X D J R ρ} {t : ℕ}
    (hi : N.viaPanel z i t) (hl : N.viaPanel z l t) : i = l := by
  obtain ⟨h, rfl, j, rfl, rfl⟩ := hi
  obtain ⟨u, he, k, rfl, ht⟩ := hl
  obtain rfl := hub.injective he
  rw [N.panel.inj (show N.panel.num j = N.panel.num k from Nat.add_left_cancel ht)]

end Numbering

end PauliReadout.TripartiteLatin
