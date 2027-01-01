/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Positions
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Singletons
import Mathlib.Tactic.Ring

/-!
# Sparse sites for the tripartite construction

Write `s` for the number of stars and `x` for the number of
extra endpoints on each side. With `w = s + x` and board width
`b = 2w + s`, there are `3w + s` doubles and `b² + w + s + 2ρb`
triangles. The full register has `3b + 2ρ + 1` checks.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin
open BipartiteEdgeColoring

abbrev Row (H X D : Type*) (ρ : ℕ) := (Bool × Index H X D) ⊕ Alphabet H X D ρ

abbrev Twin (H X D : Type*) := Double (Outer H X D) (H ⊕ D)

abbrev Face (H X D : Type*) (ρ : ℕ) [Fintype H] [Fintype X] [Fintype D]
    [DecidableEq H] [DecidableEq X] [DecidableEq D] :=
  ↥(board (Outer H X D) (H ⊕ D)) ⊕ Bool × ((H ⊕ D) ⊕ Slots H X D ρ)

/-- The required crossings at the common site, stars and panels. -/
abbrev Ledger (H X D : Type*) (ρ : ℕ) :=
  (Index H X D × Index H X D) ⊕ ((Bool × Index H X D) × Alphabet H X D ρ) ⊕
    (Bool × (H ⊕ D)) ⊕ Bool × Slots H X D ρ

variable {H X D : Type*} {ρ : ℕ}

def line (b : Bool) (i : Index H X D) : Row H X D ρ := .inl (b, i)

def symbol (z : Alphabet H X D ρ) : Row H X D ρ := .inr z

/-- Panel vertices viewed as rows. -/
def anchor : Hub H X ↪ Row H X D ρ := hub.trans .inr

variable [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] {M : Pairs H X (Slots H X D ρ)}

namespace Filling

variable (F : Filling M)

def doubles : Twin H X D → Row H X D ρ × Row H X D ρ
  | .inl (.inl y) => (line false (PairedLatin.inner y), line true (PairedLatin.inner y))
  | .inl (.inr p) => (line false (patch p), line true (patch p))
  | .inr (false, .inl p) => (line false (first p), symbol (back p))
  | .inr (true, .inl p) => (line true (first (F.τ p)), symbol (front p))
  | .inr (b, .inr x) => (line b (outer (.inr x)), anchor (.inr (b, x)))

def stars (p : H ⊕ D) : Trio (Row H X D ρ) :=
  (symbol (pivot p), symbol (front p), symbol (back (F.mate p)))

noncomputable def triangles : Face H X D ρ → Trio (Row H X D ρ)
  | .inl e => (line false e.val.1, line true e.val.2, symbol (F.value e))
  | .inr (false, .inl p) => (line false (middle p), symbol (pivot p), symbol (front p))
  | .inr (true, .inl p) =>
    (line true (middle (F.shift p)), symbol (pivot p), symbol (back (F.mate p)))
  | .inr (b, .inr w) => (line b (F.plan.position b w), anchor (M.x b w), anchor (M.y b w))

def required : Ledger H X D ρ → Row H X D ρ × Row H X D ρ
  | .inl (i, j) => (line false i, line true j)
  | .inr (.inl ((b, i), z)) => (line b i, symbol z)
  | .inr (.inr (.inl (b, p))) => ray (F.stars p) b
  | .inr (.inr (.inr (b, w))) => (anchor (M.x b w), anchor (M.y b w))

end Filling

section Counts

omit [DecidableEq H] [DecidableEq X] [DecidableEq D] in
theorem twin_count : Fintype.card (Twin H X D) =
    3 * Fintype.card (Outer H X D) + Fintype.card (H ⊕ D) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

theorem face_count : Fintype.card (Face H X D ρ) =
    Fintype.card (Index H X D) ^ 2 + Fintype.card (Outer H X D) + Fintype.card (H ⊕ D) +
      2 * ρ * Fintype.card (Index H X D) := by
  have hh := sum_congr (s₁ := univ) rfl
    (fun i _ => board_row (P := Outer H X D) (W := H ⊕ D) i)
  rw [sum_add_distrib, sum_degL, Fintype.sum_sum_type, Fintype.sum_sum_type] at hh
  simp only [free, Bool.false_eq_true, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul,
    Nat.cast_id, mul_one, mul_zero, zero_add, ← sq] at hh
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_sum (α := H ⊕ D) (β := Slots H X D ρ), Fintype.card_sum (α := Outer H X D)
      (β := Fin ρ × Index H X D), Fintype.card_prod, Fintype.card_fin, mul_assoc 2]
  rw [Fintype.card_sum (α := Outer H X D) (β := H ⊕ D)] at hh
  unfold Index
  omega

omit [DecidableEq H] [DecidableEq X] [DecidableEq D] in
theorem row_count : Fintype.card (Row H X D ρ) =
    3 * Fintype.card (Index H X D) + 2 * ρ + 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, alphabet_count]
  omega

theorem ledger_count : Fintype.card (Ledger H X D ρ) =
    Fintype.card (Twin H X D ⊕ Face H X D ρ × Fin 3) := by
  conv_rhs => rw [Fintype.card_sum, twin_count, Fintype.card_prod, face_count, Fintype.card_fin]
  simp only [Ledger, Slots, Index, Track, Alphabet, Special, Hub, Outer, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

end Counts

end Symp.Checks.TripartiteLatin
