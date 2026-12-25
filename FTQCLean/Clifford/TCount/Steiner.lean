/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.CycleObstruction

/-!
# Steiner triple systems of orders 7 and 9 miss the sharing floor

The patterns left open by `TCount.not_liftable_of_not_isAcyclic` are those whose triangles of
blocks are all fully crossed; Steiner triple systems are the extreme case (every pair of qubits
lies in a block). For the two smallest, the Fano plane `STS(7)` and the affine plane
`AG(2,3) = STS(9)`, an explicit certificate shows that the quartic lifting system has no
solution: 8 (respectively 12) of its equations sum to `0 = 1`. The certificates were found by
Gaussian elimination over `𝔽₂` and minimized by computer; here each equation is derived from
the lifting system and the sum is checked by `linear_combination`.

* `TCount.fano_not_liftable`, `TCount.Circuit.fano_tCount_ge`: `CCZ` on the 7 lines of the Fano
  plane needs at least `17` `T` gates in Hadamard-free circuits with clean ancillas (the floor
  is `15`; a computer search, not formalized, gives the exact value `19`).
* `TCount.ag33_not_liftable`, `TCount.Circuit.ag33_tCount_ge`: `CCZ` on the 12 lines of
  `AG(2,3)` needs at least `21`.

No uniform certificate for all Steiner triple systems, or for fully crossed triangles in
general, was found.
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D] {blocks : Finset (Finset D)}
  {α : D → D → D → ZMod 2}

/-- The lifting form with a repeated first pair. -/
lemma liftForm_diag_left (hdiag : ∀ a, α a a = Pi.single a 1) (a c g : D) :
    liftForm (cubicForm (blockForm blocks)) α a a c g = cubicForm (blockForm blocks) a c g := by
  rw [liftForm, hdiag, Fintype.sum_eq_single a (fun x hx => by simp [hx]), Pi.single_eq_same,
    one_mul, Fintype.sum_eq_zero _ (fun x => by simp [cubicForm]), add_zero]

/-- The lifting form with a repeated second pair. -/
lemma liftForm_diag_right (hdiag : ∀ a, α a a = Pi.single a 1) (a b c : D) :
    liftForm (cubicForm (blockForm blocks)) α a b c c = cubicForm (blockForm blocks) a b c := by
  rw [liftForm, Fintype.sum_eq_zero _ (fun x => by simp [cubicForm]), zero_add, hdiag,
    Fintype.sum_eq_single c (fun x hx => by simp [hx]), Pi.single_eq_same, mul_one]

/-- The lifting form when both pairs lie in blocks. -/
lemma liftForm_mem (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (a b c g e0 f0 : D)
    (h : ({e0, c, g} : Finset D) ∈ blocks ∧ e0 ≠ c ∧ e0 ≠ g ∧ c ≠ g ∧
      ({f0, a, b} : Finset D) ∈ blocks ∧ f0 ≠ a ∧ f0 ≠ b ∧ a ≠ b) :
    liftForm (cubicForm (blockForm blocks)) α a b c g = α a b e0 + α c g f0 := by
  obtain ⟨he, h1, h2, h3, hf, h4, h5, h6⟩ := h
  rw [liftForm, sum_cubicForm_of_mem hlin he h1 h2 h3, sum_cubicForm_left_of_mem hlin hf h4 h5 h6]

/-- The Fano plane `STS(7)`. -/
def fano : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- The affine plane `AG(2,3) = STS(9)`, points `3x + y`. -/
def ag33 : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {0, 3, 6}, {0, 4, 8}, {0, 5, 7}, {1, 3, 8}, {1, 4, 7}, {1, 5, 6}, {2, 3, 7},
    {2, 4, 6}, {2, 5, 8}, {3, 4, 5}, {6, 7, 8}}

set_option maxRecDepth 100000 in
lemma fano_linear : ∀ B ∈ fano, ∀ B' ∈ fano, B ≠ B' → (B ∩ B').card ≤ 1 := by decide

set_option maxRecDepth 100000 in
lemma ag33_linear : ∀ B ∈ ag33, ∀ B' ∈ ag33, B ≠ B' → (B ∩ B').card ≤ 1 := by decide

set_option maxRecDepth 100000 in
/-- **The Fano plane obstructs the quartic lifting system** (new). -/
theorem fano_not_liftable : ¬ QuarticLiftable (cubicForm (blockForm fano)) := by
  rintro ⟨α, hdiag, hα, hsym⟩
  have L : LiftData fano α := ⟨hdiag, hα, hsym⟩
  have hlin := fano_linear
  have E0 := L.sym 0 2 6 6
  rw [liftForm_diag_right hdiag 0 2 6,
    show cubicForm (blockForm fano) 0 2 6 = 0 by decide,
    liftForm_mem hlin 0 6 2 6 3 5 (by decide)] at E0
  have E1 := L.sym 0 1 5 6
  rw [liftForm_mem hlin 0 1 5 6 0 2 (by decide),
    liftForm_mem hlin 0 5 1 6 4 6 (by decide)] at E1
  have E2 := L.sym 1 1 3 5
  rw [liftForm_diag_left hdiag 1 3 5,
    show cubicForm (blockForm fano) 1 3 5 = 1 by decide,
    liftForm_mem hlin 1 3 1 5 3 5 (by decide)] at E2
  have E3 := L.p13 0 1 5 6
  rw [liftForm_mem hlin 0 1 5 6 0 2 (by decide),
    liftForm_mem hlin 0 6 1 5 3 5 (by decide)] at E3
  have E4 := L.sym 0 0 3 5
  rw [liftForm_diag_left hdiag 0 3 5,
    show cubicForm (blockForm fano) 0 3 5 = 0 by decide,
    liftForm_mem hlin 0 3 0 5 6 4 (by decide)] at E4
  have E5 := L.sym 0 2 3 3
  rw [liftForm_diag_right hdiag 0 2 3,
    show cubicForm (blockForm fano) 0 2 3 = 0 by decide,
    liftForm_mem hlin 0 3 2 3 6 4 (by decide)] at E5
  have E6 := L.p13 1 2 3 6
  rw [liftForm_mem hlin 1 2 3 6 2 0 (by decide),
    liftForm_mem hlin 1 6 2 3 6 4 (by decide)] at E6
  have E7 := L.sym 1 2 3 6
  rw [liftForm_mem hlin 1 2 3 6 2 0 (by decide),
    liftForm_mem hlin 1 3 2 6 3 5 (by decide)] at E7
  exact one_ne_zero (by
    linear_combination (norm := (ring_nf; reduce_mod_char))
      E0 + E1 + E2 + E3 + E4 + E5 + E6 + E7 :
    (1 : ZMod 2) = 0)

set_option maxRecDepth 100000 in
/-- **`AG(2,3)` obstructs the quartic lifting system** (new). -/
theorem ag33_not_liftable : ¬ QuarticLiftable (cubicForm (blockForm ag33)) := by
  rintro ⟨α, hdiag, hα, hsym⟩
  have L : LiftData ag33 α := ⟨hdiag, hα, hsym⟩
  have hlin := ag33_linear
  have E0 := L.sym 0 0 4 6
  rw [liftForm_diag_left hdiag 0 4 6,
    show cubicForm (blockForm ag33) 0 4 6 = 0 by decide,
    liftForm_mem hlin 0 4 0 6 3 8 (by decide)] at E0
  have E1 := L.sym 1 1 3 8
  rw [liftForm_diag_left hdiag 1 3 8,
    show cubicForm (blockForm ag33) 1 3 8 = 1 by decide,
    liftForm_mem hlin 1 3 1 8 3 8 (by decide)] at E1
  have E2 := L.p13 0 1 5 7
  rw [liftForm_mem hlin 0 1 5 7 0 2 (by decide),
    liftForm_mem hlin 0 7 1 5 6 5 (by decide)] at E2
  have E3 := L.sym 0 1 4 8
  rw [liftForm_mem hlin 0 1 4 8 0 2 (by decide),
    liftForm_mem hlin 0 4 1 8 3 8 (by decide)] at E3
  have E4 := L.sym 1 1 4 7
  rw [liftForm_diag_left hdiag 1 4 7,
    show cubicForm (blockForm ag33) 1 4 7 = 1 by decide,
    liftForm_mem hlin 1 4 1 7 4 7 (by decide)] at E4
  have E5 := L.sym 0 0 5 8
  rw [liftForm_diag_left hdiag 0 5 8,
    show cubicForm (blockForm ag33) 0 5 8 = 0 by decide,
    liftForm_mem hlin 0 5 0 8 4 7 (by decide)] at E5
  have E6 := L.sym 0 1 3 6
  rw [liftForm_mem hlin 0 1 3 6 0 2 (by decide),
    liftForm_mem hlin 0 3 1 6 5 6 (by decide)] at E6
  have E7 := L.sym 0 1 5 7
  rw [liftForm_mem hlin 0 1 5 7 0 2 (by decide),
    liftForm_mem hlin 0 5 1 7 4 7 (by decide)] at E7
  have E8 := L.p13 0 1 3 6
  rw [liftForm_mem hlin 0 1 3 6 0 2 (by decide),
    liftForm_mem hlin 0 6 1 3 8 3 (by decide)] at E8
  have E9 := L.sym 0 0 3 7
  rw [liftForm_diag_left hdiag 0 3 7,
    show cubicForm (blockForm ag33) 0 3 7 = 0 by decide,
    liftForm_mem hlin 0 3 0 7 5 6 (by decide)] at E9
  have E10 := L.sym 1 1 5 6
  rw [liftForm_diag_left hdiag 1 5 6,
    show cubicForm (blockForm ag33) 1 5 6 = 1 by decide,
    liftForm_mem hlin 1 5 1 6 5 6 (by decide)] at E10
  have E11 := L.p13 0 1 4 8
  rw [liftForm_mem hlin 0 1 4 8 0 2 (by decide),
    liftForm_mem hlin 0 8 1 4 7 4 (by decide)] at E11
  exact one_ne_zero (by
    linear_combination (norm := (ring_nf; reduce_mod_char))
      E0 + E1 + E2 + E3 + E4 + E5 + E6 + E7 + E8 + E9 + E10 + E11 :
    (1 : ZMod 2) = 0)

namespace Circuit

variable {A : Type*} [DecidableEq A]

set_option maxRecDepth 100000 in
/-- **`CCZ` on the lines of the Fano plane needs at least `17` `T` gates** in Hadamard-free
`{CNOT, X, T}` circuits with clean ancillas, exact implementation (new; the sharing floor of
arXiv:2610.01024v3 gives `15`). -/
theorem fano_tCount_ge {C : List (Gate (Fin 7 ⊕ A))} (hC : Implements C (cczPhase fano)) :
    17 ≤ tCount C := by
  have h3 : ∀ B ∈ fano, B.card = 3 := by decide
  have hcov : ∀ p : Fin 7, ∃ B ∈ fano, p ∈ B := by decide
  have := tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3)
    (nondegenerate_of_linear h3 fano_linear hcov) fano_not_liftable
  simpa using this

set_option maxRecDepth 100000 in
/-- **`CCZ` on the lines of `AG(2,3)` needs at least `21` `T` gates** in the same model (new;
the floor gives `19`). -/
theorem ag33_tCount_ge {C : List (Gate (Fin 9 ⊕ A))} (hC : Implements C (cczPhase ag33)) :
    21 ≤ tCount C := by
  have h3 : ∀ B ∈ ag33, B.card = 3 := by decide
  have hcov : ∀ p : Fin 9, ∃ B ∈ ag33, p ∈ B := by decide
  have := tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3)
    (nondegenerate_of_linear h3 ag33_linear hcov) ag33_not_liftable
  simpa using this

end Circuit

end TCount
