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

Every pair of qubits that the certificates evaluate lies in a block of the configuration, so the
same certificates work in any linear pattern that contains the configuration.

* `TCount.not_liftable_of_fano`, `TCount.not_liftable_of_ag33`: a linear pattern containing a
  Fano (resp. `AG(2,3)`) configuration has no solution of the lifting system.
* `TCount.Circuit.tCount_ge_of_fano_or_ag33`: such a pattern needs `≥ 2n + 3` `T` gates.
* `TCount.Circuit.fano_tCount_ge`: `CCZ` on the 7 lines of the Fano plane needs at least `17`
  (the floor is `15`; a computer search, not formalized, gives the exact value `19`).
* `TCount.Circuit.ag33_tCount_ge`: `CCZ` on the 12 lines of `AG(2,3)` needs at least `21`.

This covers, for example, every Steiner triple system with a Fano or `AG(2,3)` subsystem (the
projective spaces `PG(m,2)` and affine spaces `AG(m,3)`).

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

omit [Fintype D] in
lemma cubicForm_eq_one_of_mem {a b c : D} (h : ({a, b, c} : Finset D) ∈ blocks) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : cubicForm (blockForm blocks) a b c = 1 := by
  simp [cubicForm, blockForm, hab, hac, hbc, h]

set_option maxRecDepth 100000 in
/-- **A Fano configuration obstructs the quartic lifting system** (new). If a linear pattern
contains the seven blocks of a Fano plane on seven of its qubits (`p` injective), the lifting
system has no solution. -/
theorem not_liftable_of_fano (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (p : Fin 7 → D) (hp : Function.Injective p) (hK : ∀ B ∈ fano, B.image p ∈ blocks) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  rintro ⟨α, hdiag, hα, hsym⟩
  have L : LiftData blocks α := ⟨hdiag, hα, hsym⟩
  have M : ∀ x y z : Fin 7, ({x, y, z} : Finset (Fin 7)) ∈ fano →
      ({p x, p y, p z} : Finset D) ∈ blocks := fun x y z h => by
    simpa [Finset.image_insert, Finset.image_singleton] using hK _ h
  have E0 := L.sym (p 0) (p 2) (p 6) (p 6)
  rw [liftForm_diag_right hdiag (p 0) (p 2) (p 6),
    cubicForm_eq_zero_of_mem hlin (M 2 6 3 (by decide))
      (hp.ne (by decide : (2 : Fin 7) ≠ 6)) (hp.ne (by decide : (0 : Fin 7) ≠ 2))
      (hp.ne (by decide : (0 : Fin 7) ≠ 6)) (hp.ne (by decide : (0 : Fin 7) ≠ 3)),
    liftForm_mem hlin (p 0) (p 6) (p 2) (p 6) (p 3) (p 5)
      ⟨M 3 2 6 (by decide), hp.ne (by decide : (3 : Fin 7) ≠ 2),
        hp.ne (by decide : (3 : Fin 7) ≠ 6), hp.ne (by decide : (2 : Fin 7) ≠ 6),
        M 5 0 6 (by decide), hp.ne (by decide : (5 : Fin 7) ≠ 0),
        hp.ne (by decide : (5 : Fin 7) ≠ 6), hp.ne (by decide : (0 : Fin 7) ≠ 6)⟩] at E0
  have E1 := L.sym (p 0) (p 1) (p 5) (p 6)
  rw [liftForm_mem hlin (p 0) (p 1) (p 5) (p 6) (p 0) (p 2)
      ⟨M 0 5 6 (by decide), hp.ne (by decide : (0 : Fin 7) ≠ 5),
        hp.ne (by decide : (0 : Fin 7) ≠ 6), hp.ne (by decide : (5 : Fin 7) ≠ 6),
        M 2 0 1 (by decide), hp.ne (by decide : (2 : Fin 7) ≠ 0),
        hp.ne (by decide : (2 : Fin 7) ≠ 1), hp.ne (by decide : (0 : Fin 7) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 5) (p 1) (p 6) (p 4) (p 6)
      ⟨M 4 1 6 (by decide), hp.ne (by decide : (4 : Fin 7) ≠ 1),
        hp.ne (by decide : (4 : Fin 7) ≠ 6), hp.ne (by decide : (1 : Fin 7) ≠ 6),
        M 6 0 5 (by decide), hp.ne (by decide : (6 : Fin 7) ≠ 0),
        hp.ne (by decide : (6 : Fin 7) ≠ 5), hp.ne (by decide : (0 : Fin 7) ≠ 5)⟩] at E1
  have E2 := L.sym (p 1) (p 1) (p 3) (p 5)
  rw [liftForm_diag_left hdiag (p 1) (p 3) (p 5),
    cubicForm_eq_one_of_mem (M 1 3 5 (by decide))
      (hp.ne (by decide : (1 : Fin 7) ≠ 3)) (hp.ne (by decide : (1 : Fin 7) ≠ 5))
      (hp.ne (by decide : (3 : Fin 7) ≠ 5)),
    liftForm_mem hlin (p 1) (p 3) (p 1) (p 5) (p 3) (p 5)
      ⟨M 3 1 5 (by decide), hp.ne (by decide : (3 : Fin 7) ≠ 1),
        hp.ne (by decide : (3 : Fin 7) ≠ 5), hp.ne (by decide : (1 : Fin 7) ≠ 5),
        M 5 1 3 (by decide), hp.ne (by decide : (5 : Fin 7) ≠ 1),
        hp.ne (by decide : (5 : Fin 7) ≠ 3), hp.ne (by decide : (1 : Fin 7) ≠ 3)⟩] at E2
  have E3 := L.p13 (p 0) (p 1) (p 5) (p 6)
  rw [liftForm_mem hlin (p 0) (p 1) (p 5) (p 6) (p 0) (p 2)
      ⟨M 0 5 6 (by decide), hp.ne (by decide : (0 : Fin 7) ≠ 5),
        hp.ne (by decide : (0 : Fin 7) ≠ 6), hp.ne (by decide : (5 : Fin 7) ≠ 6),
        M 2 0 1 (by decide), hp.ne (by decide : (2 : Fin 7) ≠ 0),
        hp.ne (by decide : (2 : Fin 7) ≠ 1), hp.ne (by decide : (0 : Fin 7) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 6) (p 1) (p 5) (p 3) (p 5)
      ⟨M 3 1 5 (by decide), hp.ne (by decide : (3 : Fin 7) ≠ 1),
        hp.ne (by decide : (3 : Fin 7) ≠ 5), hp.ne (by decide : (1 : Fin 7) ≠ 5),
        M 5 0 6 (by decide), hp.ne (by decide : (5 : Fin 7) ≠ 0),
        hp.ne (by decide : (5 : Fin 7) ≠ 6), hp.ne (by decide : (0 : Fin 7) ≠ 6)⟩] at E3
  have E4 := L.sym (p 0) (p 0) (p 3) (p 5)
  rw [liftForm_diag_left hdiag (p 0) (p 3) (p 5),
    cubicForm_eq_zero_of_mem hlin (M 3 5 1 (by decide))
      (hp.ne (by decide : (3 : Fin 7) ≠ 5)) (hp.ne (by decide : (0 : Fin 7) ≠ 3))
      (hp.ne (by decide : (0 : Fin 7) ≠ 5)) (hp.ne (by decide : (0 : Fin 7) ≠ 1)),
    liftForm_mem hlin (p 0) (p 3) (p 0) (p 5) (p 6) (p 4)
      ⟨M 6 0 5 (by decide), hp.ne (by decide : (6 : Fin 7) ≠ 0),
        hp.ne (by decide : (6 : Fin 7) ≠ 5), hp.ne (by decide : (0 : Fin 7) ≠ 5),
        M 4 0 3 (by decide), hp.ne (by decide : (4 : Fin 7) ≠ 0),
        hp.ne (by decide : (4 : Fin 7) ≠ 3), hp.ne (by decide : (0 : Fin 7) ≠ 3)⟩] at E4
  have E5 := L.sym (p 0) (p 2) (p 3) (p 3)
  rw [liftForm_diag_right hdiag (p 0) (p 2) (p 3),
    cubicForm_eq_zero_of_mem hlin (M 2 3 6 (by decide))
      (hp.ne (by decide : (2 : Fin 7) ≠ 3)) (hp.ne (by decide : (0 : Fin 7) ≠ 2))
      (hp.ne (by decide : (0 : Fin 7) ≠ 3)) (hp.ne (by decide : (0 : Fin 7) ≠ 6)),
    liftForm_mem hlin (p 0) (p 3) (p 2) (p 3) (p 6) (p 4)
      ⟨M 6 2 3 (by decide), hp.ne (by decide : (6 : Fin 7) ≠ 2),
        hp.ne (by decide : (6 : Fin 7) ≠ 3), hp.ne (by decide : (2 : Fin 7) ≠ 3),
        M 4 0 3 (by decide), hp.ne (by decide : (4 : Fin 7) ≠ 0),
        hp.ne (by decide : (4 : Fin 7) ≠ 3), hp.ne (by decide : (0 : Fin 7) ≠ 3)⟩] at E5
  have E6 := L.p13 (p 1) (p 2) (p 3) (p 6)
  rw [liftForm_mem hlin (p 1) (p 2) (p 3) (p 6) (p 2) (p 0)
      ⟨M 2 3 6 (by decide), hp.ne (by decide : (2 : Fin 7) ≠ 3),
        hp.ne (by decide : (2 : Fin 7) ≠ 6), hp.ne (by decide : (3 : Fin 7) ≠ 6),
        M 0 1 2 (by decide), hp.ne (by decide : (0 : Fin 7) ≠ 1),
        hp.ne (by decide : (0 : Fin 7) ≠ 2), hp.ne (by decide : (1 : Fin 7) ≠ 2)⟩,
    liftForm_mem hlin (p 1) (p 6) (p 2) (p 3) (p 6) (p 4)
      ⟨M 6 2 3 (by decide), hp.ne (by decide : (6 : Fin 7) ≠ 2),
        hp.ne (by decide : (6 : Fin 7) ≠ 3), hp.ne (by decide : (2 : Fin 7) ≠ 3),
        M 4 1 6 (by decide), hp.ne (by decide : (4 : Fin 7) ≠ 1),
        hp.ne (by decide : (4 : Fin 7) ≠ 6), hp.ne (by decide : (1 : Fin 7) ≠ 6)⟩] at E6
  have E7 := L.sym (p 1) (p 2) (p 3) (p 6)
  rw [liftForm_mem hlin (p 1) (p 2) (p 3) (p 6) (p 2) (p 0)
      ⟨M 2 3 6 (by decide), hp.ne (by decide : (2 : Fin 7) ≠ 3),
        hp.ne (by decide : (2 : Fin 7) ≠ 6), hp.ne (by decide : (3 : Fin 7) ≠ 6),
        M 0 1 2 (by decide), hp.ne (by decide : (0 : Fin 7) ≠ 1),
        hp.ne (by decide : (0 : Fin 7) ≠ 2), hp.ne (by decide : (1 : Fin 7) ≠ 2)⟩,
    liftForm_mem hlin (p 1) (p 3) (p 2) (p 6) (p 3) (p 5)
      ⟨M 3 2 6 (by decide), hp.ne (by decide : (3 : Fin 7) ≠ 2),
        hp.ne (by decide : (3 : Fin 7) ≠ 6), hp.ne (by decide : (2 : Fin 7) ≠ 6),
        M 5 1 3 (by decide), hp.ne (by decide : (5 : Fin 7) ≠ 1),
        hp.ne (by decide : (5 : Fin 7) ≠ 3), hp.ne (by decide : (1 : Fin 7) ≠ 3)⟩] at E7
  exact one_ne_zero (by
    linear_combination (norm := (ring_nf; reduce_mod_char))
      E0 + E1 + E2 + E3 + E4 + E5 + E6 + E7 :
    (1 : ZMod 2) = 0)

set_option maxRecDepth 100000 in
/-- **An `AG(2,3)` configuration obstructs the quartic lifting system** (new). -/
theorem not_liftable_of_ag33 (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (p : Fin 9 → D) (hp : Function.Injective p) (hK : ∀ B ∈ ag33, B.image p ∈ blocks) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  rintro ⟨α, hdiag, hα, hsym⟩
  have L : LiftData blocks α := ⟨hdiag, hα, hsym⟩
  have M : ∀ x y z : Fin 9, ({x, y, z} : Finset (Fin 9)) ∈ ag33 →
      ({p x, p y, p z} : Finset D) ∈ blocks := fun x y z h => by
    simpa [Finset.image_insert, Finset.image_singleton] using hK _ h
  have E0 := L.sym (p 0) (p 0) (p 4) (p 6)
  rw [liftForm_diag_left hdiag (p 0) (p 4) (p 6),
    cubicForm_eq_zero_of_mem hlin (M 4 6 2 (by decide))
      (hp.ne (by decide : (4 : Fin 9) ≠ 6)) (hp.ne (by decide : (0 : Fin 9) ≠ 4))
      (hp.ne (by decide : (0 : Fin 9) ≠ 6)) (hp.ne (by decide : (0 : Fin 9) ≠ 2)),
    liftForm_mem hlin (p 0) (p 4) (p 0) (p 6) (p 3) (p 8)
      ⟨M 3 0 6 (by decide), hp.ne (by decide : (3 : Fin 9) ≠ 0),
        hp.ne (by decide : (3 : Fin 9) ≠ 6), hp.ne (by decide : (0 : Fin 9) ≠ 6),
        M 8 0 4 (by decide), hp.ne (by decide : (8 : Fin 9) ≠ 0),
        hp.ne (by decide : (8 : Fin 9) ≠ 4), hp.ne (by decide : (0 : Fin 9) ≠ 4)⟩] at E0
  have E1 := L.sym (p 1) (p 1) (p 3) (p 8)
  rw [liftForm_diag_left hdiag (p 1) (p 3) (p 8),
    cubicForm_eq_one_of_mem (M 1 3 8 (by decide))
      (hp.ne (by decide : (1 : Fin 9) ≠ 3)) (hp.ne (by decide : (1 : Fin 9) ≠ 8))
      (hp.ne (by decide : (3 : Fin 9) ≠ 8)),
    liftForm_mem hlin (p 1) (p 3) (p 1) (p 8) (p 3) (p 8)
      ⟨M 3 1 8 (by decide), hp.ne (by decide : (3 : Fin 9) ≠ 1),
        hp.ne (by decide : (3 : Fin 9) ≠ 8), hp.ne (by decide : (1 : Fin 9) ≠ 8),
        M 8 1 3 (by decide), hp.ne (by decide : (8 : Fin 9) ≠ 1),
        hp.ne (by decide : (8 : Fin 9) ≠ 3), hp.ne (by decide : (1 : Fin 9) ≠ 3)⟩] at E1
  have E2 := L.p13 (p 0) (p 1) (p 5) (p 7)
  rw [liftForm_mem hlin (p 0) (p 1) (p 5) (p 7) (p 0) (p 2)
      ⟨M 0 5 7 (by decide), hp.ne (by decide : (0 : Fin 9) ≠ 5),
        hp.ne (by decide : (0 : Fin 9) ≠ 7), hp.ne (by decide : (5 : Fin 9) ≠ 7),
        M 2 0 1 (by decide), hp.ne (by decide : (2 : Fin 9) ≠ 0),
        hp.ne (by decide : (2 : Fin 9) ≠ 1), hp.ne (by decide : (0 : Fin 9) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 7) (p 1) (p 5) (p 6) (p 5)
      ⟨M 6 1 5 (by decide), hp.ne (by decide : (6 : Fin 9) ≠ 1),
        hp.ne (by decide : (6 : Fin 9) ≠ 5), hp.ne (by decide : (1 : Fin 9) ≠ 5),
        M 5 0 7 (by decide), hp.ne (by decide : (5 : Fin 9) ≠ 0),
        hp.ne (by decide : (5 : Fin 9) ≠ 7), hp.ne (by decide : (0 : Fin 9) ≠ 7)⟩] at E2
  have E3 := L.sym (p 0) (p 1) (p 4) (p 8)
  rw [liftForm_mem hlin (p 0) (p 1) (p 4) (p 8) (p 0) (p 2)
      ⟨M 0 4 8 (by decide), hp.ne (by decide : (0 : Fin 9) ≠ 4),
        hp.ne (by decide : (0 : Fin 9) ≠ 8), hp.ne (by decide : (4 : Fin 9) ≠ 8),
        M 2 0 1 (by decide), hp.ne (by decide : (2 : Fin 9) ≠ 0),
        hp.ne (by decide : (2 : Fin 9) ≠ 1), hp.ne (by decide : (0 : Fin 9) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 4) (p 1) (p 8) (p 3) (p 8)
      ⟨M 3 1 8 (by decide), hp.ne (by decide : (3 : Fin 9) ≠ 1),
        hp.ne (by decide : (3 : Fin 9) ≠ 8), hp.ne (by decide : (1 : Fin 9) ≠ 8),
        M 8 0 4 (by decide), hp.ne (by decide : (8 : Fin 9) ≠ 0),
        hp.ne (by decide : (8 : Fin 9) ≠ 4), hp.ne (by decide : (0 : Fin 9) ≠ 4)⟩] at E3
  have E4 := L.sym (p 1) (p 1) (p 4) (p 7)
  rw [liftForm_diag_left hdiag (p 1) (p 4) (p 7),
    cubicForm_eq_one_of_mem (M 1 4 7 (by decide))
      (hp.ne (by decide : (1 : Fin 9) ≠ 4)) (hp.ne (by decide : (1 : Fin 9) ≠ 7))
      (hp.ne (by decide : (4 : Fin 9) ≠ 7)),
    liftForm_mem hlin (p 1) (p 4) (p 1) (p 7) (p 4) (p 7)
      ⟨M 4 1 7 (by decide), hp.ne (by decide : (4 : Fin 9) ≠ 1),
        hp.ne (by decide : (4 : Fin 9) ≠ 7), hp.ne (by decide : (1 : Fin 9) ≠ 7),
        M 7 1 4 (by decide), hp.ne (by decide : (7 : Fin 9) ≠ 1),
        hp.ne (by decide : (7 : Fin 9) ≠ 4), hp.ne (by decide : (1 : Fin 9) ≠ 4)⟩] at E4
  have E5 := L.sym (p 0) (p 0) (p 5) (p 8)
  rw [liftForm_diag_left hdiag (p 0) (p 5) (p 8),
    cubicForm_eq_zero_of_mem hlin (M 5 8 2 (by decide))
      (hp.ne (by decide : (5 : Fin 9) ≠ 8)) (hp.ne (by decide : (0 : Fin 9) ≠ 5))
      (hp.ne (by decide : (0 : Fin 9) ≠ 8)) (hp.ne (by decide : (0 : Fin 9) ≠ 2)),
    liftForm_mem hlin (p 0) (p 5) (p 0) (p 8) (p 4) (p 7)
      ⟨M 4 0 8 (by decide), hp.ne (by decide : (4 : Fin 9) ≠ 0),
        hp.ne (by decide : (4 : Fin 9) ≠ 8), hp.ne (by decide : (0 : Fin 9) ≠ 8),
        M 7 0 5 (by decide), hp.ne (by decide : (7 : Fin 9) ≠ 0),
        hp.ne (by decide : (7 : Fin 9) ≠ 5), hp.ne (by decide : (0 : Fin 9) ≠ 5)⟩] at E5
  have E6 := L.sym (p 0) (p 1) (p 3) (p 6)
  rw [liftForm_mem hlin (p 0) (p 1) (p 3) (p 6) (p 0) (p 2)
      ⟨M 0 3 6 (by decide), hp.ne (by decide : (0 : Fin 9) ≠ 3),
        hp.ne (by decide : (0 : Fin 9) ≠ 6), hp.ne (by decide : (3 : Fin 9) ≠ 6),
        M 2 0 1 (by decide), hp.ne (by decide : (2 : Fin 9) ≠ 0),
        hp.ne (by decide : (2 : Fin 9) ≠ 1), hp.ne (by decide : (0 : Fin 9) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 3) (p 1) (p 6) (p 5) (p 6)
      ⟨M 5 1 6 (by decide), hp.ne (by decide : (5 : Fin 9) ≠ 1),
        hp.ne (by decide : (5 : Fin 9) ≠ 6), hp.ne (by decide : (1 : Fin 9) ≠ 6),
        M 6 0 3 (by decide), hp.ne (by decide : (6 : Fin 9) ≠ 0),
        hp.ne (by decide : (6 : Fin 9) ≠ 3), hp.ne (by decide : (0 : Fin 9) ≠ 3)⟩] at E6
  have E7 := L.sym (p 0) (p 1) (p 5) (p 7)
  rw [liftForm_mem hlin (p 0) (p 1) (p 5) (p 7) (p 0) (p 2)
      ⟨M 0 5 7 (by decide), hp.ne (by decide : (0 : Fin 9) ≠ 5),
        hp.ne (by decide : (0 : Fin 9) ≠ 7), hp.ne (by decide : (5 : Fin 9) ≠ 7),
        M 2 0 1 (by decide), hp.ne (by decide : (2 : Fin 9) ≠ 0),
        hp.ne (by decide : (2 : Fin 9) ≠ 1), hp.ne (by decide : (0 : Fin 9) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 5) (p 1) (p 7) (p 4) (p 7)
      ⟨M 4 1 7 (by decide), hp.ne (by decide : (4 : Fin 9) ≠ 1),
        hp.ne (by decide : (4 : Fin 9) ≠ 7), hp.ne (by decide : (1 : Fin 9) ≠ 7),
        M 7 0 5 (by decide), hp.ne (by decide : (7 : Fin 9) ≠ 0),
        hp.ne (by decide : (7 : Fin 9) ≠ 5), hp.ne (by decide : (0 : Fin 9) ≠ 5)⟩] at E7
  have E8 := L.p13 (p 0) (p 1) (p 3) (p 6)
  rw [liftForm_mem hlin (p 0) (p 1) (p 3) (p 6) (p 0) (p 2)
      ⟨M 0 3 6 (by decide), hp.ne (by decide : (0 : Fin 9) ≠ 3),
        hp.ne (by decide : (0 : Fin 9) ≠ 6), hp.ne (by decide : (3 : Fin 9) ≠ 6),
        M 2 0 1 (by decide), hp.ne (by decide : (2 : Fin 9) ≠ 0),
        hp.ne (by decide : (2 : Fin 9) ≠ 1), hp.ne (by decide : (0 : Fin 9) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 6) (p 1) (p 3) (p 8) (p 3)
      ⟨M 8 1 3 (by decide), hp.ne (by decide : (8 : Fin 9) ≠ 1),
        hp.ne (by decide : (8 : Fin 9) ≠ 3), hp.ne (by decide : (1 : Fin 9) ≠ 3),
        M 3 0 6 (by decide), hp.ne (by decide : (3 : Fin 9) ≠ 0),
        hp.ne (by decide : (3 : Fin 9) ≠ 6), hp.ne (by decide : (0 : Fin 9) ≠ 6)⟩] at E8
  have E9 := L.sym (p 0) (p 0) (p 3) (p 7)
  rw [liftForm_diag_left hdiag (p 0) (p 3) (p 7),
    cubicForm_eq_zero_of_mem hlin (M 3 7 2 (by decide))
      (hp.ne (by decide : (3 : Fin 9) ≠ 7)) (hp.ne (by decide : (0 : Fin 9) ≠ 3))
      (hp.ne (by decide : (0 : Fin 9) ≠ 7)) (hp.ne (by decide : (0 : Fin 9) ≠ 2)),
    liftForm_mem hlin (p 0) (p 3) (p 0) (p 7) (p 5) (p 6)
      ⟨M 5 0 7 (by decide), hp.ne (by decide : (5 : Fin 9) ≠ 0),
        hp.ne (by decide : (5 : Fin 9) ≠ 7), hp.ne (by decide : (0 : Fin 9) ≠ 7),
        M 6 0 3 (by decide), hp.ne (by decide : (6 : Fin 9) ≠ 0),
        hp.ne (by decide : (6 : Fin 9) ≠ 3), hp.ne (by decide : (0 : Fin 9) ≠ 3)⟩] at E9
  have E10 := L.sym (p 1) (p 1) (p 5) (p 6)
  rw [liftForm_diag_left hdiag (p 1) (p 5) (p 6),
    cubicForm_eq_one_of_mem (M 1 5 6 (by decide))
      (hp.ne (by decide : (1 : Fin 9) ≠ 5)) (hp.ne (by decide : (1 : Fin 9) ≠ 6))
      (hp.ne (by decide : (5 : Fin 9) ≠ 6)),
    liftForm_mem hlin (p 1) (p 5) (p 1) (p 6) (p 5) (p 6)
      ⟨M 5 1 6 (by decide), hp.ne (by decide : (5 : Fin 9) ≠ 1),
        hp.ne (by decide : (5 : Fin 9) ≠ 6), hp.ne (by decide : (1 : Fin 9) ≠ 6),
        M 6 1 5 (by decide), hp.ne (by decide : (6 : Fin 9) ≠ 1),
        hp.ne (by decide : (6 : Fin 9) ≠ 5), hp.ne (by decide : (1 : Fin 9) ≠ 5)⟩] at E10
  have E11 := L.p13 (p 0) (p 1) (p 4) (p 8)
  rw [liftForm_mem hlin (p 0) (p 1) (p 4) (p 8) (p 0) (p 2)
      ⟨M 0 4 8 (by decide), hp.ne (by decide : (0 : Fin 9) ≠ 4),
        hp.ne (by decide : (0 : Fin 9) ≠ 8), hp.ne (by decide : (4 : Fin 9) ≠ 8),
        M 2 0 1 (by decide), hp.ne (by decide : (2 : Fin 9) ≠ 0),
        hp.ne (by decide : (2 : Fin 9) ≠ 1), hp.ne (by decide : (0 : Fin 9) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 8) (p 1) (p 4) (p 7) (p 4)
      ⟨M 7 1 4 (by decide), hp.ne (by decide : (7 : Fin 9) ≠ 1),
        hp.ne (by decide : (7 : Fin 9) ≠ 4), hp.ne (by decide : (1 : Fin 9) ≠ 4),
        M 4 0 8 (by decide), hp.ne (by decide : (4 : Fin 9) ≠ 0),
        hp.ne (by decide : (4 : Fin 9) ≠ 8), hp.ne (by decide : (0 : Fin 9) ≠ 8)⟩] at E11
  exact one_ne_zero (by
    linear_combination (norm := (ring_nf; reduce_mod_char))
      E0 + E1 + E2 + E3 + E4 + E5 + E6 + E7 + E8 + E9 + E10 + E11 :
    (1 : ZMod 2) = 0)

namespace Circuit

variable {A : Type*} [DecidableEq A]

/-- **A linear `CCZ` pattern containing a Fano or `AG(2,3)` configuration misses the sharing
floor** (new): every Hadamard-free `{CNOT, X, T}` circuit with clean ancillas implementing the
product exactly needs at least `2n + 3` `T` gates. -/
theorem tCount_ge_of_fano_or_ag33 [Nonempty D] {C : List (Gate (D ⊕ A))}
    (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ q : D, ∃ B ∈ blocks, q ∈ B) (hC : Implements C (cczPhase blocks))
    (hK : (∃ p : Fin 7 → D, Function.Injective p ∧ ∀ B ∈ fano, B.image p ∈ blocks) ∨
      ∃ p : Fin 9 → D, Function.Injective p ∧ ∀ B ∈ ag33, B.image p ∈ blocks) :
    2 * Fintype.card D + 3 ≤ tCount C := by
  refine tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3)
    (nondegenerate_of_linear h3 hlin hcov) ?_
  rcases hK with ⟨p, hp, hK⟩ | ⟨p, hp, hK⟩
  · exact not_liftable_of_fano hlin p hp hK
  · exact not_liftable_of_ag33 hlin p hp hK

set_option maxRecDepth 100000 in
/-- **`CCZ` on the lines of the Fano plane needs at least `17` `T` gates** in Hadamard-free
`{CNOT, X, T}` circuits with clean ancillas, exact implementation (new; the sharing floor of
arXiv:2610.01024v3 gives `15`). -/
theorem fano_tCount_ge {C : List (Gate (Fin 7 ⊕ A))} (hC : Implements C (cczPhase fano)) :
    17 ≤ tCount C := by
  have h3 : ∀ B ∈ fano, B.card = 3 := by decide
  have hcov : ∀ q : Fin 7, ∃ B ∈ fano, q ∈ B := by decide
  have := tCount_ge_of_fano_or_ag33 h3 fano_linear hcov hC
    (Or.inl ⟨id, Function.injective_id, fun B hB => by rwa [Finset.image_id]⟩)
  simpa using this

set_option maxRecDepth 100000 in
/-- **`CCZ` on the lines of `AG(2,3)` needs at least `21` `T` gates** in the same model (new;
the floor gives `19`). -/
theorem ag33_tCount_ge {C : List (Gate (Fin 9 ⊕ A))} (hC : Implements C (cczPhase ag33)) :
    21 ≤ tCount C := by
  have h3 : ∀ B ∈ ag33, B.card = 3 := by decide
  have hcov : ∀ q : Fin 9, ∃ B ∈ ag33, q ∈ B := by decide
  have := tCount_ge_of_fano_or_ag33 h3 ag33_linear hcov hC
    (Or.inr ⟨id, Function.injective_id, fun B hB => by rwa [Finset.image_id]⟩)
  simpa using this

end Circuit

end TCount
