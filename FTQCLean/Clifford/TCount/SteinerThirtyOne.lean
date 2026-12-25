/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.Steiner

/-!
# A configuration from a Fano-free Steiner triple system on 31 points

The cyclic Steiner triple system `STS(31)` with base blocks `{0,1,3}, {0,4,24}, {0,5,19},
{0,6,15}, {0,8,21}` (mod 31) contains no Fano plane, and for no pair of its points do the
cycles of the cycle graph have total length `≡ 2 (mod 4)` in any union. So neither
`TCount.not_liftable_of_fano` nor `TCount.not_liftable_of_two_pencils` applies to it (both
checked by computer, not formalized). Gaussian elimination nevertheless finds an 11-equation
certificate. The blocks it evaluates form the 15-block configuration `TCount.k31` on 16 points
(points `0, 1, 2, 3, 4, 6, 8, 10, 14, 18, 19, 22, 24, 26, 29, 30` of the system, relabelled in
increasing order). The certificate evaluates only pairs inside blocks of the configuration, so
it holds in every linear pattern containing it (`TCount.not_liftable_of_k31`, new).

That the cyclic `STS(31)` contains `k31` was checked by computer only; the Lean statements are
about patterns containing `k31`.
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D] {blocks : Finset (Finset D)}

/-- The 15-block configuration on 16 points. -/
def k31 : Finset (Finset (Fin 16)) :=
  {{0, 1, 3}, {0, 2, 15}, {0, 4, 12}, {0, 7, 9}, {0, 8, 13}, {1, 2, 4}, {1, 7, 13}, {1, 8,
    12}, {1, 14, 15}, {2, 9, 12}, {3, 7, 8}, {4, 7, 10}, {4, 8, 11}, {5, 7, 15}, {6, 12, 15}}

set_option maxRecDepth 100000 in
/-- **The configuration `k31` obstructs the quartic lifting system** (new). -/
theorem not_liftable_of_k31
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (p : Fin 16 → D) (hp : Function.Injective p) (hK : ∀ B ∈ k31, B.image p ∈ blocks) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  rintro ⟨α, hdiag, hα, hsym⟩
  have L : LiftData blocks α := ⟨hdiag, hα, hsym⟩
  have M : ∀ x y z : Fin 16, ({x, y, z} : Finset (Fin 16)) ∈ k31 →
      ({p x, p y, p z} : Finset D) ∈ blocks := fun x y z h => by
    simpa [Finset.image_insert, Finset.image_singleton] using hK _ h
  have E0 := L.sym (p 1) (p 1) (p 7) (p 8)
  rw [liftForm_diag_left hdiag (p 1) (p 7) (p 8),
    cubicForm_eq_zero_of_mem hlin (M 7 8 3 (by decide))
      (hp.ne (by decide : (7 : Fin 16) ≠ 8)) (hp.ne (by decide : (1 : Fin 16) ≠ 7))
      (hp.ne (by decide : (1 : Fin 16) ≠ 8)) (hp.ne (by decide : (1 : Fin 16) ≠ 3)),
    liftForm_mem hlin (p 1) (p 7) (p 1) (p 8) (p 12) (p 13)
      ⟨M 12 1 8 (by decide), hp.ne (by decide : (12 : Fin 16) ≠ 1),
        hp.ne (by decide : (12 : Fin 16) ≠ 8), hp.ne (by decide : (1 : Fin 16) ≠ 8),
        M 13 1 7 (by decide), hp.ne (by decide : (13 : Fin 16) ≠ 1),
        hp.ne (by decide : (13 : Fin 16) ≠ 7), hp.ne (by decide : (1 : Fin 16) ≠ 7)⟩] at E0
  have E1 := L.p13 (p 1) (p 2) (p 2) (p 15)
  rw [liftForm_mem hlin (p 1) (p 2) (p 2) (p 15) (p 0) (p 4)
      ⟨M 0 2 15 (by decide), hp.ne (by decide : (0 : Fin 16) ≠ 2),
        hp.ne (by decide : (0 : Fin 16) ≠ 15), hp.ne (by decide : (2 : Fin 16) ≠ 15),
        M 4 1 2 (by decide), hp.ne (by decide : (4 : Fin 16) ≠ 1),
        hp.ne (by decide : (4 : Fin 16) ≠ 2), hp.ne (by decide : (1 : Fin 16) ≠ 2)⟩,
    liftForm_diag_right hdiag (p 1) (p 15) (p 2),
    cubicForm_eq_zero_of_mem hlin (M 15 2 0 (by decide))
      (hp.ne (by decide : (15 : Fin 16) ≠ 2)) (hp.ne (by decide : (1 : Fin 16) ≠ 15))
      (hp.ne (by decide : (1 : Fin 16) ≠ 2)) (hp.ne (by decide : (1 : Fin 16) ≠ 0))] at E1
  have E2 := L.sym (p 0) (p 0) (p 7) (p 15)
  rw [liftForm_diag_left hdiag (p 0) (p 7) (p 15),
    cubicForm_eq_zero_of_mem hlin (M 7 15 5 (by decide))
      (hp.ne (by decide : (7 : Fin 16) ≠ 15)) (hp.ne (by decide : (0 : Fin 16) ≠ 7))
      (hp.ne (by decide : (0 : Fin 16) ≠ 15)) (hp.ne (by decide : (0 : Fin 16) ≠ 5)),
    liftForm_mem hlin (p 0) (p 7) (p 0) (p 15) (p 2) (p 9)
      ⟨M 2 0 15 (by decide), hp.ne (by decide : (2 : Fin 16) ≠ 0),
        hp.ne (by decide : (2 : Fin 16) ≠ 15), hp.ne (by decide : (0 : Fin 16) ≠ 15),
        M 9 0 7 (by decide), hp.ne (by decide : (9 : Fin 16) ≠ 0),
        hp.ne (by decide : (9 : Fin 16) ≠ 7), hp.ne (by decide : (0 : Fin 16) ≠ 7)⟩] at E2
  have E3 := L.sym (p 0) (p 1) (p 4) (p 7)
  rw [liftForm_mem hlin (p 0) (p 1) (p 4) (p 7) (p 10) (p 3)
      ⟨M 10 4 7 (by decide), hp.ne (by decide : (10 : Fin 16) ≠ 4),
        hp.ne (by decide : (10 : Fin 16) ≠ 7), hp.ne (by decide : (4 : Fin 16) ≠ 7),
        M 3 0 1 (by decide), hp.ne (by decide : (3 : Fin 16) ≠ 0),
        hp.ne (by decide : (3 : Fin 16) ≠ 1), hp.ne (by decide : (0 : Fin 16) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 4) (p 1) (p 7) (p 13) (p 12)
      ⟨M 13 1 7 (by decide), hp.ne (by decide : (13 : Fin 16) ≠ 1),
        hp.ne (by decide : (13 : Fin 16) ≠ 7), hp.ne (by decide : (1 : Fin 16) ≠ 7),
        M 12 0 4 (by decide), hp.ne (by decide : (12 : Fin 16) ≠ 0),
        hp.ne (by decide : (12 : Fin 16) ≠ 4), hp.ne (by decide : (0 : Fin 16) ≠ 4)⟩] at E3
  have E4 := L.sym (p 0) (p 2) (p 12) (p 15)
  rw [liftForm_mem hlin (p 0) (p 2) (p 12) (p 15) (p 6) (p 15)
      ⟨M 6 12 15 (by decide), hp.ne (by decide : (6 : Fin 16) ≠ 12),
        hp.ne (by decide : (6 : Fin 16) ≠ 15), hp.ne (by decide : (12 : Fin 16) ≠ 15),
        M 15 0 2 (by decide), hp.ne (by decide : (15 : Fin 16) ≠ 0),
        hp.ne (by decide : (15 : Fin 16) ≠ 2), hp.ne (by decide : (0 : Fin 16) ≠ 2)⟩,
    liftForm_mem hlin (p 0) (p 12) (p 2) (p 15) (p 0) (p 4)
      ⟨M 0 2 15 (by decide), hp.ne (by decide : (0 : Fin 16) ≠ 2),
        hp.ne (by decide : (0 : Fin 16) ≠ 15), hp.ne (by decide : (2 : Fin 16) ≠ 15),
        M 4 0 12 (by decide), hp.ne (by decide : (4 : Fin 16) ≠ 0),
        hp.ne (by decide : (4 : Fin 16) ≠ 12), hp.ne (by decide : (0 : Fin 16) ≠ 12)⟩] at E4
  have E5 := L.p13 (p 0) (p 1) (p 4) (p 7)
  rw [liftForm_mem hlin (p 0) (p 1) (p 4) (p 7) (p 10) (p 3)
      ⟨M 10 4 7 (by decide), hp.ne (by decide : (10 : Fin 16) ≠ 4),
        hp.ne (by decide : (10 : Fin 16) ≠ 7), hp.ne (by decide : (4 : Fin 16) ≠ 7),
        M 3 0 1 (by decide), hp.ne (by decide : (3 : Fin 16) ≠ 0),
        hp.ne (by decide : (3 : Fin 16) ≠ 1), hp.ne (by decide : (0 : Fin 16) ≠ 1)⟩,
    liftForm_mem hlin (p 0) (p 7) (p 1) (p 4) (p 2) (p 9)
      ⟨M 2 1 4 (by decide), hp.ne (by decide : (2 : Fin 16) ≠ 1),
        hp.ne (by decide : (2 : Fin 16) ≠ 4), hp.ne (by decide : (1 : Fin 16) ≠ 4),
        M 9 0 7 (by decide), hp.ne (by decide : (9 : Fin 16) ≠ 0),
        hp.ne (by decide : (9 : Fin 16) ≠ 7), hp.ne (by decide : (0 : Fin 16) ≠ 7)⟩] at E5
  have E6 := L.sym (p 0) (p 4) (p 12) (p 12)
  rw [liftForm_diag_right hdiag (p 0) (p 4) (p 12),
    cubicForm_eq_one_of_mem (M 0 4 12 (by decide))
      (hp.ne (by decide : (0 : Fin 16) ≠ 4)) (hp.ne (by decide : (0 : Fin 16) ≠ 12))
      (hp.ne (by decide : (4 : Fin 16) ≠ 12)),
    liftForm_mem hlin (p 0) (p 12) (p 4) (p 12) (p 0) (p 4)
      ⟨M 0 4 12 (by decide), hp.ne (by decide : (0 : Fin 16) ≠ 4),
        hp.ne (by decide : (0 : Fin 16) ≠ 12), hp.ne (by decide : (4 : Fin 16) ≠ 12),
        M 4 0 12 (by decide), hp.ne (by decide : (4 : Fin 16) ≠ 0),
        hp.ne (by decide : (4 : Fin 16) ≠ 12), hp.ne (by decide : (0 : Fin 16) ≠ 12)⟩] at E6
  have E7 := L.sym (p 0) (p 1) (p 8) (p 8)
  rw [liftForm_diag_right hdiag (p 0) (p 1) (p 8),
    cubicForm_eq_zero_of_mem hlin (M 1 8 12 (by decide))
      (hp.ne (by decide : (1 : Fin 16) ≠ 8)) (hp.ne (by decide : (0 : Fin 16) ≠ 1))
      (hp.ne (by decide : (0 : Fin 16) ≠ 8)) (hp.ne (by decide : (0 : Fin 16) ≠ 12)),
    liftForm_mem hlin (p 0) (p 8) (p 1) (p 8) (p 12) (p 13)
      ⟨M 12 1 8 (by decide), hp.ne (by decide : (12 : Fin 16) ≠ 1),
        hp.ne (by decide : (12 : Fin 16) ≠ 8), hp.ne (by decide : (1 : Fin 16) ≠ 8),
        M 13 0 8 (by decide), hp.ne (by decide : (13 : Fin 16) ≠ 0),
        hp.ne (by decide : (13 : Fin 16) ≠ 8), hp.ne (by decide : (0 : Fin 16) ≠ 8)⟩] at E7
  have E8 := L.sym (p 0) (p 0) (p 4) (p 8)
  rw [liftForm_diag_left hdiag (p 0) (p 4) (p 8),
    cubicForm_eq_zero_of_mem hlin (M 4 8 11 (by decide))
      (hp.ne (by decide : (4 : Fin 16) ≠ 8)) (hp.ne (by decide : (0 : Fin 16) ≠ 4))
      (hp.ne (by decide : (0 : Fin 16) ≠ 8)) (hp.ne (by decide : (0 : Fin 16) ≠ 11)),
    liftForm_mem hlin (p 0) (p 4) (p 0) (p 8) (p 13) (p 12)
      ⟨M 13 0 8 (by decide), hp.ne (by decide : (13 : Fin 16) ≠ 0),
        hp.ne (by decide : (13 : Fin 16) ≠ 8), hp.ne (by decide : (0 : Fin 16) ≠ 8),
        M 12 0 4 (by decide), hp.ne (by decide : (12 : Fin 16) ≠ 0),
        hp.ne (by decide : (12 : Fin 16) ≠ 4), hp.ne (by decide : (0 : Fin 16) ≠ 4)⟩] at E8
  have E9 := L.sym (p 1) (p 2) (p 4) (p 12)
  rw [liftForm_mem hlin (p 1) (p 2) (p 4) (p 12) (p 0) (p 4)
      ⟨M 0 4 12 (by decide), hp.ne (by decide : (0 : Fin 16) ≠ 4),
        hp.ne (by decide : (0 : Fin 16) ≠ 12), hp.ne (by decide : (4 : Fin 16) ≠ 12),
        M 4 1 2 (by decide), hp.ne (by decide : (4 : Fin 16) ≠ 1),
        hp.ne (by decide : (4 : Fin 16) ≠ 2), hp.ne (by decide : (1 : Fin 16) ≠ 2)⟩,
    liftForm_mem hlin (p 1) (p 4) (p 2) (p 12) (p 9) (p 2)
      ⟨M 9 2 12 (by decide), hp.ne (by decide : (9 : Fin 16) ≠ 2),
        hp.ne (by decide : (9 : Fin 16) ≠ 12), hp.ne (by decide : (2 : Fin 16) ≠ 12),
        M 2 1 4 (by decide), hp.ne (by decide : (2 : Fin 16) ≠ 1),
        hp.ne (by decide : (2 : Fin 16) ≠ 4), hp.ne (by decide : (1 : Fin 16) ≠ 4)⟩] at E9
  have E10 := L.p13 (p 0) (p 2) (p 12) (p 15)
  rw [liftForm_mem hlin (p 0) (p 2) (p 12) (p 15) (p 6) (p 15)
      ⟨M 6 12 15 (by decide), hp.ne (by decide : (6 : Fin 16) ≠ 12),
        hp.ne (by decide : (6 : Fin 16) ≠ 15), hp.ne (by decide : (12 : Fin 16) ≠ 15),
        M 15 0 2 (by decide), hp.ne (by decide : (15 : Fin 16) ≠ 0),
        hp.ne (by decide : (15 : Fin 16) ≠ 2), hp.ne (by decide : (0 : Fin 16) ≠ 2)⟩,
    liftForm_mem hlin (p 0) (p 15) (p 2) (p 12) (p 9) (p 2)
      ⟨M 9 2 12 (by decide), hp.ne (by decide : (9 : Fin 16) ≠ 2),
        hp.ne (by decide : (9 : Fin 16) ≠ 12), hp.ne (by decide : (2 : Fin 16) ≠ 12),
        M 2 0 15 (by decide), hp.ne (by decide : (2 : Fin 16) ≠ 0),
        hp.ne (by decide : (2 : Fin 16) ≠ 15), hp.ne (by decide : (0 : Fin 16) ≠ 15)⟩] at E10
  exact one_ne_zero (by
    linear_combination (norm := (ring_nf; reduce_mod_char))
      E0 + E1 + E2 + E3 + E4 + E5 + E6 + E7 + E8 + E9 + E10 :
    (1 : ZMod 2) = 0)

namespace Circuit

variable {A : Type*} [DecidableEq A] [Nonempty D] {C : List (Gate (D ⊕ A))}

/-- **A linear `CCZ` pattern containing `k31` misses the sharing floor** (new): every
Hadamard-free `{CNOT, X, T}` circuit with clean ancillas implementing it exactly needs at
least `2n + 3` `T` gates. -/
theorem tCount_ge_of_k31 (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ q : D, ∃ B ∈ blocks, q ∈ B) (hC : Implements C (cczPhase blocks))
    (p : Fin 16 → D) (hp : Function.Injective p) (hK : ∀ B ∈ k31, B.image p ∈ blocks) :
    2 * Fintype.card D + 3 ≤ tCount C :=
  tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3) (nondegenerate_of_linear h3 hlin hcov)
    (not_liftable_of_k31 hlin p hp hK)

end Circuit

end TCount
