/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GridCP.Book

/-!
# The self-similar layout at every scale, and the extent of the computer on the grid

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355), Figures 15.2 and 15.3: the qubits, ancillas and routing sites that
replace a qubit after `k` levels fill a region whose side grows by a constant factor per level, and
regions of neighbouring qubits are neighbours again.

Every qubit of the level `k` of the tower on the grid descends from one qubit of the level `0`
(`gtowerOwner`). All descendants of a qubit at the site `(x, y)`, in use or not, are at sites
`(x', y')` with `14 ^ k (x - 2) < x' < 14 ^ k (x + 4)`, and likewise for `y'`
(`site_gtower_bounds`). So the fault-tolerant circuit of a word on `W` qubits of the program fits
into a square of side `14 ^ l (2 √W + 5)` (`FProg.site_gftW_lt`).

## Main definitions

* `gtowerOwner`: the qubit of the level `0` a qubit of a level descends from.

## Main statements

* `GSpec.site_next_bounds`, `site_gtower_bounds`: the layout is self-similar, one level and `k`
  levels.
* `FProg.site_gftW_lt`: the extent of the fault-tolerant circuit.
-/

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

/-- An ancilla of a window of side `w` with at most `w ^ 2` ancillas is at a distance less than `w`
from the corner. -/
theorem winSite_lt {R w : ℕ} (hw : 2 * R ≤ w * w) (c : ℕ × ℕ) (l : Lane R) :
    c.1 ≤ (winSite w c l).1 ∧ (winSite w c l).1 < c.1 + w ∧
      c.2 ≤ (winSite w c l).2 ∧ (winSite w c l).2 < c.2 + w := by
  have hi : laneIdx l < w * w := by
    have := l.2.isLt
    unfold laneIdx
    split_ifs <;> omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · omega
    · exact h
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.div_lt_of_lt_mul hi) _,
    Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hw0) _⟩

section Tower

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- **One level of the layout**: the qubits that replace a qubit at the site `(x, y)`, data and
ancillas, are at sites `(x', y')` with `14 (x - 1) ≤ x' < 14 (x + 3)`, and likewise for `y'`. -/
theorem GSpec.site_next_bounds (T : GSpec Q Out) (X : LQ (Q × MQ) 882) :
    (14 * (T.site X.1.1).1 ≤ (T.next.site X).1 + 14 ∧
      (T.next.site X).1 < 14 * (T.site X.1.1).1 + 42) ∧
    14 * (T.site X.1.1).2 ≤ (T.next.site X).2 + 14 ∧
      (T.next.site X).2 < 14 * (T.site X.1.1).2 + 42 := by
  rw [show T.next.site = gsite (npos T.site) (ncor T.site) 42 from rfl]
  obtain ⟨⟨q, μ⟩, _ | l⟩ := X
  · have := mqIdx_lt μ
    rw [gsite_none]
    simp only [npos]
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := winSite_lt (R := 882) (w := 42) (by norm_num) (ncor T.site (q, μ)) l
    rw [gsite_some]
    simp only [ncor] at h1 h2 h3 h4 ⊢
    omega

/-- **The qubit of the level `0` a qubit of the level `k` descends from.** -/
def gtowerOwner (Q : Type) : ∀ k, gtowerQ Q k → Q
  | 0, q => q
  | k + 1, X => gtowerOwner Q k (Prod.fst (Prod.fst (show LQ (gtowerQ Q k × MQ) 882 from X)))

/-- **The self-similar layout after `k` levels** (Figures 15.2 and 15.3): the qubits that descend
from a qubit at the site `(x, y)` are at sites `(x', y')` with
`14 ^ k (x - 2) < x' < 14 ^ k (x + 4)`, and likewise for `y'`. -/
theorem site_gtower_bounds (T : GSpec Q Out) : ∀ (k : ℕ) (X : gtowerQ Q k),
    (14 ^ k * (T.site (gtowerOwner Q k X)).1 + 2 ≤ ((gtower T k).site X).1 + 2 * 14 ^ k ∧
      ((gtower T k).site X).1 + 4 ≤ 14 ^ k * ((T.site (gtowerOwner Q k X)).1 + 4)) ∧
    14 ^ k * (T.site (gtowerOwner Q k X)).2 + 2 ≤ ((gtower T k).site X).2 + 2 * 14 ^ k ∧
      ((gtower T k).site X).2 + 4 ≤ 14 ^ k * ((T.site (gtowerOwner Q k X)).2 + 4)
  | 0, X => by
    simp only [pow_zero, one_mul, mul_one]
    exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  | k + 1, X => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (gtower T k).site_next_bounds X
    obtain ⟨⟨i1, i2⟩, i3, i4⟩ := site_gtower_bounds T k
      (Prod.fst (Prod.fst (show LQ (gtowerQ Q k × MQ) 882 from X)))
    have key : ∀ {a s s' : ℕ}, 14 * s ≤ s' + 14 → s' < 14 * s + 42 →
        14 ^ k * a + 2 ≤ s + 2 * 14 ^ k → s + 4 ≤ 14 ^ k * (a + 4) →
        14 ^ (k + 1) * a + 2 ≤ s' + 2 * 14 ^ (k + 1) ∧ s' + 4 ≤ 14 ^ (k + 1) * (a + 4) := by
      intro a s s' h1 h2 h3 h4
      have e1 : 14 ^ (k + 1) * a = 14 * (14 ^ k * a) := by ring
      have e2 : 14 ^ (k + 1) * (a + 4) = 14 * (14 ^ k * (a + 4)) := by ring
      have e3 : 14 ^ (k + 1) = 14 * 14 ^ k := by ring
      rw [e1, e2, e3]
      omega
    exact ⟨key h1 h2 i1 i2, key h3 h4 i3 i4⟩

end Tower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The extent of the fault-tolerant circuit on the grid**: with `l` levels over a program on `W`
qubits, all its qubits are in the square of side `14 ^ l (2 (√W + 1) + 3)`. -/
theorem site_gftW_lt (gl : List (RGate ι)) (r l : ℕ)
    (X : gtowerQ (LQ (WQ gl r) (2 * sideW gl r * sideW gl r)) l) :
    ((gftW gl r l).site X).1 < 14 ^ l * (2 * sideW gl r + 3) ∧
      ((gftW gl r l).site X).2 < 14 ^ l * (2 * sideW gl r + 3) := by
  have hbase : ∀ Y : LQ (WQ gl r) (2 * sideW gl r * sideW gl r),
      ((gbase (uProg gl r) (posW gl r) (sideW gl r)).site Y).1 < 2 * sideW gl r ∧
        ((gbase (uProg gl r) (posW gl r) (sideW gl r)).site Y).2 < 2 * sideW gl r := by
    rintro ⟨q, _ | i⟩
    · have := posW_lt gl r q
      change 2 * (posW gl r q).1 < _ ∧ 2 * (posW gl r q).2 < _
      omega
    · obtain ⟨-, h1, -, h2⟩ := winSite_lt (w := 2 * sideW gl r) (le_of_eq (by ring)) (0, 0) i
      rw [Nat.zero_add] at h1 h2
      exact ⟨h1, h2⟩
  obtain ⟨⟨-, h1⟩, -, h2⟩ := site_gtower_bounds
    (gbase (uProg gl r) (posW gl r) (sideW gl r)) l X
  obtain ⟨b1, b2⟩ := hbase (gtowerOwner _ l X)
  have hle : ∀ {a : ℕ}, a < 2 * sideW gl r →
      14 ^ l * (a + 4) ≤ 14 ^ l * (2 * sideW gl r + 3) := fun h =>
    Nat.mul_le_mul_left _ (by omega)
  change ((gtower (gbase (uProg gl r) (posW gl r) (sideW gl r)) l).site X).1 < _ ∧
    ((gtower (gbase (uProg gl r) (posW gl r) (sideW gl r)) l).site X).2 < _
  have k1 := h1.trans (hle b1)
  have k2 := h2.trans (hle b2)
  omega

end FProg

end MemTower

end HilbertMB
