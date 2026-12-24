/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.Book

/-!
# The self-similar layout on two lines, and the length of the computer

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355), Figure 15.3: on two lines, the qubits, ancillas and routing sites
that replace a qubit after `k` levels fill a segment of columns whose length grows by a constant
factor per level, and segments of neighbouring qubits are neighbours again.

In the tower on two lines the block of a qubit occupies `49` columns of the bottom line, blocks of
the qubits of the two lines of a column alternating along it (`ncol`), and the top line is used by
the moves only: this is the layout of Figure 15.3, with `98` columns per column of the level below.
Every qubit of the level `k` descends from one qubit of the level `0` (`rtowerOwner`), and all
descendants of a qubit at the column `x`, in use or not, are at columns `x'` with
`98 ^ k (x - 2) < x' < 98 ^ k (x + 3)` (`site_ltower_bounds`). So the fault-tolerant circuit of a
word on `W` qubits of the program fits into `98 ^ l (2 W + 1)` columns of two lines
(`FProg.site_lftW_lt`).

With `FProg.threshold_gateSet_local` this is the statement of Section 15.2.2 for two lines, under
adversarial CP noise and with the reduction of every level proved: the layout is self-similar, every
`CNOT` acts on neighbours (`FProg.placed_lftW`), and there is a threshold. The square grid
(Figure 15.2) is `FTQCLean.FT.GridCP.Extent` with `FProg.threshold_gateSet_grid`.

## Main statements

* `LSpec.site_next_bounds`, `site_ltower_bounds`: the layout is self-similar, one level and `k`
  levels.
* `FProg.site_lftW_lt`: the length of the fault-tolerant circuit.
-/

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

section Tower

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- **One level of the layout on two lines**: the qubits that replace a qubit at the column `x`,
data and ancillas, are at columns `x'` with `98 x - 146 ≤ x' < 98 x + 244`. -/
theorem LSpec.site_next_bounds (T : LSpec Q Out) (X : LQ (Q × MQ) 147) :
    98 * (T.site X.1.1).1 ≤ (T.next.site X).1 + 146 ∧
      (T.next.site X).1 < 98 * (T.site X.1.1).1 + 244 := by
  rw [show T.next.site = lsite (ncol T.site) from rfl]
  obtain ⟨⟨q, μ⟩, l⟩ := X
  have h1 := mqIdx_lt μ
  have h2 : 49 * sIdx (T.site q) = 98 * (T.site q).1 + if (T.site q).2 then 49 else 0 := by
    unfold sIdx
    split_ifs <;> omega
  have h3 : (if (T.site q).2 then 49 else 0) ≤ 49 := by split_ifs <;> omega
  rcases l with _ | ⟨_ | _, i⟩
  · change 98 * (T.site q).1 ≤ 49 * sIdx (T.site q) + mqIdx μ + 146 ∧
      49 * sIdx (T.site q) + mqIdx μ < 98 * (T.site q).1 + 244
    omega
  · have := i.isLt
    change 98 * (T.site q).1 ≤ 49 * sIdx (T.site q) + mqIdx μ - i.val + 146 ∧
      49 * sIdx (T.site q) + mqIdx μ - i.val < 98 * (T.site q).1 + 244
    omega
  · have := i.isLt
    change 98 * (T.site q).1 ≤ 49 * sIdx (T.site q) + mqIdx μ + i.val + 146 ∧
      49 * sIdx (T.site q) + mqIdx μ + i.val < 98 * (T.site q).1 + 244
    omega

/-- **The self-similar layout on two lines after `k` levels** (Figure 15.3): the qubits that
descend from a qubit at the column `x` are at columns `x'` with
`98 ^ k (x - 2) < x' < 98 ^ k (x + 3)`. -/
theorem site_ltower_bounds (T : LSpec Q Out) : ∀ (k : ℕ) (X : ltowerQ Q k),
    98 ^ k * (T.site (rtowerOwner 147 Q k X)).1 + 2 ≤ ((ltower T k).site X).1 + 2 * 98 ^ k ∧
      ((ltower T k).site X).1 + 3 ≤ 98 ^ k * ((T.site (rtowerOwner 147 Q k X)).1 + 3)
  | 0, X => by
    simp only [pow_zero, one_mul, mul_one]
    exact ⟨le_rfl, le_rfl⟩
  | k + 1, X => by
    obtain ⟨h1, h2⟩ := (ltower T k).site_next_bounds X
    obtain ⟨i1, i2⟩ := site_ltower_bounds T k
      (Prod.fst (Prod.fst (show LQ (ltowerQ Q k × MQ) 147 from X)))
    have key : ∀ {a s s' : ℕ}, 98 * s ≤ s' + 146 → s' < 98 * s + 244 →
        98 ^ k * a + 2 ≤ s + 2 * 98 ^ k → s + 3 ≤ 98 ^ k * (a + 3) →
        98 ^ (k + 1) * a + 2 ≤ s' + 2 * 98 ^ (k + 1) ∧ s' + 3 ≤ 98 ^ (k + 1) * (a + 3) := by
      intro a s s' h1 h2 h3 h4
      have e1 : 98 ^ (k + 1) * a = 98 * (98 ^ k * a) := by ring
      have e2 : 98 ^ (k + 1) * (a + 3) = 98 * (98 ^ k * (a + 3)) := by ring
      have e3 : 98 ^ (k + 1) = 98 * 98 ^ k := by ring
      rw [e1, e2, e3]
      omega
    exact key h1 h2 i1 i2

end Tower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The length of the fault-tolerant circuit on two lines**: with `l` levels over a program on
`W` qubits, all its qubits are in the first `98 ^ l (2 W + 1)` columns. -/
theorem site_lftW_lt (gl : List (RGate ι)) (r l : ℕ)
    (X : ltowerQ (LQ (WQ gl r) (Fintype.card (WQ gl r))) l) :
    ((lftW gl r l).site X).1 < 98 ^ l * (2 * Fintype.card (WQ gl r) + 1) := by
  have hbase : ∀ Y : LQ (WQ gl r) (Fintype.card (WQ gl r)),
      ((lbase (uProg gl r) (colW gl r) (Fintype.card (WQ gl r))).site Y).1 + 2 ≤
        2 * Fintype.card (WQ gl r) := by
    rintro ⟨q, l⟩
    have h1 : colW gl r q < Fintype.card (WQ gl r) := (Fintype.equivFin _ q).isLt
    rcases l with _ | ⟨_ | _, i⟩
    · change colW gl r q + 2 ≤ _
      omega
    · change colW gl r q - i.val + 2 ≤ _
      omega
    · have := i.isLt
      change colW gl r q + i.val + 2 ≤ _
      omega
  obtain ⟨-, h⟩ := site_ltower_bounds
    (lbase (uProg gl r) (colW gl r) (Fintype.card (WQ gl r))) l X
  have b := hbase (rtowerOwner 147 _ l X)
  have hle := h.trans (Nat.mul_le_mul_left (98 ^ l)
    (show _ ≤ 2 * Fintype.card (WQ gl r) + 1 by omega))
  change ((ltower (lbase (uProg gl r) (colW gl r) (Fintype.card (WQ gl r))) l).site X).1 < _
  omega

end FProg

end MemTower

end HilbertMB
