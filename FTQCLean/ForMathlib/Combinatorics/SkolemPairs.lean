/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/


import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.IntervalCases

/-!
# Prescribed differences on a short interval

Direct versions of the pair tables in Skolem, Math. Scand. 5 (1957),
Theorem 2, p. 58, and O'Keefe, Math. Scand. 9 (1961), Theorem,
pp. 80–81. Only the right endpoint and disjointness are needed.
In residue class 3 one can just discard the largest difference
from the next order of Skolem's table.
-/

namespace SkolemPairs

/-- Lower endpoint of the pair with difference `r`. Here
`n = 4*m + d`, where `d = 0` or `d = 1`. -/
private def regular (m d r : ℕ) : ℕ :=
  if r % 2 = 0 then 6 * m + 2 * d - r / 2
  else if r = 4 * m + 2 * d - 1 then 2 * m + 1
  else if r = 2 * m - 1 then 2 * m + 2 * d
  else if r = 1 then m + d
  else if 2 * m < r then (4 * m + 2 * d - 1 - r) / 2
  else (4 * m + 2 * d + 1 - r) / 2

/-- Lower endpoint when `n = 4*m + 2`. -/
private def hooked (m r : ℕ) : ℕ :=
  if r = 4 * m + 2 then 4 * m + 3
  else if r % 2 = 0 then (4 * m + 2 - r) / 2
  else if r = 4 * m + 1 then 2 * m + 1
  else if r = 2 * m + 1 then 4 * m + 2
  else if r = 1 then 7 * m + 3
  else if r > 2 * m + 1 then (12 * m + 7 - r) / 2
  else (12 * m + 5 - r) / 2

private def Separated (f : ℕ → ℕ) (x y : ℕ) :=
  (f x = f y → x = y) ∧ (f x + x = f y + y → x = y) ∧ f x ≠ f y + y

variable {m d x y : ℕ}

private theorem regular_bounds (hm : 2 ≤ m) (hd : d ≤ 1) (hx : 1 ≤ x)
    (hx' : x ≤ 4 * m + d) :
    0 < regular m d x ∧ regular m d x + x ≤ 2 * (4 * m + d) ∧
      (x < 4 * m → regular m d x + x < 2 * (4 * m + d)) := by
  unfold regular
  split_ifs <;> omega

private theorem hooked_bounds (hm : 1 ≤ m) (hx : 1 ≤ x) (hx' : x ≤ 4 * m + 2) :
    0 < hooked m x ∧ hooked m x + x ≤ 2 * (4 * m + 2) + 1 := by
  unfold hooked
  split_ifs <;> omega

private theorem regular_sep (hm : 2 ≤ m) (hd : d ≤ 1) (hx : 1 ≤ x) (hx' : x ≤ 4 * m + d)
    (hy : 1 ≤ y) (hy' : y ≤ 4 * m + d) : Separated (regular m d) x y := by
  unfold Separated regular
  split_ifs <;> omega

private theorem hooked_sep (hm : 1 ≤ m) (hx : 1 ≤ x) (hx' : x ≤ 4 * m + 2)
    (hy : 1 ≤ y) (hy' : y ≤ 4 * m + 2) : Separated (hooked m) x y := by
  unfold Separated hooked
  split_ifs <;> omega

/-- Extra positive seat permitted in the two parity-obstructed residues. -/
def slack (n : ℕ) := n % 4 / 2

private def table : ℕ → ℕ → ℕ
  | 1, _ => 1
  | 2, 1 => 4
  | 2, _ => 1
  | 3, 1 => 6
  | 3, 2 => 3
  | 3, _ => 1
  | 4, 1 => 6
  | 4, 2 => 1
  | 4, 3 => 2
  | 4, _ => 4
  | 5, 1 => 9
  | 5, 2 => 2
  | 5, 3 => 5
  | 5, 4 => 3
  | _, _ => 1

private def first (n : ℕ) : ℕ → ℕ :=
  if n < 6 then table n
  else if n % 4 = 2 then hooked (n / 4)
  else regular ((n + 1) / 4) (if n % 4 = 1 then 1 else 0)

private theorem small {n : ℕ} (h : n < 6) :
    ∀ i j : Fin n, 0 < first n (i.val + 1) ∧
      first n (i.val + 1) + (i.val + 1) ≤ 2 * n + slack n ∧
      Separated (first n) (i.val + 1) (j.val + 1) := by
  unfold Separated
  interval_cases n <;> decide

private theorem good (n : ℕ) (i j : Fin n) :
    0 < first n (i.val + 1) ∧
      first n (i.val + 1) + (i.val + 1) ≤ 2 * n + slack n ∧
      Separated (first n) (i.val + 1) (j.val + 1) := by
  by_cases h : n < 6
  · exact small h i j
  rw [first, ite_eq_right h]
  by_cases he : n % 4 = 2
  · rw [ite_eq_left he, slack]
    have hb := hooked_bounds (m := n / 4) (x := i.val + 1) (by omega) (by omega) (by omega)
    exact ⟨hb.1,by omega,hooked_sep (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  rw [ite_eq_right he, slack]
  let m := (n + 1) / 4
  let d := if n % 4 = 1 then 1 else 0
  have hm : 2 ≤ m := by unfold m; omega
  have hd : d ≤ 1 := by unfold d; split <;> omega
  have h' : n = 4 * m + d ∧ n % 4 ≤ 1 ∨ n + 1 = 4 * m ∧ d = 0 ∧ n % 4 = 3 := by
    unfold m d
    split <;> omega
  have hx : i.val + 1 ≤ 4 * m + d := by omega
  have hb := regular_bounds hm hd (by omega) hx
  have hbe : regular m d (i.val + 1) + (i.val + 1) ≤ 2 * n + n % 4 / 2 := by omega
  exact ⟨hb.1,hbe,regular_sep hm hd (by omega) hx (by omega) (by omega)⟩

/-- Left position of the pair with difference `i.val + 1`. -/
def left {n : ℕ} (i : Fin n) := first n (i.val + 1)

def right {n : ℕ} (i : Fin n) := left i + (i.val + 1)

variable {n : ℕ} (i j : Fin n)

theorem positive : 0 < left i := (good n i i).1

theorem bounded : right i ≤ 2 * n + slack n := (good n i i).2.1

theorem left_injective : Function.Injective (left (n := n)) :=
  fun a b h => Fin.ext (Nat.succ.inj ((good n a b).2.2.1 h))

theorem right_injective : Function.Injective (right (n := n)) :=
  fun a b h => Fin.ext (Nat.succ.inj ((good n a b).2.2.2.1 h))

theorem separate : left i ≠ right j := (good n i j).2.2.2.2

end SkolemPairs
