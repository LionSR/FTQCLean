/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Arithmetic of the location and time budgets of wait-complete towers

Gottesman's constant-overhead scheme (`arXiv:1310.2984v3`, Theorem 1 and Sections 6–7) prepares
its ancillas by unencoding towers whose number of locations must be polylogarithmic in the block
size. In the basic model a location may be a time step in which a qubit experiences nothing
(line 95), so a tower whose idle qubits are completed by wait locations is counted from a base of
`|Q| + |Q| |Loc| + |Loc|` qubits plus locations, which is cubic in the number `m` of output qubits
of the preparation, and grows by a factor at most `4 · 307 · 391 ≤ 2 ^ 19` per level. This file
collects the natural-number inequalities that turn these counts into budgets of the form
`c (N + 1) ^ 3 X ^ e`, where `N` is the block size and `X ≥ 2 ^ n` bounds the factor `2 ^ n` of the
level `n`.

## Main statements

* `SingleShotSpace.towerGrowth_pow_le`, `SingleShotSpace.waitDepthGrowth_pow_le`: the growth per
  level, `(4 · 307 · 391) ^ n ≤ (2 ^ n) ^ 19` and `327 ^ n ≤ (2 ^ n) ^ 9`.
* `SingleShotSpace.waitBase_le`: the cubic base `q + q l + l ≤ (m + 1) ^ 3`.
* `SingleShotSpace.pairBudget_le`, `SingleShotSpace.junctionBudget_le`: the budgets of pair and
  junction towers.
* `SingleShotSpace.slotBudget_le`, `SingleShotSpace.slotBudget_tail_le`: the budget of slot
  towers.
* `SingleShotSpace.pairDepth_le`, `SingleShotSpace.slotDepth_le`,
  `SingleShotSpace.depth_le_budget`, `SingleShotSpace.slotDepth_add_two_le_budget`: the depths.
-/

namespace SingleShotSpace

/-! ### Growth per level -/

/-- **The size growth per level of a wait-complete Steane tower is at most `2 ^ 19`**:
`4 · 307 · 391 = 480148 ≤ 524288`. -/
theorem towerGrowth_le_two_pow : 4 * 307 * 391 ≤ 2 ^ 19 := by norm_num

/-- **The size growth over `n` levels of a wait-complete Steane tower** is at most `(2 ^ n) ^ 19`,
the form in which it is bounded by `X ^ 19` for `2 ^ n ≤ X`. -/
theorem towerGrowth_pow_le (n : ℕ) : (4 * 307 * 391) ^ n ≤ (2 ^ n) ^ 19 := by
  calc _ ≤ (2 ^ 19) ^ n := Nat.pow_le_pow_left towerGrowth_le_two_pow n
    _ = (2 ^ n) ^ 19 := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- **The depth growth per level of a wait-complete Steane tower is at most `2 ^ 9`**:
`327 ≤ 512`. -/
theorem waitDepthGrowth_le_two_pow : 327 ≤ 2 ^ 9 := by norm_num

/-- **The depth growth over `n` levels of a wait-complete Steane tower** is at most
`(2 ^ n) ^ 9`. -/
theorem waitDepthGrowth_pow_le (n : ℕ) : 327 ^ n ≤ (2 ^ n) ^ 9 := by
  calc _ ≤ (2 ^ 9) ^ n := Nat.pow_le_pow_left waitDepthGrowth_le_two_pow n
    _ = (2 ^ n) ^ 9 := by rw [← pow_mul, ← pow_mul, mul_comm]

/-! ### The cubic base -/

/-- **The cubic base**: `m + (m + 1) (m + m²) = m³ + 2 m² + 2 m ≤ (m + 1) ³`. -/
theorem cube_base_le (m : ℕ) : m + (m + 1) * (m + m ^ 2) ≤ (m + 1) ^ 3 := by
  nlinarith

/-- **The base of a wait-complete tower is cubic**: a preparation with `q ≤ m` qubits and
`l ≤ m + m²` locations has at most `q + q l + l ≤ (m + 1) ³` qubits plus locations once every idle
qubit is completed by a wait location at every time step. -/
theorem waitBase_le {q l m : ℕ} (hq : q ≤ m) (hl : l ≤ m + m ^ 2) :
    q + q * l + l ≤ (m + 1) ^ 3 := by
  have h1 : q * l ≤ m * (m + m ^ 2) := Nat.mul_le_mul hq hl
  have := cube_base_le m
  nlinarith

/-! ### Pair and junction towers -/

/-- **The base of a pair tower against the block size**: `(2 N + 1) ³ ≤ 8 (N + 1) ³`. -/
theorem two_mul_add_one_pow_three_le (N : ℕ) : (2 * N + 1) ^ 3 ≤ 8 * (N + 1) ^ 3 := by
  have h : 2 * N + 1 ≤ 2 * (N + 1) := by omega
  calc (2 * N + 1) ^ 3 ≤ (2 * (N + 1)) ^ 3 := Nat.pow_le_pow_left h 3
    _ = 8 * (N + 1) ^ 3 := by ring

/-- **The budget of a pair tower**: a tower on `m = 2 N` output qubits, of base at most
`(2 N + 1) ³` and growth at most `X ^ 19`, has at most `8 (N + 1) ³ X ^ 19` qubits plus
locations. -/
theorem pairBudget_le {b k N X : ℕ} (hb : b ≤ (2 * N + 1) ^ 3) (hk : k ≤ X ^ 19) :
    b * k ≤ 8 * (N + 1) ^ 3 * X ^ 19 :=
  Nat.mul_le_mul (hb.trans (two_mul_add_one_pow_three_le N)) hk

/-- **The budget of a junction tower**: a pair-tower budget plus six (two qubits and four
locations) is at most `16 (N + 1) ³ X ^ 19` for `X ≥ 1`. -/
theorem junctionBudget_le {A N X : ℕ} (hA : A ≤ 8 * (N + 1) ^ 3 * X ^ 19) (hX : 1 ≤ X) :
    A + 6 ≤ 16 * (N + 1) ^ 3 * X ^ 19 := by
  have h1 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos N)
  have h2 : 1 ≤ X ^ 19 := Nat.one_le_pow _ _ hX
  have h3 : 1 ≤ (N + 1) ^ 3 * X ^ 19 := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (by omega))
  nlinarith

/-! ### Slot towers -/

/-- **The output count of a slot tower against the block size**: for `m = 2 N + s` with
`s ≤ X ^ 4` and `X ≥ 1`, `m + 1 ≤ 2 (N + 1) X ^ 4`. -/
theorem slot_succ_le {N s X : ℕ} (hs : s ≤ X ^ 4) (hX : 1 ≤ X) :
    2 * N + s + 1 ≤ 2 * (N + 1) * X ^ 4 := by
  have h : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  nlinarith

/-- **The budget of a slot tower**: a tower on `m = 2 N + s` output qubits with `s ≤ X ^ 4`, of
base at most `(m + 1) ³` and growth at most `X ^ 19`, has at most `8 (N + 1) ³ X ^ 31` qubits
plus locations, for `X ≥ 1`. -/
theorem slotBudget_le {b k N s X : ℕ} (hs : s ≤ X ^ 4) (hX : 1 ≤ X)
    (hb : b ≤ (2 * N + s + 1) ^ 3) (hk : k ≤ X ^ 19) :
    b * k ≤ 8 * (N + 1) ^ 3 * X ^ 31 := by
  have h : (2 * N + s + 1) ^ 3 ≤ (2 * (N + 1) * X ^ 4) ^ 3 :=
    Nat.pow_le_pow_left (slot_succ_le hs hX) 3
  calc b * k ≤ (2 * (N + 1) * X ^ 4) ^ 3 * X ^ 19 := Nat.mul_le_mul (hb.trans h) hk
    _ = 8 * (N + 1) ^ 3 * X ^ 31 := by ring

/-- **The budget of a slot tower with its tail**: a slot-tower budget plus a tail of `2 s + 3`
and at most `4 N` further locations is at most `16 (N + 1) ³ X ^ 31`, for `s ≤ X ^ 4` and
`X ≥ 1`. -/
theorem slotBudget_tail_le {A N s X : ℕ} (hA : A ≤ 8 * (N + 1) ^ 3 * X ^ 31) (hs : s ≤ X ^ 4)
    (hX : 1 ≤ X) : A + (2 * s + 3) + 4 * N ≤ 16 * (N + 1) ^ 3 * X ^ 31 := by
  have h4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  have h27 : 1 ≤ X ^ 27 := Nat.one_le_pow _ _ hX
  have hN : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hX31 : X ^ 4 ≤ X ^ 31 := Nat.pow_le_pow_right hX (by norm_num)
  have key : (N + 1) * X ^ 4 ≤ (N + 1) ^ 3 * X ^ 31 := Nat.mul_le_mul hN hX31
  nlinarith

/-! ### Depths -/

/-- **The depth of a pair tower**: with growth at most `X ^ 9` and at most `m + m²` locations
for `m = 2 N` output qubits, the depth bound `k (l + 1)` is at most `4 (N + 1) ² X ^ 9`. -/
theorem pairDepth_le {k l N X : ℕ} (hl : l ≤ 2 * N + (2 * N) ^ 2) (hk : k ≤ X ^ 9) :
    k * (l + 1) ≤ 4 * (N + 1) ^ 2 * X ^ 9 := by
  have h : l + 1 ≤ 4 * (N + 1) ^ 2 := by nlinarith
  calc k * (l + 1) ≤ X ^ 9 * (4 * (N + 1) ^ 2) := Nat.mul_le_mul hk h
    _ = 4 * (N + 1) ^ 2 * X ^ 9 := by ring

/-- **The depth of a slot tower**: with growth at most `X ^ 9` and at most `m + m²` locations
for `m = 2 N + s` output qubits, `s ≤ X ^ 4` and `X ≥ 1`, the depth bound `k (l + 1)` is at most
`4 (N + 1) ² X ^ 17`. -/
theorem slotDepth_le {k l N s X : ℕ} (hs : s ≤ X ^ 4) (hX : 1 ≤ X)
    (hl : l ≤ (2 * N + s) + (2 * N + s) ^ 2) (hk : k ≤ X ^ 9) :
    k * (l + 1) ≤ 4 * (N + 1) ^ 2 * X ^ 17 := by
  have h1 : l + 1 ≤ (2 * N + s + 1) ^ 2 := by nlinarith
  have h2 : (2 * N + s + 1) ^ 2 ≤ (2 * (N + 1) * X ^ 4) ^ 2 :=
    Nat.pow_le_pow_left (slot_succ_le hs hX) 2
  calc k * (l + 1) ≤ X ^ 9 * (2 * (N + 1) * X ^ 4) ^ 2 := Nat.mul_le_mul hk (h1.trans h2)
    _ = 4 * (N + 1) ^ 2 * X ^ 17 := by ring

/-- **A depth bound fits the location budget**: `4 (N + 1) ² X ^ a ≤ 16 (N + 1) ³ X ^ b` for
`a ≤ b` and `X ≥ 1`. -/
theorem depth_le_budget {N X a b : ℕ} (hab : a ≤ b) (hX : 1 ≤ X) :
    4 * (N + 1) ^ 2 * X ^ a ≤ 16 * (N + 1) ^ 3 * X ^ b := by
  have h1 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num)
  have h2 : X ^ a ≤ X ^ b := Nat.pow_le_pow_right hX hab
  have h3 : (N + 1) ^ 2 * X ^ a ≤ (N + 1) ^ 3 * X ^ b := Nat.mul_le_mul h1 h2
  calc 4 * (N + 1) ^ 2 * X ^ a = 4 * ((N + 1) ^ 2 * X ^ a) := by ring
    _ ≤ 16 * ((N + 1) ^ 3 * X ^ b) := by omega
    _ = 16 * (N + 1) ^ 3 * X ^ b := by ring

/-- **The depth of a slot tower with its two final steps fits the slot budget**:
`A ≤ 4 (N + 1) ² X ^ 17` gives `A + 2 ≤ 16 (N + 1) ³ X ^ 31` for `X ≥ 1`. -/
theorem slotDepth_add_two_le_budget {A N X : ℕ} (hA : A ≤ 4 * (N + 1) ^ 2 * X ^ 17)
    (hX : 1 ≤ X) : A + 2 ≤ 16 * (N + 1) ^ 3 * X ^ 31 := by
  have h1 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num)
  have h2 : X ^ 17 ≤ X ^ 31 := Nat.pow_le_pow_right hX (by norm_num)
  have h3 : (N + 1) ^ 2 * X ^ 17 ≤ (N + 1) ^ 3 * X ^ 31 := Nat.mul_le_mul h1 h2
  have h4 : 1 ≤ (N + 1) ^ 2 * X ^ 17 := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by positivity) (by positivity))
  nlinarith

end SingleShotSpace
