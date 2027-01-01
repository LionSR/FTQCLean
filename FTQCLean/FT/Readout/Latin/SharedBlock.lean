/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.SharingClock
import FTQCLean.Stabilizer.CheckCost.LatinSquare.DeadlineBlocks

/-!
# Exact costs for an arbitrary subset of the shared squares

The number of squares is allowed to vary independently of the
number of slopes, so the payload can be tuned to within `b²`.
For the last few logical qubits use an ordinary three-batch
construction, which needs no added copies.
-/

open Finset StabCode Symp.Checks.Latin.Sharing

namespace PauliReadout.Shared

variable {b z h l k : ℕ}

/-- Number of rows before extracting a basis. -/
def rows (b z : ℕ) := 3 * period z * b

/-- Physical sites in a selection of `l` squares. -/
def length (b l : ℕ) := l * (b ^ 2 + 1)

/-- All available square addresses. -/
def tiles (z : ℕ) := 3 * z * period z

/-- Payload after paying for all rows. -/
def capacity (b z : ℕ) := length b (tiles z) - rows b z

/-- Extra copying gates. -/
def extra (b z : ℕ) := rows b z * (z - 1)

/-- Gate excess above length plus twice the payload. -/
def price (b z l : ℕ) := 3 * l * (b - 1) + rows b z + rows b z * z

theorem controls (b : ℕ) (hz : 1 ≤ z) : rows b z + extra b z = rows b z * z := by
  unfold extra
  have := congrArg (rows b z * ·) (show 1 + (z - 1) = z by omega)
  rwa [mul_add, mul_one] at this

theorem price_eq (hb : 1 ≤ b) (hz : 1 ≤ z) (hl : rows b z ≤ length b l) :
    l * (3 * b * (b + 1)) + extra b z =
      length b l + 2 * (length b l - rows b z) + price b z l := by
  have he : 3 * l * (b - 1) + 3 * l = 3 * l * b := by
    have := congrArg (3 * l * ·) (show b - 1 + 1 = b by omega)
    rwa [mul_add, mul_one] at this
  have hc := controls b hz
  unfold price
  have hm : l * (3 * b * (b + 1)) + 3 * l = 3 * length b l + 3 * l * b := by
    unfold length
    ring
  omega

/-- Use `l` of the available squares. Removing entire squares
does not change either the commutations or the crossing parity. -/
theorem selection (hb : 2 ≤ b) (hz : 1 ≤ z) (hc : z ≤ 2 ^ h)
    (hl : l ≤ tiles z) (hr : rows b z ≤ length b l) :
    Paced.Fits (length b l - rows b z) h (3 * (b + 1)) (rows b z)
      (extra b z) (price b z l) := by
  let : NeZero b := ⟨by omega⟩
  let : NeZero z := ⟨by omega⟩
  let : Nontrivial (Fin b) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have he : Fintype.card (Square z) = tiles z := by
    simp [Square, Band, Slope, tiles]
  let p : Fin l ↪ Square z :=
    (Fin.castLEEmb hl).trans (Fintype.equivFinOfCardEq he).symm.toEmbedding
  obtain ⟨S, M, hm, hd, _, hv⟩ := (separate (X := Fin b) p).realize (commute p)
  have hn : Fintype.card (Sites l (Fin b)) = length b l := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Symp.Checks.Latin.site_card,
      Fintype.card_fin, mul_one]
    rfl
  have hcard : Fintype.card (Rows z (Fin b)) = rows b z := by
    rw [Fintype.card_prod, Symp.Checks.Latin.row_card, mul_one, Fintype.card_fin,
      Fintype.card_fin]
    unfold rows
    ring
  refine ⟨length b l, by omega, Paced.of_span (clock p b hc) hn ?_ hd ?_
    (Symp.Checks.Latin.Sharing.copies (b := b) p hc).le ?_⟩
  · rw [hm.hat_eq, funext hv]
  · have hh := S.rank_add_numLogical
    have hrank := hm.rank_le_card
    rw [hn] at hh
    rw [hcard] at hrank
    omega
  rw [work, Fintype.card_fin, Symp.Checks.Latin.Sharing.copies]
  exact (price_eq (by omega) hz hr).le

/-- A tail requiring no fanout. -/
theorem tail (h k : ℕ) (hb : 4 ≤ b) :
    let a := b - 3
    let m := k / (a * (a + 1))
    let t := (k % (a * (a + 1))).sqrt
    Paced.Fits k h (3 * (b + 1))
      (m * (3 * a + 5) + (3 * t + 5 * (2 * t).sqrt + 14)) 0
      (m * (8 * a + 10) + (8 * t + 12 * (2 * t).sqrt + 30)) := by
  obtain ⟨n, hn, hv⟩ := Batched.Fits.fill k (show 1 ≤ b - 3 by omega)
  rw [show b - 3 + 4 = b + 1 by omega] at hv
  exact ⟨n, hn, Paced.batches hv (by omega)⟩

/-- A remainder of at most `b²` uses at most one full
three-batch block and two smaller blocks. -/
theorem small (h : ℕ) (hb : 9 ≤ b) (hk : k ≤ b ^ 2) :
    Paced.Fits k h (3 * (b + 1)) (9 * b) 0 (22 * b) := by
  let a := b - 3
  let m := k / (a * (a + 1))
  let t := (k % (a * (a + 1))).sqrt
  have ha : 6 ≤ a := by unfold a; omega
  have he : b = a + 3 := by unfold a; omega
  have hm : m ≤ 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < a * (a + 1))).mpr
    rw [he] at hk
    nlinarith
  have ht : t ≤ a := by
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    exact (Nat.mod_lt _ (by positivity : 0 < a * (a + 1))).trans_le
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hi : 2 * (2 * t).sqrt ≤ b := by
    have := Nat.sqrt_le' (2 * t)
    nlinarith
  apply (tail h k (by omega : 4 ≤ b)).mono _ le_rfl
  · have := Nat.mul_le_mul_right (8 * a + 10) hm
    change m * (8 * a + 10) + (8 * t + 12 * (2 * t).sqrt + 30) ≤ 22 * b
    omega
  have := Nat.mul_le_mul_right (3 * a + 5) hm
  change m * (3 * a + 5) + (3 * t + 5 * (2 * t).sqrt + 14) ≤ 9 * b
  omega

/-- The most squares fitting the nominal budget. -/
def count (b z k : ℕ) := (k + rows b z) / (b ^ 2 + 1)

/-- All squares needed for `k` except for a short final section.
The estimates keep the actual number `count b z k`. -/
theorem partial_block (hb : 9 ≤ b) (hz : 1 ≤ z) (hc : z ≤ 2 ^ h) (hk : k ≤ capacity b z) :
    Paced.Fits k h (3 * (b + 1)) (rows b z + 9 * b) (extra b z)
      (price b z (count b z k) + 22 * b) := by
  by_cases hk' : k ≤ b ^ 2
  · exact (small h hb hk').mono (by omega) (by omega) (by omega)
  let l := count b z k
  let r := rows b z
  let t := (k + r) % (b ^ 2 + 1)
  have ht : t ≤ b ^ 2 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have he : length b l + t = k + r := Nat.div_add_mod' (k + r) (b ^ 2 + 1)
  have hr : r ≤ length b l := by omega
  have hl : l ≤ tiles z := by
    unfold capacity at hk
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b ^ 2 + 1)
    change length b l ≤ length b (tiles z)
    unfold r at *
    omega
  have hp := (selection (by omega : 2 ≤ b) hz hc hl hr).add (small h hb ht) (by omega)
  rw [show length b l - r + t = k by omega, add_zero] at hp
  exact hp

end PauliReadout.Shared
