/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.InfHBG

/-!
# The parameters as functions of the level `l`

For `n = 6`, `Q = 16`: `K' = ⌊log₂(3l+10)⌋ + 1`, `T = 2·16^K'`, `K = ⌊log₆(2T)⌋ + 2`,
`B = 4T + 4`, `D = 6^K + 8T + 8`, `R = 4·6^l + 2T + 3`. All are polynomial in `l` except `R`.
-/

open Finset

namespace LakeInf

/-- `K'`: the level of the background construction. -/
def Kp (l : ℕ) : ℕ := Nat.log 2 (3 * l + 10) + 1

/-- `T = 2·16^K'`: the time by which the background is cleared. -/
def Tl (l : ℕ) : ℕ := 2 * 16 ^ Kp l

/-- `K`: the coarsening level. -/
def Kl (l : ℕ) : ℕ := Nat.log 6 (2 * Tl l) + 2

/-- `B`: the buffer width. -/
def Bl (l : ℕ) : ℕ := 4 * Tl l + 4

/-- `D`: the zone width. -/
def Dl (l : ℕ) : ℕ := 6 ^ Kl l + 8 * Tl l + 8

/-- `R`: the margin. -/
def Rl (l : ℕ) : ℕ := 4 * 6 ^ l + 2 * Tl l + 3

theorem two_pow_Kp_gt (l : ℕ) : 3 * l + 10 < 2 ^ Kp l := Nat.lt_pow_succ_log_self (by norm_num) _

theorem two_pow_Kp_le (l : ℕ) : 2 ^ Kp l ≤ 2 * (3 * l + 10) := by
  unfold Kp
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 (show 3 * l + 10 ≠ 0 by omega)
  omega

theorem Tl_le (l : ℕ) : Tl l ≤ 32 * (3 * l + 10) ^ 4 := by
  unfold Tl
  have h := two_pow_Kp_le l
  have : 16 ^ Kp l = (2 ^ Kp l) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [this]
  have := Nat.pow_le_pow_left h 4
  have h2 : (2 * (3 * l + 10)) ^ 4 = 16 * (3 * l + 10) ^ 4 := by ring
  omega

theorem six_pow_Kl_le (l : ℕ) : 6 ^ Kl l ≤ 72 * Tl l := by
  unfold Kl
  have h := Nat.pow_log_le_self 6 (show 2 * Tl l ≠ 0 by unfold Tl; positivity)
  rw [pow_add]; norm_num; omega

theorem two_Tl_lt (l : ℕ) : 2 * Tl l < 6 ^ (Kl l - 1) := by
  unfold Kl
  rw [show Nat.log 6 (2 * Tl l) + 2 - 1 = Nat.log 6 (2 * Tl l) + 1 by omega]
  exact Nat.lt_pow_succ_log_self (by norm_num) _

theorem one_le_Kl (l : ℕ) : 1 ≤ Kl l := by unfold Kl; omega

theorem C_ge_pow {n : ℕ} : ∀ k, 1 ≤ k → n ^ (k - 1) ≤ C n k
  | 0, h => by omega
  | k + 1, _ => by rw [C_succ, Nat.add_sub_cancel]; omega

theorem Tl_le_tau (l : ℕ) : Tl l ≤ tau 6 (Kl l) := by
  have h1 := two_Tl_lt l
  have h2 := C_ge_pow (n := 6) (Kl l) (one_le_Kl l)
  unfold tau; omega

theorem poly_lt_six_pow : ∀ l, 14 ≤ l → 2304 * (3 * l + 10) ^ 4 < 6 ^ l
  | l, hl => by
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ l hl ih =>
      have h : (3 * (l + 1) + 10) ^ 4 ≤ 6 * (3 * l + 10) ^ 4 := by
        have h1 : 10 * (3 * (l + 1) + 10) ≤ 13 * (3 * l + 10) := by omega
        have h2 := Nat.pow_le_pow_left h1 4
        rw [mul_pow, mul_pow] at h2
        generalize (3 * (l + 1) + 10) ^ 4 = X at *
        generalize (3 * l + 10) ^ 4 = Y at *
        norm_num at h2
        omega
      rw [show 6 ^ (l + 1) = 6 ^ l * 6 from pow_succ 6 l]; omega

end LakeInf
