/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.Tower

/-!
# The exRec bound of Yamasaki–Koashi

Yamasaki and Koashi (arXiv:2207.08826v3, `main_file.tex` lines 2178–2225, eq. `exrec_bound`)
bound the number of level-`(l-1)` locations of a level-`l` extended rectangle by
`[8 (N_{r_l} + 8) + 4 (N_{r_{l+1}} + 8) (3 N_{r_l} + 2)] G(l)`, where `G(l) = poly(N_{r_l})` is the
largest depth of a level-`l` gadget, and conclude `A(l) ≤ 2^{α l}` (eq. `A_n`) for the number
`A(l)` of pairs of locations. For `r_l = l + 2` and `G(l) ≤ a N_{r_l}^b` this holds with
`α = 6 (log₂ (70 a) + b + 2)`: the bracket is at most `70 · 4^{l+2}`.

**Scope restriction (Yamasaki–Koashi, exRec count):** the count of locations of an exRec
(registers per gadget, error-correction gadgets per period, depth `G(l)`) is a hypothesis; the
source's gadgets are not constructed. Documented in
`docs/paper-gaps/yamasaki_koashi_general_threshold.tex`.

## Main statements

* `FTQCLean.Tower.ykExRecFactor_mul_le`: the printed count is at most `70 a 2^{(b+2)(l+2)}`.
* `FTQCLean.Tower.choose_two_le_of_ykExRec`: `A(l) ≤ 2^{α l}`, `α = 6 (log₂ (70 a) + b + 2)`.
-/

open ConcatRate

namespace FTQCLean.Tower

/-- The bracket `8 (N_{r_l} + 8) + 4 (N_{r_{l+1}} + 8) (3 N_{r_l} + 2)` of Yamasaki–Koashi's
exRec bound (arXiv:2207.08826v3, eq. `exrec_bound`) for `r_l = l + 2`. -/
def ykExRecFactor (l : ℕ) : ℕ :=
  8 * (hammingN (l + 2) + 8) + 4 * (hammingN (l + 3) + 8) * (3 * hammingN (l + 2) + 2)

/-- The bracket of the exRec bound is at most `70 · 4^{l+2}`, and with `G ≤ a N_{r_l}^b` the
count `[…] G` is at most `70 a 2^{(b+2)(l+2)}` (Yamasaki–Koashi, arXiv:2207.08826v3,
eq. `exrec_bound` and `G(l) = O(poly(N_{r_l}))`). -/
theorem ykExRecFactor_mul_le {a b l G : ℕ} (hG : G ≤ a * hammingN (l + 2) ^ b) :
    ykExRecFactor l * G ≤ 70 * a * 2 ^ ((b + 2) * (l + 2)) := by
  set P := 2 ^ (l + 2) with hP
  have hP4 : 4 ≤ P := by
    rw [hP, pow_add]
    have := Nat.one_le_two_pow (n := l)
    omega
  have hN1 : hammingN (l + 2) ≤ P := by rw [hammingN]; omega
  have hN2 : hammingN (l + 3) ≤ 2 * P := by
    rw [hammingN, show l + 3 = (l + 2) + 1 by ring, pow_succ]
    omega
  have hfac : ykExRecFactor l ≤ 70 * P ^ 2 := by
    unfold ykExRecFactor
    have h1 : 8 * (hammingN (l + 2) + 8) ≤ 8 * (P + 8) := by omega
    have h2 : (hammingN (l + 3) + 8) * (3 * hammingN (l + 2) + 2) ≤ (2 * P + 8) * (3 * P + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hGP : G ≤ a * P ^ b := hG.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN1 b))
  calc ykExRecFactor l * G ≤ 70 * P ^ 2 * (a * P ^ b) := Nat.mul_le_mul hfac hGP
    _ = 70 * a * P ^ (b + 2) := by ring
    _ = 70 * a * 2 ^ ((b + 2) * (l + 2)) := by rw [hP, ← pow_mul, mul_comm (l + 2)]

/-- **`A(l) ≤ 2^{α l}`** (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `A_n`, from eq. `exrec_bound`
and `G(l) = O(poly(N_{r_l}))`, lines 2178–2225). If a level-`l` exRec, `l ≥ 1`, has at most
`[8 (N_{r_l} + 8) + 4 (N_{r_{l+1}} + 8) (3 N_{r_l} + 2)] G` locations with `G ≤ a N_{r_l}^b`,
`a ≥ 1`, `r_l = l + 2`, then the number of pairs of its locations is at most `2^{α l}` with
`α = 6 (log₂ (70 a) + b + 2)`. -/
theorem choose_two_le_of_ykExRec {a b l G S : ℕ} (ha : 1 ≤ a) (hl : 1 ≤ l)
    (hG : G ≤ a * hammingN (l + 2) ^ b) (hS : S ≤ ykExRecFactor l * G) :
    (S.choose 2 : ℝ) ≤ (2 : ℝ) ^ (6 * (Real.logb 2 (70 * a) + (b + 2)) * l) := by
  have h70 : (1 : ℝ) ≤ 70 * a := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  refine choose_two_le_two_rpow_of_le_mul_two_rpow h70 (by positivity) hl ?_
  have hS' : S ≤ 70 * a * 2 ^ ((b + 2) * (l + 2)) := hS.trans (ykExRecFactor_mul_le hG)
  have hcast : (2 : ℝ) ^ (((b : ℝ) + 2) * ((l : ℝ) + 2)) = ((2 ^ ((b + 2) * (l + 2)) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    push_cast
    ring_nf
  rw [hcast]
  exact_mod_cast hS'

end FTQCLean.Tower
