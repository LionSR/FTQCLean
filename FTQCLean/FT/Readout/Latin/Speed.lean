/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Fast

/-!
# Exact absolute latency at sublinear check count

For `n = b^(2u)`, `b = 2^e` and a redundancy budget of `3ub`,
the minimum is `(2u-1)e + 3u - ⌊log₂(3u)⌋` layers for large
enough `e`. Allowing more controls than sites never improves it.
The finite certificates include the number of controls needed.
-/

open StabCode

namespace PauliReadout.Latin

variable {u p e : ℕ}

/-- Half-row capacity at the cut, in units of `2b` data gates. -/
def groups (u p e : ℕ) := 2 ^ ((2 * u - 2) * e - p - 1)

/-- Total control count, with all rounding done on individual groups. -/
def hardware (u p d e : ℕ) :=
  3 * u * 2 ^ e * (batches d (2 ^ p) (groups u p e) * (2 * 2 ^ e))

private theorem fast_pow (hu : 2 ≤ u) (hp : p < (2 * u - 2) * e) :
    let b := 2 ^ e
    let g := groups u p e
    2 * b * (b * (2 ^ p * g)) = b ^ (2 * u) ∧
    0 < (2 * u - 1) * e - p ∧ g * (2 * b) = 2 ^ ((2 * u - 1) * e - p) := by
  have he : (2 * u - 2) * e + e = (2 * u - 1) * e := by
    rw [← Nat.succ_mul, show (2 * u - 2).succ = 2 * u - 1 by omega]
  have hf : (2 * u - 1) * e + e = (2 * u) * e := by
    rw [← Nat.succ_mul, show (2 * u - 1).succ = 2 * u by omega]
  dsimp [groups]
  refine ⟨?_, by omega, ?_⟩
  · rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add, ← pow_mul, mul_comm e]
    congr 1
    omega
  · rw [← pow_succ', ← pow_add]
    congr 1
    omega

private theorem large_groups (hu : 2 ≤ u) (hp : p < e) : 2 ^ e ≤ groups u p e := by
  have h := Nat.mul_le_mul_right e (show 2 ≤ 2 * u - 2 by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem power_gap (hu : 2 ≤ u) (hp : p = Nat.log 2 (3 * u)) :
    2 ^ p < 3 * u ∧ 3 * u < 2 * 2 ^ p := by
  subst p
  refine ⟨(Nat.pow_log_le_self 2 (show 3 * u ≠ 0 by omega)).lt_of_ne fun h => ?_, ?_⟩
  · have hd : 3 ∣ 2 ^ Nat.log 2 (3 * u) := h.symm ▸ dvd_mul_right _ _
    exact absurd (Nat.prime_three.dvd_of_dvd_pow hd) (by decide)
  · rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _

/-- A complete range of deadlines, including large numbers of
data ticks. The criterion on the group count is vacuous once
the previous power of two is at least the data degree. -/
theorem dyadic_trade {d E : ℕ} (hu : 2 ≤ u) (hd : 3 * u ≤ d) (hv : 2 ^ p < d)
    (hv' : d < 2 * 2 ^ p) (hp : p < (2 * u - 2) * e)
    (hg : 2 ^ p < 3 * u → 3 * u * (3 * u - 1) ≤ (3 * u - 2 ^ p) * groups u p e)
    (he : allowance (3 * u * 2 ^ e) u ≤ E) :
    Trade ((2 ^ e) ^ (2 * u)) (3 * u * 2 ^ e) (3 * u) (2 ^ p) d
      ((2 * u - 1) * e - p + d) (hardware u p d e) E (2 * 2 ^ e) := by
  obtain ⟨h₁, h₂, h₃⟩ := fast_pow hu hp
  have h₀ : e ≠ 0 := by intro h; simp [h] at hp
  exact trade hu (by positivity) (dvd_pow_self _ h₀) hd hv hv' (by unfold groups; positivity)
    hg h₁ h₂ h₃ he

/-- New result. Exact fastest readout with growing `u`, with a
sufficient alphabet condition uniform in the degree. This also
prices any implementation meeting this absolute deadline. -/
theorem dyadic_fast (hu : 2 ≤ u) (hp : p = Nat.log 2 (3 * u)) (he : p + 5 * u ≤ e) :
    let b := 2 ^ e
    let a := 3 * u
    let v := 2 ^ p
    Fast (b ^ (2 * u)) (a * b) a v ((2 * u - 1) * e - p + a)
      (hardware u p a e) (27 ^ u * b ^ (2 * u - 1)) (2 * b) := by
  have hb : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) _
  obtain ⟨hv, hv'⟩ := power_gap hu hp
  have hi := Nat.le_mul_of_pos_left e (show 0 < 2 * u - 2 by omega)
  obtain ⟨h₁, h₂, h₃⟩ := fast_pow hu (show p < (2 * u - 2) * e by omega)
  have hg : 27 ^ u < 2 ^ (e - p) := by
    refine (Nat.pow_lt_pow_left (by decide : 27 < 2 ^ 5) (by omega : u ≠ 0)).trans_le ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine fast hu (by positivity) (dvd_pow_self _ (by omega)) hv hv' (by unfold groups; positivity)
    ?_ h₁ h₂ h₃ (allowance_latin (by omega) hb) ?_
  · have hl := latin_exp_dom u (by omega)
    have hr := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le e p)).trans
      ((large_groups hu (show p < e by omega)).trans
        (Nat.le_mul_of_pos_left _ (show 0 < 3 * u - 2 ^ p by omega)))
    have ht := Nat.mul_le_mul_left (3 * u) (Nat.sub_le (3 * u) 1)
    nlinarith
  · refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left _ (by omega))
    rw [← mul_assoc]
    have hh := Nat.mul_lt_mul_of_pos_left hg (show 0 < 2 ^ p by positivity)
    rw [← pow_add, Nat.add_sub_of_le (by omega : p ≤ e)] at hh
    have ht := Nat.mul_lt_mul_of_pos_right hh (show 0 < (2 ^ e) ^ (2 * u - 1) by positivity)
    rwa [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * u)] at ht

/-- The six-incidence construction with any admissible deadline
through `p = 2e - 1`. -/
theorem six_trade {d : ℕ} (he : 5 ≤ e) (hd : 6 ≤ d) (hv : 2 ^ p < d)
    (hv' : d < 2 * 2 ^ p) (hp : p < 2 * e) :
    let b := 2 ^ e
    Trade (b ^ 4) (6 * b) 6 (2 ^ p) d (3 * e - p + d) (hardware 2 p d e)
      (18 * b ^ 3 + 9 * b ^ 2 + 43 * b + 2) (2 * b) := by
  refine dyadic_trade (by decide : 2 ≤ 2) hd hv hv' hp ?_ (allowance_six (by positivity)).le
  intro h
  have hl : p < e := by
    by_contra! hn
    have hi : 32 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) (he.trans hn)
    omega
  have hi := large_groups (by decide : 2 ≤ 2) hl
  have hb : 32 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  exact (show 30 ≤ groups 2 p e by omega).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- **Six incidences.** For `b ≥ 64` a power of two, a block of `b⁴`
sites with at least `b⁴-6b` logical qubits takes exactly `3 log₂ b + 4`
layers at the optimal width. We use `12b² ⌈3b²/40⌉` controls. -/
theorem six_fast (he : 6 ≤ e) :
    let b := 2 ^ e
    Fast (b ^ 4) (6 * b) 6 4 (3 * e + 4) (hardware 2 2 6 e)
      (18 * b ^ 3 + 9 * b ^ 2 + 43 * b + 2) (2 * b) := by
  dsimp
  have hb : 64 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hg := large_groups (by decide : 2 ≤ 2) (show 2 < e by omega)
  obtain ⟨h₁, h₂, h₃⟩ := fast_pow (by decide : 2 ≤ 2) (show 2 < 2 * e by omega)
  rw [← allowance_six (by positivity : 0 < 2 ^ e), show 3 * e + 4 = 3 * e - 2 + 6 by omega]
  refine fast (by decide : 2 ≤ 2) (by positivity) (dvd_pow_self _ (by omega))
    (by decide : 4 < 6) (by decide) (by unfold groups; positivity) ?_ h₁ h₂ h₃ le_rfl ?_
  · change 30 ≤ 2 * groups 2 2 e
    omega
  · have ht := allowance_six_le (show 13 ≤ 2 ^ e by omega)
    change 4 * allowance (6 * 2 ^ e) 2 < 2 * (2 ^ e) ^ 4
    have hl := Nat.mul_lt_mul_of_pos_right (show 38 < 2 ^ e by omega)
      (show 0 < (2 ^ e) ^ 3 by positivity)
    linarith

end PauliReadout.Latin
