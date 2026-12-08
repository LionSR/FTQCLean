/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Threshold

/-!
# The concatenation level and the overhead for a code correcting `t` errors

One level of encoding by exRecs of at most `A` locations turns the noise rate `p` into
`C(A, t + 1) p ^ (t + 1)` (`FT.levelReduces_ofExRec`). With the threshold
`p_th = C(A, t + 1) ^ (-1/t)`, that is `C(A, t + 1) p_th ^ t = 1`, the recursion reads
`p_L = p_th (p_{L-1} / p_th) ^ (t + 1)`, and its solution is `p_L = p_th (p / p_th) ^ ((t+1)^L)`
(`FT.iterate_eq_pth_mul_div_pow`). The outcome distribution of the level `L` simulation of a
circuit of `T` locations is then within `T p_th (p / p_th) ^ ((t+1)^L)` of the ideal one, and
the accuracy `ε` is reached as soon as `(t + 1) ^ L ≥ log (T p_th / ε) / log (p_th / p)`. If one
level multiplies the number of locations by at most `B` (for instance `B = n` qubits per block
and gadgets of bounded size), the level reaching accuracy `ε` has at most
`B x ^ (log_{t+1} B)` times the locations of the original circuit, with
`x = max 1 (log (T p_th / ε) / log (p_th / p))`: a polylogarithmic overhead.

**Local fix (Part 3, §1.3, number of levels and overhead).** The notes require
`(t + 1) ^ L ≥ log T / log (p / p_th)`: the target accuracy `ε` is missing, and `log (p / p_th)`
is negative below the threshold; the condition is `(t + 1) ^ L ≥ log (T p_th / ε) /
log (p_th / p)`. The notes then state a multiplicative overhead `log T / log (p / p_th)`, with
`n^{(t+1)^L}` final qubits; the number of qubits after `L` levels of a code of length `n` is
`n ^ L` per logical qubit, which is `((t + 1) ^ L) ^ (log_{t+1} n)`, so the overhead is the
power `log_{t+1} n` of that ratio, polylogarithmic in `T / ε` rather than linear in it.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3 (the recursion for `p_L`, the
threshold `p_th`, the bound `δ_TV ≤ p_L T` and the number of levels).

## Main statements

* `FT.mul_rpow_neg_one_div_pow`: `p_th = c ^ (-1/t)` satisfies `c p_th ^ t = 1`.
* `FT.iterate_eq_pth_mul_div_pow`: the solution of the recursion.
* `FT.exists_advNoise_zero_rate_le_pth`: the effective rate after `L` levels.
* `FT.totalVariationDistance_out_ideal_le_pth`: the accuracy after `L` levels.
* `FT.totalVariationDistance_out_ideal_le_of_pow_ge`: the number of levels reaching accuracy `ε`.
* `FT.exists_level_totalVariationDistance_le_and_card_le_pth`: accuracy `ε` with polylogarithmic
  overhead.
-/

open Finset

namespace FT

/-- The threshold `p_th = c ^ (-1/t)` of the notes satisfies `c p_th ^ t = 1`
(Trivedi, NAT3045 (2026), Part 3, §1.3, with `c = C(A, t + 1)`). -/
theorem mul_rpow_neg_one_div_pow {c : ℝ} (hc : 0 < c) {t : ℕ} (ht : t ≠ 0) :
    c * (c ^ (-(1 : ℝ) / t)) ^ t = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ht),
    Real.rpow_neg_one, mul_inv_cancel₀ hc.ne']

/-- **The solution of the recursion** `p_L = p_th (p_{L-1} / p_th) ^ (t + 1)`: if
`c p_th ^ t = 1`, the `L`-th iterate of `q ↦ c q ^ (t + 1)` at `p` is
`p_th (p / p_th) ^ ((t + 1) ^ L)` (Trivedi, NAT3045 (2026), Part 3, §1.3). -/
theorem iterate_eq_pth_mul_div_pow {c pth : ℝ} {t : ℕ} (hpth : pth ≠ 0) (h : c * pth ^ t = 1)
    (p : ℝ) (L : ℕ) :
    (fun q : ℝ => c * q ^ (t + 1))^[L] p = pth * (p / pth) ^ ((t + 1) ^ L) := by
  have hc : c * p ^ t = (p / pth) ^ t := by
    rw [div_pow, eq_div_iff (pow_ne_zero t hpth), mul_right_comm, h, one_mul]
  rw [iterate_mul_pow, hc, ← pow_mul, ← mul_sum_range_pow_add_one t L, pow_succ]
  field_simp

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- **The effective rate after `L` levels** (Trivedi, NAT3045 (2026), Part 3, §1.3). If every
level of a tower reduces the rate `q ≤ p` to `c q ^ (t + 1)`, with `c p_th ^ t = 1` and
`0 ≤ p ≤ p_th`, then noise of rate `p` on the level `L` is simulated on the original circuit by
noise of rate at most `p_L = p_th (p / p_th) ^ ((t + 1) ^ L)`. -/
theorem exists_advNoise_zero_rate_le_pth (N : ∀ k, NoisyCircuit (Loc k) Out) {c pth p : ℝ}
    {t : ℕ} (hpth : 0 < pth) (h : c * pth ^ t = 1) (hp : 0 ≤ p) (hpp : p ≤ pth)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    (L : ℕ) (ν : AdvNoise (N L) I) (hν : ∀ l, ν.rate l ≤ p) :
    ∃ ν₀ : AdvNoise (N 0) I, ν₀.out = ν.out ∧ ∀ l, ν₀.rate l ≤ pth * (p / pth) ^ ((t + 1) ^ L) := by
  have hc : 0 ≤ c := by
    have : c = (pth ^ t)⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [this]; positivity
  have hθ : c * p ^ t ≤ 1 :=
    h ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpp t) hc
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_of_levelReduces N hc L hp hθ hred ν hν
  refine ⟨ν₀, hout, fun l => (hrate l).trans_eq ?_⟩
  rw [← iterate_mul_pow, iterate_eq_pth_mul_div_pow hpth.ne' h]

/-- **The accuracy after `L` levels** (Trivedi, NAT3045 (2026), Part 3, §1.3): under the
hypotheses of `exists_advNoise_zero_rate_le_pth`, the outcome distribution of the level `L` is
within `T p_th (p / p_th) ^ ((t + 1) ^ L)` of the ideal one, `T` the number of locations of the
original circuit (`δ_TV ≤ p_L T`). -/
theorem totalVariationDistance_out_ideal_le_pth [Fintype (Loc 0)]
    (N : ∀ k, NoisyCircuit (Loc k) Out)
    {c pth p : ℝ} {t : ℕ} (hpth : 0 < pth) (h : c * pth ^ t = 1) (hp : 0 ≤ p) (hpp : p ≤ pth)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    (L : ℕ) (ν : AdvNoise (N L) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤
      Fintype.card (Loc 0) * (pth * (p / pth) ^ ((t + 1) ^ L)) := by
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_rate_le_pth N hpth h hp hpp hred L ν hν
  rw [← hout]
  exact ν₀.totalVariationDistance_out_ideal_le_card_mul hrate

/-- **The number of levels** (Trivedi, NAT3045 (2026), Part 3, §1.3, in corrected form): below
the threshold, `0 < p < p_th`, the accuracy `ε > 0` is reached at every level `L` with
`(t + 1) ^ L ≥ log (T p_th / ε) / log (p_th / p)`.

**Local fix (Part 3, §1.3):** the notes write `(t + 1) ^ L ≥ log T / log (p / p_th)`, without
`ε` and with a negative denominator; see the module docstring. -/
theorem totalVariationDistance_out_ideal_le_of_pow_ge [Fintype (Loc 0)]
    (N : ∀ k, NoisyCircuit (Loc k) Out)
    {c pth p : ℝ} {t : ℕ} (hpth : 0 < pth) (h : c * pth ^ t = 1) (hp : 0 < p) (hpp : p < pth)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    {ε : ℝ} (hε : 0 < ε) {L : ℕ}
    (hL : Real.log (Fintype.card (Loc 0) * pth / ε) / Real.log (pth / p) ≤ ((t + 1) ^ L : ℕ))
    (ν : AdvNoise (N L) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤ ε := by
  refine (totalVariationDistance_out_ideal_le_pth N hpth h hp.le hpp.le hred L ν hν).trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card (Loc 0)) with hT | hT
  · simp [hT, hε.le]
  have hT' : (0 : ℝ) < Fintype.card (Loc 0) := Nat.cast_pos.mpr hT
  have hx0 : 0 < p / pth := div_pos hp hpth
  have hx1 : p / pth < 1 := (div_lt_one hpth).mpr hpp
  have hδ : 0 < ε / (Fintype.card (Loc 0) * pth) := div_pos hε (mul_pos hT' hpth)
  have hlog : Real.log (ε / (Fintype.card (Loc 0) * pth)) / Real.log (p / pth) =
      Real.log (Fintype.card (Loc 0) * pth / ε) / Real.log (pth / p) := by
    rw [← neg_div_neg_eq, ← Real.log_inv, ← Real.log_inv, inv_div, inv_div]
  have hpow : (p / pth) ^ ((t + 1) ^ L) ≤ ε / (Fintype.card (Loc 0) * pth) :=
    pow_le_of_log_div_log_le hx0 hx1 hδ (by rw [hlog]; exact hL)
  calc (Fintype.card (Loc 0) : ℝ) * (pth * (p / pth) ^ ((t + 1) ^ L))
      ≤ Fintype.card (Loc 0) * (pth * (ε / (Fintype.card (Loc 0) * pth))) := by gcongr
    _ = ε := by field_simp

/-- **Accuracy `ε` with polylogarithmic overhead** (Trivedi, NAT3045 (2026), Part 3, §1.3, in
corrected form). Let every level of a tower reduce the rate `q ≤ p` to `c q ^ (t + 1)`, with
`t ≥ 1`, `c p_th ^ t = 1` and `0 < p < p_th`, and multiply the number of locations by at most
`B ≥ 1`. Then for every `ε > 0` some level is within `ε` of the ideal outcome distribution under
every noise of rate `p`, and has at most `B x ^ (log_{t+1} B)` times the `T` locations of the
original circuit, where `x = max 1 (log (T p_th / ε) / log (p_th / p))`.

**Local fix (Part 3, §1.3):** the notes state the overhead as the ratio of logarithms itself;
see the module docstring. -/
theorem exists_level_totalVariationDistance_le_and_card_le_pth [∀ k, Fintype (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) {c pth p : ℝ} {t : ℕ} (ht : 1 ≤ t) (hpth : 0 < pth)
    (h : c * pth ^ t = 1) (hp : 0 < p) (hpp : p < pth)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ B * Fintype.card (Loc k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, (∀ ν : AdvNoise (N L) I, (∀ l, ν.rate l ≤ p) →
        totalVariationDistance ν.out (N 0).ideal ≤ ε) ∧
      (Fintype.card (Loc L) : ℝ) ≤ B *
        max 1 (Real.log (Fintype.card (Loc 0) * pth / ε) / Real.log (pth / p))
          ^ Real.logb (t + 1) B * Fintype.card (Loc 0) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x =
      max 1 (Real.log (Fintype.card (Loc 0) * pth / ε) / Real.log (pth / p)) := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : 1 ≤ x := hx ▸ le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hb : (1 : ℝ) < t + 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  refine ⟨⌈Real.logb (t + 1) x⌉₊, fun ν hν => ?_, ?_⟩
  · refine totalVariationDistance_out_ideal_le_of_pow_ge N hpth h hp hpp hred hε ?_ ν hν
    calc Real.log (Fintype.card (Loc 0) * pth / ε) / Real.log (pth / p) ≤ x :=
          hx ▸ le_max_right _ _
      _ = ((t : ℝ) + 1) ^ Real.logb (t + 1) x := (Real.rpow_logb (by linarith) hb.ne' hx0).symm
      _ ≤ ((t : ℝ) + 1) ^ ((⌈Real.logb (t + 1) x⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
      _ = (((t + 1) ^ ⌈Real.logb (t + 1) x⌉₊ : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; push_cast; ring
  · have h1 : (Fintype.card (Loc ⌈Real.logb (t + 1) x⌉₊) : ℝ)
        ≤ (B : ℝ) ^ ⌈Real.logb (t + 1) x⌉₊ * Fintype.card (Loc 0) := by
      exact_mod_cast card_loc_le_pow_mul hB ⌈Real.logb (t + 1) x⌉₊
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact pow_natCeil_logb_le hb (by exact_mod_cast hB1) hx1

end FT
