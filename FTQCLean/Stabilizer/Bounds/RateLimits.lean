/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.Counting
import FTQCLean.Stabilizer.Bounds.GilbertVarshamovEntropy
import FTQCLean.Quantum.Code.Enumerators.Singleton
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rates of quantum codes at fixed distance and at fixed relative distance

Three remarks on the trade-off between the number `k` of encoded qubits, the block length `n` and
the distance.

* A code that detects a single error needs more physical than logical qubits: `k + 2 ≤ n`
  (`QCode.lt_card_of_distGE_two`).
* For a fixed distance the rate can be brought as close to one as desired: for every `d` and
  `ε > 0` there is a stabilizer code of distance `d` and rate at least `1 - ε` on all sufficiently
  long blocks (`StabCode.exists_rate_ge_of_fixed_distance`).
* For a fixed fraction `δ` of the block length as distance there is a definite limit on the rate,
  `k / n ≤ 1 - 2 δ + 2 / n` by the quantum Singleton bound (`QCode.rate_le_of_relative_distance`),
  and codes with constant `k / n > 0` and constant `d / n > 0` exist for every block length
  (`StabCode.exists_good_family`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 2.6.

## Main statements

* `QCode.lt_card_of_distGE_two`
* `StabCode.exists_rate_ge_of_fixed_distance`
* `QCode.rate_le_of_relative_distance`
* `StabCode.exists_good_family`
-/

open Finset Module Filter Topology

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A code that encodes `k ≥ 1` qubits in `n` qubits and has distance at least two, that is,
detects every error on a single qubit, has `n ≥ k + 2`; in particular `n > k`. -/
theorem lt_card_of_distGE_two {Q : QCode (ι → F2)} {k : ℕ} (hk : 1 ≤ k)
    (hK : finrank ℂ Q = 2 ^ k) (h : DistGE Q 2) : k + 2 ≤ Fintype.card ι :=
  singleton_bound_pow (α := F2) (δ := 1) (by simp [ZMod.card]) hk (by rw [hK, ZMod.card]) h

/-- At a fixed relative distance the rate is bounded away from one: a code that encodes `k ≥ 1`
qubits in `n` qubits with distance at least `d ≥ 1`, `d ≥ δ n`, has rate at most
`1 - 2 δ + 2 / n`. -/
theorem rate_le_of_relative_distance {Q : QCode (ι → F2)} {k d : ℕ} {δ : ℝ} (hk : 1 ≤ k)
    (hK : finrank ℂ Q = 2 ^ k) (hd : 1 ≤ d) (h : DistGE Q d) (hδ : δ * Fintype.card ι ≤ d) :
    (k : ℝ) / Fintype.card ι ≤ 1 - 2 * δ + 2 / Fintype.card ι := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 := singleton_bound_pow (α := F2) (by simp [ZMod.card]) hk (by rw [hK, ZMod.card]) h
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have h2 : (k : ℝ) + 2 * e ≤ Fintype.card ι := by exact_mod_cast h1
  push_cast at hδ
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  nlinarith

end QCode

namespace StabCode

/-- The ball of radius less than `d` contains at most `d (3 n) ^ d` classes of errors for
`n ≥ 1`. -/
private theorem sum_choose_mul_pow_le {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ∑ j ∈ range d, n.choose j * 3 ^ j ≤ d * (3 * n) ^ d := by
  calc ∑ j ∈ range d, n.choose j * 3 ^ j ≤ ∑ _j ∈ range d, (3 * n) ^ d := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [mem_range] at hj
        calc n.choose j * 3 ^ j ≤ n ^ j * 3 ^ j := Nat.mul_le_mul_right _ (Nat.choose_le_pow n j)
          _ = (3 * n) ^ j := by rw [mul_pow, mul_comm]
          _ ≤ (3 * n) ^ d := Nat.pow_le_pow_right (by omega) hj.le
    _ = d * (3 * n) ^ d := by rw [sum_const, card_range, smul_eq_mul]

/-- **For a fixed number of corrected errors the rate can be made close to one.** For every
distance `d` and every `ε > 0`, for all sufficiently large `n` there is a stabilizer code on `n`
qubits with distance at least `d` whose number `k` of encoded qubits satisfies
`k ≥ (1 - ε) n` (Gottesman, Section 2.6). -/
theorem exists_rate_ge_of_fixed_distance (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ S : StabCode (Fin n), S.DistGE d ∧
      (1 - ε) * n ≤ (S.numLogical : ℝ) := by
  -- `m = ⌊η n⌋` generators, `η = min ε 1`, are enough: `d (3 n) ^ d ≤ 2 ^ m` eventually
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * ((2 : ℝ) ^ (-η)) ^ n) atTop (𝓝 0) := by
    have hr : |(2 : ℝ) ^ (-η)| < 1 := by
      rw [abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact tendsto_pow_const_mul_const_pow_of_abs_lt_one d hr
  have hev := hlim.eventually (gt_mem_nhds
    (show (0 : ℝ) < (2 * ((d : ℝ) * 3 ^ d + 1))⁻¹ by positivity))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hηn : (0 : ℝ) ≤ η * n := by positivity
  set m := ⌊η * n⌋₊ with hm
  have hmη : (m : ℝ) ≤ η * n := Nat.floor_le hηn
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := hmη.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hη1)
    exact_mod_cast this
  have hball : d * (3 * n) ^ d ≤ 2 ^ m := by
    have h1 : (2 : ℝ) ^ (η * n) ≤ 2 * 2 ^ m := by
      calc (2 : ℝ) ^ (η * n) ≤ 2 ^ ((m : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.lt_floor_add_one _).le
        _ = 2 * 2 ^ m := by
            rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, mul_comm]
    have h2 : ((2 : ℝ) ^ (-η)) ^ n * 2 ^ (η * n) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        show -η * n + η * n = 0 by ring, Real.rpow_zero]
    have hpos : (0 : ℝ) < 2 ^ (η * n) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : (n : ℝ) ^ d < (2 * ((d : ℝ) * 3 ^ d + 1))⁻¹ * 2 ^ (η * n) := by
      calc (n : ℝ) ^ d = (n : ℝ) ^ d * ((2 : ℝ) ^ (-η)) ^ n * 2 ^ (η * n) := by
            rw [mul_assoc, h2, mul_one]
        _ < _ := mul_lt_mul_of_pos_right hn hpos
    have hD : (0 : ℝ) < 2 * ((d : ℝ) * 3 ^ d + 1) := by positivity
    rw [inv_mul_eq_div, lt_div_iff₀ hD] at h3
    have h4 : ((d * (3 * n) ^ d : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      rw [mul_pow]
      have h5 : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
      nlinarith
    exact_mod_cast h4
  obtain ⟨S, hS, hd⟩ := exists_distGE_of_gilbertVarshamov (ι := Fin n) (k := n - m) (d := d)
    (by rw [Fintype.card_fin]; exact Nat.sub_le _ _) (by
      rw [Fintype.card_fin]
      calc 2 ^ (n - m) * ∑ j ∈ range d, n.choose j * 3 ^ j ≤ 2 ^ (n - m) * 2 ^ m :=
            Nat.mul_le_mul_left _ ((sum_choose_mul_pow_le hn1 d).trans hball)
        _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn])
  refine ⟨S, hd, ?_⟩
  rw [hS, Nat.cast_sub hmn]
  have hηε : η * n ≤ ε * n := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
  linarith

/-- **Good families of stabilizer codes exist.** There is a constant `c > 0` such that for all
sufficiently large `n` some stabilizer code on `n` qubits encodes at least `c n` qubits with
distance at least `c n` (Gottesman, Section 2.6). -/
theorem exists_good_family :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ (S : StabCode (Fin n)) (d : ℕ),
      c * n ≤ (S.numLogical : ℝ) ∧ c * n ≤ (d : ℝ) ∧ S.DistGE d := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : Tendsto (Real.qaryEntropy 4) (𝓝 0) (𝓝 0) := by
    have h := (Real.qaryEntropy_continuous (q := 4)).tendsto 0
    rwa [Real.qaryEntropy_zero] at h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually (gt_mem_nhds (show (0 : ℝ) < Real.log 2 / 2 by positivity)))
  refine ⟨min (r / 4) (1 / 4), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (⌈4 / r⌉₊))] with n hn
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hnr : 4 / r ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrn : 4 ≤ r * n := by rwa [div_le_iff₀ hr, mul_comm] at hnr
  set d := ⌈r / 4 * n⌉₊ with hd
  have hdn : (d : ℝ) < r / 2 * n := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ r / 4 * n by positivity)
    linarith
  have hx : Real.qaryEntropy 4 ((d : ℝ) / n) < Real.log 2 / 2 := by
    refine hball ?_
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hn0]
    nlinarith
  obtain ⟨S, hS, hdist⟩ := exists_distGE_of_qaryEntropy (ι := Fin n) (k := n / 2) (d := d) (by
    rw [Fintype.card_fin]
    have hk : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
    nlinarith [mul_le_mul_of_nonneg_right hk hl2.le, mul_lt_mul_of_pos_left hx hn0])
  refine ⟨S, d, ?_, ?_, hdist⟩
  · rw [hS]
    have h1 : (n : ℝ) ≤ 4 * (n / 2 : ℕ) := by exact_mod_cast (by omega : n ≤ 4 * (n / 2))
    calc min (r / 4) (1 / 4) * (n : ℝ) ≤ 1 / 4 * n :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le
      _ ≤ _ := by linarith
  · calc min (r / 4) (1 / 4) * (n : ℝ) ≤ r / 4 * n :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le
      _ ≤ _ := Nat.le_ceil _

end StabCode
