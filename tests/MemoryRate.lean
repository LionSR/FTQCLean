/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.PauliLayer
import FTQCLean.FT.Memory.CheckBudget.Truncated
import FTQCLean.FT.Memory.BlockSize.Margin
import FTQCLean.FT.Memory.CheckBudget.Fraction
import FTQCLean.Quantum.Code.Qudit.VolumeDensity

/-!
# Whole-run reliability with one percent redundancy

A truncated collision estimate certifies 79,600 qubits per block.
Any reliable stabilizer memory in the model needs at least 57,200.
A simpler weighted-collision estimate gives 98,600.
The GV distance test with the exact factorial-moment count tail
requires at least 218,400 per block for the same rate and precision.
This last bound only concerns the stated design criterion.
-/

open StabCode StabCode.Memory IsLocalStochastic.Count Real

namespace MemoryRateTests

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]

private theorem small_tail :
    (10 : ℝ) ^ 12 * (sharp 98600 59 (1 / 10000) +
      max (√(1 / 10000) / 3) (1700 * (1 / 10000)) ^ 58) ≤ 1 / 2 ^ 40 := by
  have ht := sharp_tilt (by decide : 1 ≤ 59) (by decide : 59 ≤ 98600)
    (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num) (by norm_num : (0 : ℝ) ≤ 5)
    (b := 50) (by norm_num)
  have hl : √(1 / 10000) / 3 ≤ 1700 * (1 / 10000) := by
    rw [div_le_iff₀ (by norm_num),sqrt_le_iff]
    norm_num
  rw [max_eq_right hl]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left ht _) (by positivity)) ?_
  norm_num

/-- A single code with the stated payload and whole-register risk. -/
theorem fits (block : J → B) (hJ : Fintype.card J = 10 ^ 12) :
    ∃ (S : StabCode (Fin 98600)) (M : Fin S.rank → Pauli (Fin 98600)),
      S.IsBasis M ∧ S.rank = 986 ∧ S.numLogical = 97614 ∧
      Reliable S M block (1 / 10000) (1 / 2 ^ 40) := by
  obtain ⟨S,M,hM,hr,h⟩ := collision_code (J := J) (B := B) (by decide : 1 < 1700)
    (by decide : 17 < 1700) (by decide : 1 ≤ 58) (by decide)
  have hn := S.rank_add_numLogical
  rw [Fintype.card_fin] at hn
  refine ⟨S,M,hM,hr,by omega,(h block _ (by norm_num) (by norm_num)).mono ?_⟩
  rw [hJ,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  exact small_tail

set_option exponentiation.threshold 1024 in
/-- Restrict the pair count to errors of weight at most 52 and
charge both orientations to the same failed error. -/
theorem truncated (block : J → B) (hJ : Fintype.card J = 10 ^ 12) :
    Stores 79600 78804 block (1 / 10000) (1 / 2 ^ 40) := by
  have hz : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have hp : (1 / 100 : ℝ) ^ 2 = 1 / 10000 := by norm_num
  rw [← hp]
  refine stores_of_partialBall block (by decide) (s := 52) (by decide) hz (by norm_num) ?_
  have hv := partialBall_le hz (by norm_num : (0 : ℝ) ≤ 1 / 45) (by norm_num)
    (n := 79600) (s := 52) (by norm_num)
  have ht := sharp_factorial (by decide : 53 ≤ 79600) (by decide : 46 ≤ 53)
    (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num)
  rw [hp,hJ]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add ht (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (partialBall_nonneg _ _ hz) hv 2)
      (by positivity : (0 : ℝ) ≤ 2 ^ (79600 - 78804 + 1 : ℕ)))) (Nat.cast_nonneg _)).trans ?_
  have hf : Nat.factorial 52 =
      80658175170943878571660636856403766975289505440883277824000000000000 := by decide +kernel
  have hd : Nat.descFactorial 53 46 =
      848191127789687611963891617735991993986179323088653516800000000000 := by decide +kernel
  norm_num [hf,hd]

private theorem margin_bound : margin 2600 (1 / 10000) ≤ 61 / 100 := by
  have h := margin_upper (by decide : 1 < 2600) (by norm_num : (0 : ℝ) < 1 / 10000)
    (by norm_num)
  have hl : -log (2600 * (1 / 10000)) = log 2 + log 2 + log (25 / 26) := by
    rw [← log_inv,← log_mul (by norm_num) (by norm_num),
      ← log_mul (by norm_num) (by norm_num)]
    norm_num
  apply h.trans
  rw [penalty,Nat.cast_ofNat,hl]
  linarith only [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 26)]

private theorem large_tail {s : ℕ} (hs : 1 ≤ s) (hu : s ≤ 83) :
    1 / (2 : ℝ) ^ 40 < 10 ^ 12 * sharp (2600 * s) (s + 1) (1 / 10000) := by
  have hb : (s : ℝ) * margin 2600 (1 / 10000) ≤ 51 := by
    have hu' : (s : ℝ) ≤ 83 := by exact_mod_cast hu
    linarith only [hu',mul_le_mul_of_nonneg_left margin_bound (Nat.cast_nonneg (α := ℝ) s)]
  have hexp : exp ((s : ℝ) * margin 2600 (1 / 10000)) ≤ 2.72 ^ 51 := by
    refine (exp_le_exp.mpr hb).trans ?_
    rw [show (51 : ℝ) = (↑(51 : ℕ) : ℝ) * 1 by norm_num,exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  have h := sharp_grid_lower (by decide : 2 ≤ 2600) hs
    (by norm_num : (0 : ℝ) < 1 / 10000) (by norm_num)
  rw [exp_neg,← one_div (exp _)] at h
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (exp_pos _) hexp) (by positivity))
    (by positivity))
  norm_num

/-- The hypotheses are the 99% rate constraint and the two numerical
tests in `stores_of_volume`. The converse allows *every* choice of
block length, number of logical qubits and correction radius. -/
theorem gv_requires {n k s : ℕ} (hk : k ≤ n) (hs : s < n) (hr : 99 * n ≤ 100 * k)
    (hv : 2 ^ k * QCode.volume (2 * s) n ≤ 2 ^ n)
    (he : (10 : ℝ) ^ 12 * sharp n (s + 1) (1 / 10000) ≤ 1 / 2 ^ 40) : 218400 ≤ n := by
  have hb : QCode.volume (2 * s) n ≤ 2 ^ (n - k) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ k)
    rwa [← pow_add,Nat.add_sub_of_le hk]
  obtain ⟨h₁,h₂⟩ := QCode.one_percent_volume (by omega : n - k < n) (by omega) hb
  have hp : (0 : ℝ) ≤ 1 / 10000 := by norm_num
  have hp' : (1 : ℝ) / 10000 ≤ 1 := by norm_num
  by_cases ht : 16 ≤ s
  · have hw := h₂ (by omega)
    by_contra! h
    have hc := sharp_mono (by omega : 2600 * s ≤ n) (le_refl (s + 1)) (by omega) hp hp'
    exact (large_tail (by omega : 1 ≤ s) (by omega)).not_ge
      ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans he)
  have hu : (1 / 10 : ℝ) ^ 16 ≤ sharp n (s + 1) (1 / 10000) := by
    rcases Nat.eq_zero_or_pos s with rfl|h
    · exact le_trans (by norm_num : (1 / 10 : ℝ) ^ 16 ≤ (1 / 10000) ^ 1) (pow_le_sharp hs hp hp')
    have h₃ : 2000 * s ≤ n := by omega
    have h₄ : (2000 : ℝ) * s ≤ n := by exact_mod_cast h₃
    have h₅ : (1 : ℝ) ≤ s := by exact_mod_cast h
    refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)
      (by omega : s + 1 ≤ 16)).trans (pow_le_of_mean hs hp hp' (by norm_num) (by norm_num) ?_)
    push_cast
    linarith only [h₄,h₅]
  have hf := (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 10 ^ 12)).trans he
  norm_num at hf

private theorem step_exclusion {g s E : ℕ} (hg : 1000 ≤ g) (hg' : g ≤ 10000)
    (hs : 4 ≤ s) (hE : (s : ℝ) * margin g (1 / 10000) ≤ E)
    (hb : 2 * (1 / (2 : ℝ) ^ 40) < 10 ^ 12 * ((g * (1 / 10000)) * (3 / 4 * (g * (1 / 10000))) *
      (1 / 2.72 ^ E))) :
    2 * (1 / (2 : ℝ) ^ 40) < 10 ^ 12 * sharp (g * s) (s + 1) (1 / 10000) := by
  have hl : (1000 : ℝ) ≤ g := by exact_mod_cast hg
  have hu : (g : ℝ) ≤ 10000 := by exact_mod_cast hg'
  have hs' : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hexp : exp ((s : ℝ) * margin g (1 / 10000)) ≤ 2.72 ^ E := by
    refine (exp_le_exp.mpr hE).trans ?_
    rw [← mul_one (↑E : ℝ),exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  have h := sharp_grid_lower_of_step (by omega : 2 ≤ g) (by omega : 1 ≤ s)
    (by norm_num : (0 : ℝ) < 1 / 10000) (by linarith)
    (by positivity : (0 : ℝ) ≤ 3 / 4 * (g * (1 / 10000))) (by linarith) (by nlinarith)
  rw [exp_neg,← one_div (exp _)] at h
  exact hb.trans_le ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (exp_pos _) hexp) (by positivity))
    (by positivity)).trans (mul_le_mul_of_nonneg_left h (by norm_num)))

private theorem margin_number {g : ℕ} (hg : 1 < g) (hg' : g ≤ 10000) :
    margin g (1 / 10000) ≤ 3 * 0.693147181 + (1250 / g - 1) - 1 + g * (1 / 10000) +
      (1 - g * (1 / 10000)) ^ 2 / (g - g * (1 / 10000)) := by
  have hu : (g : ℝ) ≤ 10000 := by exact_mod_cast hg'
  refine (margin_upper hg (by norm_num : (0 : ℝ) < 1 / 10000) (by linarith)).trans ?_
  have he : -log (g * (1 / 10000)) = 3 * log 2 + log (1250 / g) := by
    rw [← log_inv,show (3 : ℝ) = ↑(3 : ℕ) by norm_num,← log_pow,
      ← log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
    norm_num
  rw [penalty,he]
  linarith only [log_two_lt_d9,log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1250 / g)]

private theorem first_size {s : ℕ} (hs : 4 ≤ s) (h : (10 : ℝ) ^ 12 *
    sharp (1089 * s) (s + 1) (1 / 10000) ≤ 2 * (1 / 2 ^ 40)) : 37 ≤ s := by
  by_contra! hf
  refine h.not_gt (step_exclusion (by decide) (by decide) hs (E := 49) ?_ (by norm_num))
  have hl : margin 1089 (1 / 10000) ≤ 1.34 :=
    (margin_number (by decide) (by decide)).trans (by norm_num)
  have hs' : (s : ℝ) ≤ 36 := by exact_mod_cast (show s ≤ 36 by omega)
  linarith only [hs',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) s)]

private theorem second_size {s : ℕ} (hs : 4 ≤ s) (h : (10 : ℝ) ^ 12 *
    sharp (1287 * s) (s + 1) (1 / 10000) ≤ 2 * (1 / 2 ^ 40)) : 44 ≤ s := by
  by_contra! hf
  rcases lt_or_eq_of_le (show s ≤ 43 by omega) with hlt|rfl
  · refine h.not_gt (step_exclusion (by decide) (by decide) hs (E := 50) ?_ (by norm_num))
    have hl : margin 1287 (1 / 10000) ≤ 1.18 :=
      (margin_number (by decide) (by decide)).trans (by norm_num)
    have hs' : (s : ℝ) ≤ 42 := by exact_mod_cast (show s ≤ 42 by omega)
    linarith only [hs',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) s)]
  have ho : order 55341 44 (1 / 10000) = 39 := by
    rw [order,Nat.ceil_eq_iff (by decide)]
    norm_num
  have ht := sharp_factorial_lower (by decide) ho (by norm_num) (by norm_num)
  have hc := (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 10 ^ 12)).trans h
  have hd : Nat.descFactorial 44 39 =
      22152263123237073067030215091788465752663654400000000 := by decide +kernel
  norm_num [hd] at hc

/-- **Any** reliable stabilizer memory of rate at least 99% requires
this many physical qubits per block, even with joint decoding. -/
theorem necessary {n : ℕ} {block : J → B} (hJ : Fintype.card J = 10 ^ 12)
    (h : AtDensity n 100 block (1 / 10000) (1 / 2 ^ 40)) : 57200 ≤ n := by
  obtain ⟨S,M,hM,hk,hr,h⟩ := h
  have : Nonempty J := Fintype.card_pos_iff.mp (by rw [hJ]; positivity)
  have hp : (0 : ℝ) ≤ 1 / 10000 := by norm_num
  have hp' : (1 : ℝ) / 10000 ≤ 1 := by norm_num
  have he : (1 : ℝ) / 2 ^ 40 < 1 / 2 := by norm_num
  have hn := S.rank_add_numLogical
  rw [Fintype.card_fin] at hn
  have hd := h.distance hM.isGeneratedBy hp hp' he (t := 5) (by rw [hJ]; norm_num)
  have hu := high_rate hk hd (w := 6) (by rw [Fintype.card_fin]; omega)
  have ha : 45 ≤ S.rank := hu
  have hstep (s g : ℕ) (hs : 1 ≤ s) (hg : 2 ≤ g) (hfree : g * s ≤ S.numLogical)
      (hv : 2 ^ (S.rank + 1) ≤ 3 ^ (s + 1) * S.numLogical.choose (s + 1)) :
      (10 : ℝ) ^ 12 * sharp (g * s) (s + 1) (1 / 10000) ≤ 2 * (1 / 2 ^ 40) := by
    have ht : s + 1 ≤ g * s := by nlinarith
    have hl := h.pauli_layer hM.isGeneratedBy hp hp' he (ht.trans hfree) hv
    rw [hJ,Nat.cast_pow,Nat.cast_ofNat] at hl
    exact (mul_le_mul_of_nonneg_left (sharp_mono hfree (le_refl _) ht hp hp')
      (by norm_num)).trans hl
  have h₁ : 37 ≤ S.rank / 11 := by
    refine first_size (by omega) (hstep _ _ (by omega) (by decide) (by omega) ?_)
    refine (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : S.rank + 1 ≤ 11 * (S.rank / 11 + 1))).trans ?_
    rw [pow_mul]
    exact QCode.power_le_shell_of_mul_le (by omega) (by omega) (by omega)
  have h₂ : 44 ≤ S.rank / 13 := by
    refine second_size (by omega) (hstep _ _ (by omega) (by decide) (by omega) ?_)
    refine (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : S.rank + 1 ≤ 13 * (S.rank / 13 + 1))).trans ?_
    rw [pow_mul]
    exact QCode.power_le_shell (by omega) (by omega)
  omega

/-- Both endpoints refer to the same optimum and joint risk. -/
theorem interval (block : J → B) (hJ : Fintype.card J = 10 ^ 12) :
    let n := minimumBlock 100 block (1 / 10000) (1 / 2 ^ 40)
    AtDensity n 100 block (1 / 10000) (1 / 2 ^ 40) ∧ 57200 ≤ n ∧ n ≤ 79600 := by
  have h := minimumBlock_spec ((truncated block hJ).atDensity (a := 100) (by decide) (by decide))
  exact ⟨h.1,necessary hJ h.1,h.2⟩

/-- The new threshold also permits rates for which the earlier
doubling of the ball radius made the rounded rule inapplicable. -/
theorem threshold_example [Nonempty J] (block : J → B) {ε : ℝ}
    (he : 0 < ε) (he' : ε < 1) :
    AtDensity (collisionPlan 160 7 (Fintype.card J) (1 / 3200) ε) 160 block (1 / 3200) ε ∧
      (unitWidth 7 : ℝ)⁻¹ < 1 / 3200 := by
  have hg : upperStep 160 7 = 3040 := by decide +kernel
  have hu : unitWidth 7 = 3840 := by decide +kernel
  refine ⟨collision_plan_works block (by decide) (by decide) (by decide)
    (by norm_num) (by rw [hg]; norm_num) he he',by rw [hu]; norm_num⟩

end MemoryRateTests
