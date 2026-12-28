/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Redundancy
import FTQCLean.Quantum.Code.Qudit.VolumeEstimate

/-!
# Explicit redundancy bounds for sparse errors

New uniform estimates for the lower and upper costs, including
integer rounding. The leading terms for a fixed alphabet are
`t log_q(n/t)` for packing and `2t log_q(n/t)` for the projective
existence certificate. The bounds allow the alphabet to vary too.
-/

open Real

namespace QCode.Redundancy

variable {q n t : ℕ}

/-- The part of the redundancy budget due to locating the errors. -/
noncomputable def location (q n t : ℕ) : ℝ := t * logb q ((n : ℝ) / t)

private theorem log_half (hq : 2 ≤ q) : 1 / 2 ≤ log (q : ℝ) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [log_inv] at h
  linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hq']

private theorem letter (hq : 2 ≤ q) : 2 ≤ ((q ^ 2 - 1 : ℕ) : ℝ) := by
  have h : 4 ≤ q ^ 2 := by nlinarith
  exact_mod_cast (by omega : 2 ≤ q ^ 2 - 1)

private theorem logb_le_power {x : ℝ} {k : ℕ} (hq : 2 ≤ q) (hx : 0 < x)
    (h : x ≤ (q : ℝ) ^ k) : logb q x ≤ k := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  refine (logb_le_logb_of_le hq' hx h).trans ?_
  rw [logb_pow,logb_self_eq_one hq',mul_one]

private theorem clog_upper (hq : 2 ≤ q) (v : ℕ) :
    (Nat.clog q v : ℝ) ≤ logb q v + 1 := by
  have h : Nat.clog q v ≤ Nat.log q v + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self hq v).le
  exact le_trans (by exact_mod_cast h : (Nat.clog q v : ℝ) ≤ (Nat.log q v : ℝ) + 1)
    (by linarith only [natLog_le_logb v q])

/-- A sharp finite estimate in terms of the alphabet size. The gap
is at most `t / log q` plus one register for rounding. -/
theorem packing_log (hq : 2 ≤ q) (ht : 1 ≤ t) (hn : t ≤ n) :
    let base := location q n t + t * logb q ((q ^ 2 - 1 : ℕ) : ℝ)
    base ≤ packing q n t ∧ (packing q n t : ℝ) ≤ base + t / log q + 1 := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  let c := ((q ^ 2 - 1 : ℕ) : ℝ)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (letter hq)
  have he : logb q ((c * ((n : ℝ) / t)) ^ t) = location q n t + t * logb q c := by
    rw [logb_pow,logb_mul hc.ne' (by positivity),location]
    ring
  have hl := quditVolume_lower q ht hn
  have hV : 0 < (quditVolume q t n : ℝ) := (by positivity : 0 < (c * ((n : ℝ) / t)) ^ t).trans_le hl
  dsimp only
  change location q n t + t * logb q c ≤ _ ∧ _ ≤ location q n t + t * logb q c + _ + _
  rw [← he]
  constructor
  · exact logb_le_power hq (by positivity)
      (hl.trans (by exact_mod_cast Nat.le_pow_clog hq (quditVolume q t n)))
  · have hu := logb_le_logb_of_le hq' hV (quditVolume_upper hq ht hn)
    change logb _ _ ≤ logb _ (exp t * (c * ((n : ℝ) / t)) ^ t) at hu
    rw [logb_mul (by positivity) (by positivity),
      show logb q (exp t) = t / log q by rw [logb,log_exp]] at hu
    exact (clog_upper hq _).trans (by linarith only [hu])

theorem packing_location (hq : 2 ≤ q) (ht : 1 ≤ t) (hn : t ≤ n) :
    location q n t ≤ packing q n t ∧ (packing q n t : ℝ) ≤ location q n t + 5 * t := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hc := letter hq
  have h1 := logb_nonneg hq' (le_trans (by norm_num : (1 : ℝ) ≤ 2) hc)
  have h2 : logb q ((q ^ 2 - 1 : ℕ) : ℝ) ≤ 2 := by
    have h := logb_le_power (k := 2) hq (by linarith : 0 < ((q ^ 2 - 1 : ℕ) : ℝ))
      (by exact_mod_cast Nat.sub_le (q ^ 2) 1)
    simpa using h
  have h3 : (t : ℝ) / log q ≤ 2 * t := by
    rw [div_le_iff₀ (log_pos hq')]
    linarith only [mul_le_mul_of_nonneg_left (log_half hq) (Nat.cast_nonneg (α := ℝ) t)]
  obtain ⟨hl,hu⟩ := packing_log hq ht hn
  exact ⟨le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h1)) hl,by
    linarith only [hu,ht',h3,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) t)]⟩

/-- The direct projective estimate is within an additive linear term
of twice the location cost. -/
theorem sufficient_location (hq : 2 ≤ q) (ht : 1 ≤ t) (hn : 2 * t ≤ n) :
    2 * location q n t - 1 ≤ sufficient q n t ∧
      (sufficient q n t : ℝ) ≤ 2 * location q n t + 10 * t := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have he := lines_eq q n t
  have hl := lines_gt_one hq (by omega : 1 ≤ n) ht
  have hs : quditVolume q (2 * t) n ≤ q ^ (sufficient q n t + 1) := by
    rw [pow_succ']
    have hq1 : 1 ≤ q := by omega
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_pow_clog hq (lines q n t)))
    rw [Nat.sub_mul,one_mul] at he
    have := Nat.le_mul_of_pos_left (lines q n t) hq1
    omega
  have hv : ((n : ℝ) / t) ^ (2 * t) ≤ (quditVolume q (2 * t) n : ℝ) := by
    refine le_trans ?_ (quditVolume_lower q (by omega) hn)
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    calc
      _ = 2 * (n / (2 * (t : ℝ))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (letter hq) (by positivity)
  have hu := logb_le_power (k := sufficient q n t + 1) hq
    (by positivity : 0 < ((n : ℝ) / t) ^ (2 * t)) (hv.trans (by exact_mod_cast hs))
  rw [logb_pow] at hu
  push_cast at hu
  have hp := (packing_location hq ht (by omega : t ≤ n)).2
  have hp' : (sufficient q n t : ℝ) ≤ 2 * packing q n t := by
    exact_mod_cast (Nat.le_add_right _ _).trans (sufficient_add_saving hq ht hn)
  unfold location at hp ⊢
  constructor <;> linarith only [hu,hp,hp']

theorem location_le_length (hq : 2 ≤ q) (ht : 1 ≤ t) (hn : t ≤ n) : location q n t ≤ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hl : log ((n : ℝ) / t) ≤ n / t / 2 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) / t / 2)
    rw [log_div (by positivity) (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [location,logb,← mul_div_assoc,div_le_iff₀ (by linarith [log_half hq] : 0 < log (q : ℝ))]
  refine (mul_le_mul_of_nonneg_left hl ht'.le).trans ?_
  rw [← mul_div_assoc,mul_div_cancel₀ _ ht'.ne']
  linarith only [mul_le_mul_of_nonneg_left (log_half hq) hn'.le]

/-- Uniform finite two-sided overhead bound. -/
theorem optimal_location (hq : IsPrimePow q) (ht : 1 ≤ t) (hn : 2 * t ≤ n) :
    location q n t ≤ optimal q n t ∧
      (optimal q n t : ℝ) ≤ 2 * location q n t + 10 * t := by
  have hl := lower hq.one_lt n t
  have hu := (upper hq n t).trans (min_le_right _ _)
  refine ⟨?_,le_trans (by exact_mod_cast hu) (sufficient_location hq.one_lt ht hn).2⟩
  by_cases hs : n ≤ optimal q n t
  · exact (location_le_length hq.one_lt ht (by omega : t ≤ n)).trans (by exact_mod_cast hs)
  · exact (packing_location hq.one_lt ht (by omega : t ≤ n)).1.trans
      (by exact_mod_cast (by omega : packing q n t ≤ optimal q n t))

end QCode.Redundancy
