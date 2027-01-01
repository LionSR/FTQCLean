/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.PhaseMask
import FTQCLean.Quantum.Channel.Phase.Law
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# An exponential moment for surviving Pauli information

Complete dephasing at a random subset of sites reduces the dimension
of the surviving observable space. Tilt the hit probability only on an
information set. On the event that `g` pairs survive, the likelihood
ratio pays a dimension loss for each hit and a time penalty for at
least `g` misses. This works without discretizing the exposure time.
-/

open Real Finset Module KrausFamily

namespace Symp

variable {A : Type} [Fintype A] {b t : ℝ}

local notation "Space" => Submodule F2 (Symp A F2)

/-- Exponential moment restricted to labels retaining at least `g` pairs. -/
noncomputable def pairWeight (b : ℝ) (g : ℕ) (V : Space) : ℝ :=
  if g ≤ pairCount V then b ^ finrank F2 V else 0

theorem pairWeight_nonneg (hb : 1 ≤ b) (g : ℕ) (V : Space) : 0 ≤ pairWeight b g V := by
  have hb' := zero_le_one.trans hb
  exact ite_nonneg (pow_nonneg hb' _) le_rfl

private theorem likelihood (hb : 1 ≤ b) (t : ℝ) :
    exp (-t) ≤ (1 - (1 - exp (-t)) / b) * exp (-(1 - 1 / b) * t) := by
  have hb' := zero_lt_one.trans_le hb
  have hu := one_div_le_one_div_of_le (by norm_num) hb
  have h := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ 0)
    (show 0 ≤ 1 / b by positivity) (show 0 ≤ 1 - 1 / b by linarith) (by ring)
  simp only [smul_eq_mul, exp_zero, mul_zero, add_zero, mul_one] at h
  rw [show 1 - (1 - exp (-t)) / b = 1 / b * exp (-t) + (1 - 1 / b) by ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [← exp_add]
  congr 1
  ring

private theorem tilt [DecidableEq A] (hb : 1 ≤ b) (ht : 0 ≤ t) (S : Finset A) (j : A → F2) :
    phaseLaw (fun _ => 1 - exp (-t)) j ≤
      phaseLaw (fun i => if i ∈ S then (1 - exp (-t)) / b else 1 - exp (-t)) j *
        (exp (-(1 - 1 / b) * t) ^ (S.filter fun i => j i = 0).card *
          b ^ (S.filter fun i => ¬j i = 0).card) := by
  let c := exp (-(1 - 1 / b) * t)
  have he : c ^ (S.filter fun i => j i = 0).card * b ^ (S.filter fun i => ¬j i = 0).card =
      ∏ i, if i ∈ S then (if j i = 0 then c else b) else 1 := by
    rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_ite, prod_const, prod_const]
  rw [phaseLaw, phaseLaw, he, ← prod_mul_distrib]
  have hp := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  refine prod_le_prod₀ (fun i _ => ite_nonneg (by linarith [exp_pos (-t)]) hp) ?_
  intro i _
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    by_cases hj : j i = 0
    · simpa only [hj, ↓reduceIte, sub_sub_cancel] using likelihood hb t
    simp only [hj, ↓reduceIte, div_mul_cancel₀ _ (zero_lt_one.trans_le hb).ne', le_refl]
  simp only [hi, ↓reduceIte, mul_one, le_refl]

/-- A Bernoulli mask with unhit probability `exp(-t)` contracts the
moment at an exponential rate proportional to the required number
of noncommuting pairs. -/
theorem mask_contraction [DecidableEq A] (hb : 1 ≤ b) (ht : 0 ≤ t) (g : ℕ) (V : Space) :
    ∑ j, phaseLaw (fun _ => 1 - exp (-t)) j * pairWeight b g (dephase j V) ≤
      exp (-(1 - 1 / b) * t * g) * pairWeight b g V := by
  classical
  obtain ⟨S, hS⟩ := dephase_information V
  let p := 1 - exp (-t)
  let q := fun i => if i ∈ S then p / b else p
  let c := exp (-(1 - 1 / b) * t)
  have hb' := zero_lt_one.trans_le hb
  have hp : 0 ≤ p := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hp' : p ≤ 1 := sub_le_self _ (exp_pos _).le
  have hq : ∀ j, 0 ≤ phaseLaw q j :=
    phaseLaw_nonneg (fun _ => ite_nonneg (by positivity) hp)
      (fun _ => by unfold q; split <;> first | exact (div_le_self hp hb).trans hp' | exact hp')
  have hc : c ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr (div_le_self zero_le_one hb))) ht)
  have hc' : 0 < c := exp_pos _
  conv_rhs =>
    rw [mul_comm _ (g : ℝ), exp_natCast_mul, ← one_mul (c ^ g * _), ← sum_phaseLaw q,
      Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : g ≤ pairCount (dephase j V)
  · have hv := hj.trans (pairCount_mono (dephase_le j V))
    rw [pairWeight, ite_eq_left hj, pairWeight, ite_eq_left hv]
    refine (mul_le_mul_of_nonneg_right (tilt hb ht S j) (pow_nonneg hb'.le _)).trans ?_
    rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_comm _ (finrank F2 (dephase j V))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_of_le_one hc'.le hc (hj.trans (hS j).2))
      (pow_le_pow_right₀ hb (hS j).1) (by positivity) (by positivity)) (hq j)
  rw [pairWeight, ite_eq_right hj, mul_zero]
  exact mul_nonneg (hq j) (mul_nonneg (by positivity) (pairWeight_nonneg hb _ _))

end Symp
