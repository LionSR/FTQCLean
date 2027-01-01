/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Tilt

/-!
# Optimal error on the quantum erasure channel

Both sides of the finite estimate are statements about real channels.
For the upper bound, split the erasure patterns at half the redundancy.
This writes the error bound as an average of a capped exponential.
-/

open Finset Real BernoulliShift

namespace Capacity.Erasure

noncomputable section

variable {n k : ℕ} {p : ℝ}

/-- Infimal entanglement infidelity, over all codes with the given
physical and logical qubit counts. -/
def error (n k : ℕ) (p : ℝ) :=
  sInf (Set.range fun C : CapacityCode (erasureChannel F2 p) n (2 ^ k) => 1 - C.fidelity)

theorem error_le (hp : 0 ≤ p) (hp' : p ≤ 1)
    (C : CapacityCode (erasureChannel F2 p) n (2 ^ k)) : error n k p ≤ 1 - C.fidelity := by
  refine csInf_le ⟨0,?_⟩ ⟨C,rfl⟩
  rintro x ⟨D,rfl⟩
  exact sub_nonneg.mpr (D.fidelity_le_one (isTP_erasureChannel F2 hp hp'))

theorem le_error {x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n)
    (h : ∀ C : CapacityCode (erasureChannel F2 p) n (2 ^ k), x ≤ 1 - C.fidelity) :
    x ≤ error n k p := by
  obtain ⟨C,_⟩ := exists_capacityCode_erasureChannel_fidelity_ge hp hp' hk 0
  refine le_csInf ⟨_,C,rfl⟩ ?_
  rintro _ ⟨D,rfl⟩
  exact h D

theorem error_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n) : 0 ≤ error n k p :=
  le_error hp hp' hk fun C => sub_nonneg.mpr (C.fidelity_le_one (isTP_erasureChannel F2 hp hp'))

/-- Charge each pattern the smaller of one and its expected number of
supported logical classes in the stabilizer bound. -/
def capped (n k j : ℕ) : ℝ := min 1 (4 ^ j * 2 ^ k / 2 ^ n)

theorem capped_eq (n k j : ℕ) :
    capped n k j = min 1 (exp (((j : ℝ) - (n-k : ℝ)/2) * log 4)) := by
  have h : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num,log_pow]
    norm_num
  rw [capped,sub_mul,Real.exp_sub,exp_natCast_mul,exp_log (by norm_num),h,
    show (n - (k : ℝ)) / 2 * (2 * log 2) = n * log 2 - k * log 2 by ring,
    Real.exp_sub,exp_natCast_mul,exp_natCast_mul,exp_log (by norm_num)]
  congr 1
  field_simp

theorem capped_test (n k j : ℕ) :
    capped n k j =
      if n < 2 * j + k then 1 else 4 ^ j * 2 ^ k / 2 ^ n := by
  have h : (4 : ℝ) ^ j * 2 ^ k = 2 ^ (2 * j + k) := by rw [pow_add,pow_mul]; norm_num
  rw [capped,h]
  split
  · exact min_eq_left ((one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num)
      (by omega)))
  exact min_eq_right ((div_le_one (by positivity)).2 (pow_le_pow_right₀ (by norm_num)
    (by omega)))

theorem exists_capped (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n) :
    ∃ C : CapacityCode (erasureChannel F2 p) n (2 ^ k),
      1 - C.fidelity ≤ ∑ S : Finset (Fin n), capped n k S.card * erasureWeight p S := by
  obtain ⟨C,hC⟩ := exists_capacityCode_erasureChannel_weighted hp hp' hk ((n-k)/2)
  refine ⟨C,?_⟩
  have he :
      ∑ S : Finset (Fin n), capped n k S.card * erasureWeight p S =
        ∑ S : Finset (Fin n) with (n-k)/2 < S.card, erasureWeight p S +
        ∑ S : Finset (Fin n) with ¬ (n-k)/2 < S.card,
          4 ^ S.card * 2 ^ k / 2 ^ n * erasureWeight p S := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [capped_test]
    split_ifs <;> first | omega | simp
  rw [he]
  linarith only [hC]

theorem error_le_capped (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n) :
    error n k p ≤ ∑ S : Finset (Fin n), capped n k S.card * erasureWeight p S := by
  obtain ⟨C,hC⟩ := exists_capped hp hp' hk
  exact (error_le hp hp' C).trans hC

/-- Positive error for every nonempty payload at nonzero loss. -/
theorem error_pos (hp : 0 < p) (hp' : p ≤ 1) (hk : 1 ≤ k) (hk' : k ≤ n) :
    0 < error n k p := by
  have h : p^n / 4 ≤ error n k p := by
    refine le_error hp.le hp' hk' fun C => ?_
    have hh : p^n ≤ 4 * (1 - C.fidelity) := by
      refine le_trans ?_ (C.erasure_tail_le hp.le hp' hk)
      have hw : erasureWeight p (univ : Finset (Fin n)) = p^n := by simp [erasureWeight]
      rw [← hw]
      exact single_le_sum (fun S _ => erasureWeight_nonneg hp.le hp' S)
        (mem_filter.mpr ⟨mem_univ _,by rw [card_univ,Fintype.card_fin]; omega⟩)
    linarith
  exact lt_of_lt_of_le (by positivity) h

end

end Capacity.Erasure
