/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Window

/-!
# Fidelity carried by patterns beyond half the redundancy

Keep only the recovery vectors for patterns whose loss exceeds the
Singleton cutoff by a specified margin. Their inner products are
controlled by the dimension lost to both decoders. This changes which
coordinates are charged in the analytic estimate.
-/

open Finset Real ProductCoupling

namespace Capacity.ErasurePair

noncomputable section

variable {p u : ℝ} {d n j M : ℕ}

/-- Being beyond the threshold by more than `u` natural log units. -/
def beyond (d n M : ℕ) (u : ℝ) (S : Finset (Fin n)) :=
  ((n : ℝ) - 2 * S.card) * log d + u < log M

instance {S : Finset (Fin n)} : Decidable (beyond d n M u S) := by
  unfold beyond
  infer_instance

theorem cost_balance (x y : Fin n → Bool) (d : ℕ) :
    (∑ i, cost d (x i) (y i)) - (∑ i, collision d (x i) (y i)) =
      ((n : ℝ) - (lost x).card - (lost y).card) * log d := by
  have he (a b : Bool) :
      cost d a b - collision d a b =
        log d - (if a then log d else 0) - (if b then log d else 0) := by
    cases a <;> cases b <;> simp [cost,collision]
  have hw (x : Fin n → Bool) :
      (∑ i, if x i then log d else 0) = (lost x).card * log d := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [← sum_sub_distrib]
  simp_rw [he,sum_sub_distrib,hw,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

variable {I : Type*} [Fintype I] {B : ℝ} {v : (Fin n → Bool) → I → ℂ}

/-- Zero out all low-loss patterns. -/
def trim (d M : ℕ) (u : ℝ) (v : (Fin n → Bool) → I → ℂ) (x : Fin n → Bool) :=
  if beyond d n M u (lost x) then v x else 0

theorem controlled_trim (hn : 0 < n) (hb : 0 < B)
    (h : Controlled (cost d) (log M / n) B v) (u : ℝ) :
    Controlled (collision d) (u / n) B (trim d M u v) := by
  constructor
  · intro x
    unfold trim
    split
    · exact h.energy x
    simpa using hb.le
  intro x y
  by_cases hx : beyond d n M u (lost x)
  · by_cases hy : beyond d n M u (lost y)
    · have he : gram (trim d M u v) x y = gram v x y := by simp [gram,trim,hx,hy]
      rw [he]
      refine (h.pairs x y).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hb.le)
      simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
      unfold beyond at hx hy
      linarith only [hx,hy,cost_balance x y d]
    simp only [gram,trim,ite_eq_right hy,Pi.zero_apply,map_zero,mul_zero,sum_const_zero,norm_zero]
    positivity
  simp only [gram,trim,ite_eq_right hx,Pi.zero_apply,zero_mul,sum_const_zero,norm_zero]
  positivity

theorem trimmed_bound (hn : 0 < n) (hp : 0 < p) (hp' : p < 1 / 2) (hd : 0 < d)
    (hj : 0 < j) (hb : 0 < B) (h : Controlled (cost d) (log M / n) B v) (u : ℝ) :
    ∑ i, ‖∑ x, (↑(if beyond d n M u (lost x) then DiscreteEntropy.iid (bernoulliWeight p) x else 0)
        : ℂ) *
      v x i‖ ^ 2 ≤ B * penalty p n d j u := by
  have hw := window hp hp' hd hj hb (controlled_trim hn hb h u)
  rw [div_mul_cancel₀ _ (by positivity)] at hw
  refine le_trans (le_of_eq ?_) hw
  refine sum_congr rfl fun i _ => ?_
  congr 2
  refine sum_congr rfl fun x _ => ?_
  unfold trim
  split <;> simp

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

/-- **High-loss fidelity bound.** Uniform over every decoder and encoder. -/
theorem score_tail (C : CapacityCode (erasureChannel α p) n M)
    (hn : 0 < n) (hp : 0 < p) (hp' : p < 1 / 2) (hj : 0 < j) (u : ℝ) :
    ∑ S : Finset (Fin n) with beyond (Fintype.card α) n M u S, erasureWeight p S *
      Access.score (X := fun _ => α) C.enc S (Access.restrict C.dec S) ≤
      √(penalty p n (Fintype.card α) j u) := by
  have : Nonempty (Fin M) := C.isTP_dec.nonempty_target
  let d := Fintype.card α
  let D (x : Fin n → Bool) := Access.restrict C.dec (lost x)
  let w (x : Fin n → Bool) := if beyond d n M u (lost x) then DiscreteEntropy.iid (bernoulliWeight
      p) x else 0
  have h := Access.controlled (X := fun _ => α) lost (D := D) (R := log M / n)
    (c := cost d) C.isTP_enc (fun x => Access.restrict_isTP C.isTP_dec (lost x))
    (by rw [Fintype.card_fin,mul_div_cancel₀ _ (by positivity)])
    (fun x y => (shared α x y).le)
  have hb := trimmed_bound hn hp hp' (show 0 < d from Fintype.card_pos) hj
    (by positivity) h u
  have hs := (Access.weighted_score_sq (X := fun _ => α) lost (D := D) C.isTP_enc w).trans hb
  have he := le_sqrt_of_sq_le (le_of_mul_le_mul_left hs (by positivity))
  rw [sum_filter,← Equiv.sum_comp (boolFunEquivFinset (Fin n))]
  simpa only [w,D,d,lost,← probability,ite_mul,zero_mul] using he

/-- **Finite threshold converse.** The error is at least the full tail
above a shifted Singleton threshold, less an explicit interpolation cost. -/
theorem tail_sub_le (C : CapacityCode (erasureChannel α p) n M)
    (hn : 0 < n) (hp : 0 < p) (hp' : p < 1 / 2) (hj : 0 < j) (u : ℝ) :
    (∑ S : Finset (Fin n) with beyond (Fintype.card α) n M u S, erasureWeight p S) -
      √(penalty p n (Fintype.card α) j u) ≤ 1 - C.fidelity := by
  have : Nonempty (Fin M) := C.isTP_dec.nonempty_target
  have hq : p ≤ 1 := by linarith
  refine (sub_le_sub_left (score_tail C hn hp hp' hj u) _).trans ?_
  rw [Access.fidelity_eq hp.le hq,← sum_sub_distrib]
  conv_rhs => lhs; rw [← sum_erasureWeight (ι := Fin n) p]
  rw [← sum_sub_distrib]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => sub_nonneg.mpr ?_
  exact mul_le_of_le_one_right (erasureWeight_nonneg hp.le hq S)
    (Access.score_le_one (X := fun _ => α) C.isTP_enc S (Access.restrict_isTP C.isTP_dec S))

end

end Capacity.ErasurePair
