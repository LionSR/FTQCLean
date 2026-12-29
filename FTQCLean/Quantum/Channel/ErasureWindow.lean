/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErasureStrongConverse

/-!
# A shrinking interval of almost disjoint erasures

At a Bernoulli rate `0 < p < 1/2`, extrapolate the diagonal coupling
to negative correlation `-p/(1-p)`. The resulting law has no joint
erasures and still lies strictly inside the unit disk. On a segment
of length comparable to `1/n` adjoining this point, the moment of the
common lost dimension is uniformly bounded at every length.
-/

open Finset Real ProductCoupling DiskSampling

namespace Capacity.ErasurePair

noncomputable section

variable {p t R : ℝ} {d n j : ℕ}

/-- Absolute correlation at the disjoint coupling. -/
def radius (p : ℝ) := p / (1-p)

theorem radius_pos (hp : 0 < p) (hp' : p < 1 / 2) : 0 < radius p :=
  div_pos hp (by linarith)

theorem radius_lt_one (hp' : p < 1 / 2) : radius p < 1 :=
  (div_lt_one (by linarith : 0 < 1-p)).mpr (by linarith)

/-- Coupling with identical erasure indicators. -/
def diagonal (hp : 0 < p) (hp' : p < 1 / 2) : Joint (law p) where
  mass a b := if a = b then law p a else 0
  nonneg a b := by cases a <;> cases b <;> simp [law] <;> linarith
  left a := by cases a <;> simp
  right b := by cases b <;> simp
  total := by simp [law]

/-- Log dimension lost to both receivers. -/
def collision (d : ℕ) (a b : Bool) := if a = true ∧ b = true then log d else 0

/-- Sliding a distance `x` to the right from the disjoint law charges
joint loss with probability `p(1-p)x`. -/
theorem table (hp : 0 < p) (hp' : p < 1 / 2) (t : ℝ) (a b : Bool) :
    let q := p * (1-p) * (t + radius p)
    mix (diagonal hp hp') t a b =
      if a then (if b then q else p-q) else if b then p-q else 1-2*p+q := by
  have : 0 < 1 - p := by linarith
  cases a <;> cases b <;> simp [mix,diagonal,law,radius] <;> field_simp <;> ring

theorem table_nonneg (hp : 0 < p) (hp' : p < 1 / 2)
    (ht : -radius p ≤ t) (ht' : t ≤ 0) (a b : Bool) :
    0 ≤ mix (diagonal hp hp') t a b := by
  let q := p * (1-p) * (t + radius p)
  have hh : 0 < 1 - p := by linarith
  have hq : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hq' : q ≤ p := calc
    _ ≤ p * (1-p) * radius p :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = p * p := by unfold radius; field_simp
    _ ≤ p := mul_le_of_le_one_right hp.le (by linarith)
  cases a <;> cases b <;> simp only [table, Bool.false_eq_true, ↓reduceIte] <;>
    unfold q at * <;> linarith

def segmentWidth (p : ℝ) (n : ℕ) := radius p / (n + 1)

theorem width_pos (hp : 0 < p) (hp' : p < 1 / 2) (n : ℕ) :
    0 < segmentWidth p n := div_pos (radius_pos hp hp') (by positivity)

theorem right_le (hp : 0 < p) (hp' : p < 1 / 2) (n : ℕ) :
    -radius p + segmentWidth p n ≤ 0 := by
  have h := div_le_self (radius_pos hp hp').le
    (by simp : (1 : ℝ) ≤ n + 1)
  unfold segmentWidth
  linarith

theorem moment_eq (hp : 0 < p) (hp' : p < 1 / 2) (hd : 0 < d) (R t : ℝ) :
    moment (diagonal hp hp') (collision d) R t 1 =
      exp (-R) * (1 + (d-1 : ℝ) * (p * (1-p) * (t + radius p))) := by
  simp [moment,collision,table,sub_eq_add_neg,Real.exp_add,exp_log (by positivity : 0 < (d : ℝ))]
  ring

theorem moment_bound (hp : 0 < p) (hp' : p < 1 / 2) (hd : 0 < d)
    (ht : t ∈ Set.Icc (-radius p) (-radius p + segmentWidth p n)) :
    moment (diagonal hp hp') (collision d) R t 1 ^ n ≤ exp (d - R*n) := by
  have hx : t + radius p ≤ 1 / (n + 1) := by
    refine le_trans (by linarith only [ht.2] : t + radius p ≤ segmentWidth p n) ?_
    exact div_le_div_of_nonneg_right (radius_lt_one hp').le (by positivity)
  have hh : 0 < 1 - p := by linarith
  have hp₁ : p * (1-p) ≤ 1 := by nlinarith [sq_nonneg p]
  have he : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have h₀ : 0 ≤ t + radius p := by linarith only [ht.1]
  have hu : ((d : ℝ)-1) * (p * (1-p) * (t + radius p)) ≤ d / (n + 1) := calc
    _ ≤ (d : ℝ) * (1 * (1 / (n + 1))) := by
      gcongr
      linarith
    _ = _ := by ring
  rw [moment_eq hp hp' hd]
  have ht' : 1 + ((d : ℝ)-1) * (p * (1-p) * (t + radius p)) ≤ exp (d / (n + 1)) :=
    (add_le_add_right hu 1).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ht' (exp_pos _).le) n).trans ?_
  rw [← Real.exp_add,← Real.exp_natCast_mul,Real.exp_le_exp]
  have h : (n : ℝ) * (d / (n + 1)) ≤ d := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- Cost of transferring the estimate from an interval near disjointness
to independence. Here `u` is the excess in natural log dimension. -/
def penalty (p : ℝ) (n d j : ℕ) (u : ℝ) :=
  radius p ^ j + 2 * (factor (segmentWidth p n) ^ j * exp (d - u))

/-- Analytic bound for an arbitrary family of vectors controlled by
the common erased dimension. The resolution `j` is free. -/
theorem window {I : Type*} [Fintype I] {B : ℝ} {v : (Fin n → Bool) → I → ℂ}
    (hp : 0 < p) (hp' : p < 1 / 2) (hd : 0 < d) (hj : 0 < j)
    (hb : 0 < B) (h : Controlled (collision d) R B v) :
    ∑ i, ‖∑ x, (weight (law p) x : ℂ) * v x i‖ ^ 2 ≤ B * penalty p n d j (R * n) := by
  let J := diagonal hp hp'
  have hr := radius_pos hp hp'
  have hh := right_le hp hp' n
  have ht : ∀ t ∈ Set.Icc (-radius p) (-radius p + segmentWidth p n),
      ‖(interpolant J v).eval (t : ℂ)‖ ≤ B * exp (d - R*n) := by
    intro t hti
    refine (h.segment_of_nonneg J hb (s := 1) zero_le_one le_rfl
      (table_nonneg hp hp' hti.1 (hti.2.trans hh))).trans ?_
    exact mul_le_mul_of_nonneg_left (moment_bound hp hp' hd hti) hb.le
  have hw := interval (width_pos hp hp' n) hj hr.le (radius_lt_one hp').le le_rfl
    (hh.trans hr.le) hb.le (by positivity)
    (fun _ hz => h.unit J hz) ht
  rw [origin,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hw
  refine hw.trans_eq ?_
  unfold penalty factor
  ring

end

end Capacity.ErasurePair
