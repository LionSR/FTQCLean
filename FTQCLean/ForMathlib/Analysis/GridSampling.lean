/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.DiskSampling
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Quantitative sampling on a segment of the unit disk

If a polynomial is bounded by `B` on the circle, and by `ε` at
`d+1` evenly spaced nodes of total length `w` at radius at most `r`,
its value at zero is bounded by `r^d B + 2 (8e/w)^d ε`. The explicit
factor is exponential in the number of nodes, independent of the
degree of the polynomial.
-/

open Polynomial Finset Real

namespace DiskSampling

variable {i d : ℕ} {w r B ε : ℝ}

private theorem distances (hi : i ≤ d) :
    ∏ j ∈ (range (d + 1)).erase i, |(i : ℝ) - j| =
      (i.factorial : ℝ) * (d - i).factorial := by
  induction d with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp
  | succ d ih =>
    by_cases h : i = d + 1
    · subst i
      rw [range_add_one,erase_insert (notMem_range_self),Nat.sub_self,Nat.factorial_zero,
        Nat.cast_one,mul_one,Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
        ← prod_range_reflect (fun j => ((j + 1 : ℕ) : ℝ))]
      refine prod_congr rfl fun j hj => ?_
      have he : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast he.trans (Nat.le_succ _))),
        ← Nat.cast_sub (he.trans (Nat.le_succ _))]
      congr 1
      omega
    have hi' : i ≤ d := by omega
    rw [range_add_one,erase_insert_of_ne (Ne.symm h),prod_insert (fun h' =>
      notMem_range_self (mem_of_mem_erase h')),ih hi',
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hi)),neg_sub,← Nat.cast_sub hi,
      Nat.succ_sub hi',Nat.factorial_succ]
    push_cast
    ring

private theorem denominator (hi : i ≤ d) :
    (d.factorial : ℝ) ≤ 2 ^ d * ∏ j ∈ (range (d + 1)).erase i, |(i : ℝ) - j| := by
  rw [distances hi, ← mul_assoc]
  exact_mod_cast ((Nat.choose_mul_factorial_mul_factorial hi).symm.le.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow d i))))

variable {v : ℕ → ℂ}

private theorem norm_basis {z : ℂ} (hz : ‖z‖ ≤ 1) (hi : i ≤ d)
    (hv : ∀ i ≤ d, ‖v i‖ ≤ 1) (hw : 0 < w) (hd : 0 < d)
    (hs : ∀ i ≤ d, ∀ j ≤ d, w / d * |(i : ℝ) - j| ≤ ‖v i - v j‖) :
    ‖(Lagrange.basis (range (d + 1)) v i).eval z‖ ≤ (4 * exp 1 / w) ^ d := by
  let s := (range (d+1)).erase i
  have hc : s.card = d := by simp [s,card_erase_of_mem,hi]
  have hd' : (0 : ℝ) < d := by positivity
  have ha : ∀ j ∈ s, 0 < ‖v i - v j‖ := by
    intro j hj
    have h := mem_erase.mp hj
    have ht : (i : ℝ) ≠ j := by exact_mod_cast h.1.symm
    exact lt_of_lt_of_le (mul_pos (div_pos hw hd') (abs_pos.mpr (sub_ne_zero.mpr ht)))
      (hs i hi j (Nat.le_of_lt_succ (mem_range.mp h.2)))
  let D := ∏ j ∈ s, ‖v i - v j‖
  have hp : 0 < D := prod_pos ha
  have he : ‖(Lagrange.basis (range (d+1)) v i).eval z‖ ≤ 2 ^ d / D := by
    simp only [Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,eval_sub,
      eval_X,norm_prod,norm_mul,norm_inv,prod_mul_distrib,prod_inv_distrib]
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp.le)
    refine le_trans ?_ (le_of_eq (show ∏ _j ∈ s, (2 : ℝ) = 2 ^ d by simp [hc]))
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
    have hv' := hv j (Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hj)))
    linarith only [norm_sub_le z (v j),hz,hv']
  have hden : (w/d)^d * (d.factorial : ℝ) ≤ 2^d * D := by
    have ht : (w/d)^d * (∏ j ∈ s, |(i : ℝ) - j|) ≤ D := by
      rw [← hc,← prod_const,hc,← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => by positivity) fun j hj =>
        hs i hi j (Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hj)))
    refine (mul_le_mul_of_nonneg_left (denominator hi) (by positivity : 0 ≤ (w/d)^d)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hf : (0 : ℝ) < d.factorial := by positivity
  have hex : (d : ℝ)^d / d.factorial ≤ exp 1 ^ d := by
    rw [← Real.exp_natCast_mul,mul_one]
    exact pow_div_factorial_le_exp _ hd'.le _
  refine he.trans ?_
  calc
    _ = (2^d * 2^d : ℝ) / (2^d * D) := by field_simp
    _ ≤ 2^d * 2^d / ((w/d)^d * d.factorial) := by gcongr
    _ = (4/w)^d * ((d : ℝ)^d / d.factorial) := by
      rw [← mul_pow,div_pow,div_pow]
      norm_num
      field_simp
    _ ≤ (4/w)^d * (exp 1 ^ d) := mul_le_mul_of_nonneg_left hex (by positivity)
    _ = _ := by rw [← mul_pow,div_mul_eq_mul_div]

/-- Quantitative propagation from separated samples. The bound on
the interpolant depends on the number of samples, not on `P.natDegree`. -/
theorem grid {P : ℂ[X]} (hw : 0 < w) (hd : 0 < d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hv : ∀ i ≤ d, ‖v i‖ ≤ r)
    (hs : ∀ i ≤ d, ∀ j ≤ d, w / d * |(i : ℝ) - j| ≤ ‖v i - v j‖)
    (hb : 0 ≤ B) (he : 0 ≤ ε) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B)
    (hp : ∀ i ≤ d, ‖P.eval (v i)‖ ≤ ε) :
    ‖P.eval 0‖ ≤ r ^ d * B + 2 * ((8 * exp 1 / w) ^ d * ε) := by
  let s := range (d+1)
  have hvs : Set.InjOn v s := by
    intro i hi j hj hij
    have ht := hs i (Nat.le_of_lt_succ (mem_range.mp hi)) j
      (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [hij,sub_self,norm_zero] at ht
    by_contra hn
    have hi' : (i : ℝ) ≠ j := by exact_mod_cast hn
    exact ht.not_gt (mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hi')))
  let I := Lagrange.interpolate s v (fun i => P.eval (v i))
  have ht : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖I.eval z‖ ≤ (8 * exp 1 / w)^d * ε := by
    intro z hz
    simp only [I,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ s, ε * (4 * exp 1 / w)^d := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        have ha := Nat.le_of_lt_succ (mem_range.mp hi)
        exact mul_le_mul (hp i ha) (norm_basis hz ha (fun j hj => (hv j hj).trans hr') hw hd hs)
          (norm_nonneg _) he
      _ ≤ 2^d * (ε * (4 * exp 1 / w)^d) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.card ≤ 2^d by
          rw [show s = range (d+1) from rfl,card_range]
          exact Nat.lt_two_pow_self)) (by positivity)
      _ = _ := by
        rw [mul_comm ε,← mul_assoc,← mul_pow]
        congr 2
        ring
  have ha := approximate (P := P) (I := I) hvs
    (fun i hi => (Lagrange.eval_interpolate_at_node (fun j => P.eval (v j)) hvs hi).symm)
    (fun i hi => hv i (Nat.le_of_lt_succ (mem_range.mp hi))) hr hr' hb
    (by positivity : 0 ≤ (8 * exp 1 / w)^d * ε) h ht
  rw [show s.card = d+1 from card_range _] at ha
  exact ha.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hr hr' (Nat.le_succ _)) hb) _)

/-- **From a real interval to the origin.** The grid can be chosen
at any resolution independently of the degree. -/
theorem interval {P : ℂ[X]} {a : ℝ} (hw : 0 < w) (hd : 0 < d) (hr : 0 ≤ r)
    (hr' : r ≤ 1) (ha : -r ≤ a) (ha' : a + w ≤ r)
    (hb : 0 ≤ B) (he : 0 ≤ ε) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B)
    (hp : ∀ x ∈ Set.Icc a (a + w), ‖P.eval (x : ℂ)‖ ≤ ε) :
    ‖P.eval 0‖ ≤ r ^ d * B + 2 * ((8 * exp 1 / w) ^ d * ε) := by
  let u (i : ℕ) := a + w/d * i
  have hu (i : ℕ) (hi : i ≤ d) : u i ∈ Set.Icc a (a+w) :=
    ⟨le_add_of_nonneg_right (by positivity),
      add_le_add_right ((mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hi) (by positivity : 0 ≤ w/d)).trans_eq (div_mul_cancel₀ w
          (by positivity))) a⟩
  refine grid (v := fun i => (u i : ℂ)) hw hd hr hr' ?_ ?_ hb he h (fun i hi => hp _ (hu i hi))
  · intro i hi
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨ha.trans (hu i hi).1,(hu i hi).2.trans ha'⟩
  intro i _ j _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold u
  rw [add_sub_add_left_eq_sub, ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < w/d)]

end DiskSampling
