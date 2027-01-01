/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.EndpointVariation
import FTQCLean.ForMathlib.Probability.EfronStein
import Mathlib.InformationTheory.Hamming

/-!
# Local signed approximation of a product average

On any finite product of independent samples, one can approximate
global averaging by a signed kernel of Hamming radius t. Its row norm
is at most 24^t and its mean-square error decays exponentially in t²/n.
No lower bound on atom probabilities is required.

The point is to use reflections in the coordinate averages. Their
joint eigenspaces are indexed by the binary cube even for a large,
nonuniform alphabet. This transfers the discrete endpoint projection
and its variation bound to arbitrary product laws.
-/

open Finset Bonami KKL EfronStein SignedCube

namespace ProductApprox

variable {Ω : Type*} [DecidableEq Ω] {n t : ℕ} (r : Ω → ℝ)

private def atom (a b : Ω) : ℝ := if a = b then 1 else 0

private noncomputable def mirror (z : Bool) (a b : Ω) : ℝ :=
  if z then 2 * r b - atom a b else atom a b

private noncomputable def reflection (z : Fin n → Bool) (x v : Fin n → Ω) : ℝ :=
  ∏ i, mirror r (z i) (x i) (v i)

/-- Local approximation to averaging against rⁿ, as a signed matrix. -/
noncomputable def weight (t : ℕ) (x v : Fin n → Ω) : ℝ :=
  ∑ z, coeff n t z * reflection r z x v

variable {r}

/-- Only neighbours within Hamming distance t contribute. -/
theorem radius {x v : Fin n → Ω} (h : weight r t x v ≠ 0) : hammingDist x v ≤ t := by
  by_contra! h'
  apply h
  refine sum_eq_zero fun z _ => ?_
  by_cases hz : t < wt z
  · rw [coeff_zero hz, zero_mul]
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 (show ¬
      ({i | x i ≠ v i} : Finset (Fin n)) ⊆ ({i | z i = true} : Finset (Fin n)) from
    fun s => hz (h'.trans_le (card_le_card s)))
  simp only [mem_filter, mem_univ, true_and] at hi hi'
  rw [reflection, prod_eq_zero (mem_univ i) (by simp [mirror, hi', atom, hi]), mul_zero]

section Rows

variable [Fintype Ω]

private theorem norm_mirror (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) (a : Ω) (z : Bool) :
    ∑ b, |mirror r z a b| ≤ if z then 3 else 1 := by
  have ha : ∑ b, |atom a b| = 1 := by simp [atom, apply_ite (abs : ℝ → ℝ)]
  cases z
  · simpa [mirror] using ha.le
  calc
    _ ≤ ∑ b, (|2 * r b| + |atom a b|) := sum_le_sum fun b _ => abs_sub _ _
    _ = 3 := by
      simp only [sum_add_distrib, ha, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (hr _)), ← mul_sum, h1]
      norm_num
    _ = _ := rfl

private theorem norm_reflection (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1)
    (z : Fin n → Bool) (x : Fin n → Ω) :
    ∑ v, |reflection r z x v| ≤ 3 ^ wt z := by
  simp only [reflection, abs_prod]
  rw [← Fintype.prod_sum fun i b => |mirror r (z i) (x i) b|]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => abs_nonneg _)
    (fun i _ => norm_mirror hr h1 (x i) (z i))).trans_eq ?_
  rw [← prod_filter, prod_const]
  rfl

/-- The total absolute weight is independent of alphabet size. -/
theorem row_le (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) (ht : t ≤ n) (x : Fin n → Ω) :
    ∑ v, |weight r t x v| ≤ 24 ^ t := by
  refine (sum_le_sum fun v _ => abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ z, |coeff n t z| * 3 ^ t := by
      refine sum_le_sum fun z _ => ?_
      rcases lt_or_ge t (wt z) with hz | hz
      · rw [coeff_zero hz, abs_zero, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left ((norm_reflection hr h1 z x).trans
        (pow_le_pow_right₀ (by norm_num) hz)) (abs_nonneg _)
    _ ≤ 8 ^ t * 3 ^ t := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_abs_le ht) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

end Rows

variable (r) in
private noncomputable def part (y : Bool) (a b : Ω) : ℝ :=
  if y then atom a b - r b else r b

variable (r) in
private noncomputable def sector (y : Fin n → Bool) (x v : Fin n → Ω) : ℝ :=
  ∏ i, part r (y i) (x i) (v i)

private theorem spectral (z : Fin n → Bool) (x v : Fin n → Ω) :
    reflection r z x v = ∑ y, χ z y * sector r y x v := by
  simp only [χ, sector, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i b =>
    (if z i && b then (-1 : ℝ) else 1) * part r b (x i) (v i)]
  refine prod_congr rfl fun i _ => ?_
  cases z i <;> simp [mirror, part]
  ring

open EndpointApproximation in
private theorem expansion (t : ℕ) (x v : Fin n → Ω) :
    weight r t x v = ∑ y, kernel n t (wt y) * sector r y x v := by
  simp_rw [weight, spectral, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by
    rw [← sum_mul]
    exact congrArg (· * sector r y x v) (inversion (fun z => kernel n t (wt z)) y)

private theorem complete (x v : Fin n → Ω) :
    ∑ y, sector r y x v = if x = v then 1 else 0 := by
  have h := spectral (r := r) zero x v
  simp only [χ, zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, prod_const_one, one_mul,
    reflection, mirror] at h
  rw [← h]
  split_ifs with he
  · subst v
    simp [atom]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (by simp [atom, hi])

variable [Fintype Ω]

variable (r) in
private noncomputable def proj (f : (Fin n → Ω) → ℝ) (y : Fin n → Bool) (x : Fin n → Ω) : ℝ :=
  ∑ v, sector r y x v * f v

private theorem sum_proj (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    ∑ y, proj r f y x = f x := by
  unfold proj
  rw [sum_comm]
  simp [← sum_mul, complete]

private theorem centered (h1 : ∑ a, r a = 1) (y z : Bool) (hy : y ≠ z) (b c : Ω) :
    ∑ a, r a * (part r y a b * part r z a c) = 0 := by
  cases y <;> cases z <;> simp_all only [ne_eq, not_true_eq_false, Bool.false_eq_true,
    ↓reduceIte, Bool.true_eq_false, not_false_eq_true, part]
  all_goals
    simp only [atom, mul_sub, sub_mul, mul_ite, ite_mul, zero_mul, mul_zero, sum_sub_distrib,
      sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul, h1]
    ring

private theorem orthogonal (h1 : ∑ a, r a = 1) {y z : Fin n → Bool} (h : y ≠ z)
    (v u : Fin n → Ω) : E r (fun x => sector r y x v * sector r z x u) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  simp only [E, sector, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i a => r a * (part r (y i) a (v i) * part r (z i) a (u i))]
  exact prod_eq_zero (mem_univ i) (centered h1 _ _ hi _ _)

private theorem proj_pair (h1 : ∑ a, r a = 1) (f : (Fin n → Ω) → ℝ)
    {y z : Fin n → Bool} (h : y ≠ z) (a b : ℝ) :
    E r (fun x => a * proj r f y x * (b * proj r f z x)) = 0 := by
  simp only [proj, mul_sum, sum_mul]
  rw [E_sum]
  refine sum_eq_zero fun v _ => ?_
  rw [E_sum]
  refine sum_eq_zero fun u _ => ?_
  have hv := orthogonal h1 h u v
  rw [← mul_zero (a * f u * (b * f v)), ← hv, ← E_smul]
  congr 1
  ext x
  ring

private theorem energy (h1 : ∑ a, r a = 1) (f : (Fin n → Ω) → ℝ) (a : (Fin n → Bool) → ℝ) :
    E r (fun x => (∑ y, a y * proj r f y x) ^ 2) =
      ∑ y, a y ^ 2 * E r (fun x => proj r f y x ^ 2) := by
  simp only [sq, mul_sum, sum_mul]
  rw [E_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [E_sum, sum_eq_single y]
  · rw [← E_smul]
    congr 1
    ext x
    ring
  · exact fun z _ h => proj_pair h1 f h _ _
  · simp

open EndpointApproximation in
private theorem difference (t : ℕ) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    (∑ v, weight r t x v * f v) - E r f =
      ∑ y, (kernel n t (wt y) - if y = zero then 1 else 0) * proj r f y x := by
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte]
  congr 1
  simp only [proj, expansion, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- **Local approximation theorem.** The squared error relative to the
second moment is at most exp(−(t+1)²/(n+t+1)) for every real observable. -/
theorem mse_le (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) (ht : t ≤ n) (f : (Fin n → Ω) → ℝ) :
    E r (fun x => ((∑ v, weight r t x v * f v) - E r f) ^ 2) ≤
      error n t ^ 2 * E r (fun x => f x ^ 2) := by
  have h := energy h1 f (fun _ => 1)
  simp only [one_mul, sum_proj, one_pow] at h
  simp_rw [difference]
  rw [energy h1, h, mul_sum]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (E_nonneg hr fun x => sq_nonneg _)
  have h' := EndpointApproximation.abs_error_le ht (wt_le y)
  simp only [wt_eq_zero_iff] at h'
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h' 2

end ProductApprox
