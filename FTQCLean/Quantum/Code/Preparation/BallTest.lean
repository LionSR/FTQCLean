/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.ShellTest
import FTQCLean.ForMathlib.Coding.ShellFilter

/-!
# Hamming balls without a dimension charge

Summing the signed tests on individual shells costs at most one further
bit per allowed error. The resulting test works on a coherent ball even
when its volume exceeds the protected dimension. There is a finite
length version for arbitrary codes and a moment version for use with
local checks.
-/

open Finset Matrix Real Polynomial

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {L : Set (Matrix (ι → X) (ι → X) ℂ)}
    {K s t N D R ℓ : ℕ} {U : Matrix (ι → X) (ι → X) ℂ} {A : Finset ι}

private theorem LogicalDimensionGE.exp_mul_ball_of_shells (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn A)
    (ha : ∀ B ∈ L, (Uᴴ * B * U).IsSupportedOn A) (hk : 2 ≤ K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hn : A.card ≤ N) {a : ℝ} {c : ℕ}
    (hf : ∀ r : ℕ, (c : ℝ) * r * log 2 < a →
      Nonempty (ShellFilter N ℓ D r (a - c * r * log 2)))
    (x : ι → X) {v : (ι → X) → ℂ} (hv : v ∈ Q) :
    exp a * (∑ y with hammingOn A x y ≤ R, ‖(Uᴴ *ᵥ v) y‖ ^ 2) ≤
      2 ^ ((c + 1) * R) * ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * 2 ^ (hammingOn A x y / D) := by
  let w (j : ℕ) := (2 : ℝ) ^ (j / D)
  let J := hammingOn A x
  let μ (y : ι → X) := ‖(Uᴴ *ᵥ v) y‖ ^ 2
  let M := ∑ y, μ y * w (J y)
  have hm (y : ι → X) : 0 ≤ μ y := sq_nonneg _
  have hw (j : ℕ) : 1 ≤ w j := one_le_pow₀ (by norm_num)
  have hM : 0 ≤ M := sum_nonneg fun y _ => mul_nonneg (hm y) (zero_le_one.trans (hw _))
  have hs (r : ℕ) :
      exp a * (∑ y with J y = r, μ y) ≤ 2 ^ (c * r) * M := by
    have ht : exp (a - c * r * log 2) * (∑ y with J y = r, μ y) ≤ M := by
      rcases lt_or_ge ((c : ℝ) * r * log 2) a with hlt | hge
      · obtain ⟨F⟩ := hf r hlt
        exact hL.mul_shell_le_moment h hq ha hk hd F.degree (w := w)
          (fun j => zero_le_one.trans (hw j)) F.origin
          (fun j hj hj' => F.nonpos j hj (hj'.trans ((Nat.sub_le _ _).trans hn)))
          (fun j hj hj' => F.envelope j hj (hj'.trans ((Nat.sub_le _ _).trans hn))) x hv
      refine le_trans (mul_le_of_le_one_left (sum_nonneg fun i _ => hm i)
        (exp_le_one_iff.mpr (sub_nonpos.mpr hge))) ?_
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hm i) ?_
      exact sum_le_sum fun y _ => le_mul_of_one_le_right (hm _) (hw _)
    rw [exp_sub, ← Nat.cast_mul, Real.exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm M] at ht
    exact ht
  let T := univ.filter fun y => J y ≤ R
  have he : ∑ y ∈ T, μ y = ∑ r ∈ range (R + 1), ∑ y with J y = r, μ y := by
    rw [← sum_fiberwise_of_maps_to (s := T) (t := range (R + 1)) (g := J)
      (fun _ hy => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hy).2))]
    refine sum_congr rfl fun r hr => sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [T, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun he => he.le.trans (Nat.le_of_lt_succ (mem_range.mp hr))
  change exp a * (∑ y ∈ T, μ y) ≤ 2 ^ ((c + 1) * R) * M
  rw [he, Finset.mul_sum]
  calc
    _ ≤ ∑ _r ∈ range (R + 1), 2 ^ (c * R) * M := by
      refine sum_le_sum fun r hr => (hs r).trans (mul_le_mul_of_nonneg_right ?_ hM)
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ
        (mem_range.mp hr)))
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.add_mul, Nat.one_mul, pow_add, mul_comm
        ((2 : ℝ) ^ (c * R)) ((2 : ℝ) ^ R), mul_assoc]
      have hlen : (↑(R + 1) : ℝ) ≤ 2 ^ R := by
        exact_mod_cast (show R + 1 ≤ 2 ^ R from Nat.lt_two_pow_self)
      exact mul_le_mul_of_nonneg_right hlen (by positivity)

/-- **An exponential Hamming moment controls the mass on the entire ball.**
This version imposes no bound on the register size. -/
theorem LogicalDimensionGE.exp_mul_ball_le_moment (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hk : 2 ≤ K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hD : 0 < D) (x : ι → X) {v : (ι → X) → ℂ} (hv : v ∈ Q) :
    exp ((ℓ : ℝ) / (160 * D)) * (∑ y with hammingDist x y ≤ R, ‖(Uᴴ *ᵥ v) y‖ ^ 2) ≤
      2 ^ (5 * R) * ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * 2 ^ (hammingDist x y / D) := by
  have ht := hL.exp_mul_ball_of_shells (R := R) h (isSupportedOn_univ _)
    (fun _ _ => isSupportedOn_univ _) hk hd le_rfl (c := 4)
    (a := (ℓ : ℝ) / (160 * D)) (D := D) (fun r hr => by
      push_cast at hr ⊢
      exact ShellFilter.exponential hD hr) x hv
  simpa only [hammingOn_univ] using ht

/-- **Coherent ball test, finite length.** Only the support of the
protected actions and projector in the input picture contributes to
the quadratic distance exponent. The volume of the ball is unrestricted. -/
theorem LogicalDimensionGE.exp_mul_ball_le (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn A)
    (ha : ∀ B ∈ L, (Uᴴ * B * U).IsSupportedOn A) (hk : 2 ≤ K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hA : A.card ≤ N) (hn : 1 < N) (hl : ℓ ≤ N)
    (x : ι → X) (ψ : EuclideanSpace ℂ (ι → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingOn A x y ≤ R) :
    exp ((ℓ : ℝ) ^ 2 / (16 * N)) * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤
      2 ^ (6 * R) * ‖ψ‖ ^ 2 := by
  let a := (ℓ : ℝ) ^ 2 / (16 * N)
  let f (y : ι → X) := if hammingOn A x y ≤ R then exp a else 0
  refine mul_projector_le_of_diagonal Q U f (fun y => by unfold f; split <;> positivity)
    (by positivity) (by positivity) ?_ ψ (fun y hy => (ite_eq_left (hψ y hy)).ge)
  intro v hv
  have ht := hL.exp_mul_ball_of_shells (R := R) h hq ha hk hd hA (c := 5)
    (a := a) (D := 0) (fun r hr => by
      push_cast at hr ⊢
      exact ShellFilter.finite hn hl hr) x hv
  have he : ‖WithLp.toLp 2 (Uᴴ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ :=
    Matrix.norm_eq_of_mulVec_eq (show Uᴴ ∈ unitaryGroup (ι → X) ℂ from
      Unitary.star_mem h.unitary) rfl
  rw [← he, EuclideanSpace.norm_sq_eq]
  simp only [f, mul_ite, mul_zero, ← sum_filter, ← sum_mul]
  rw [mul_comm _ (exp a)]
  simpa only [Nat.div_zero, pow_zero, mul_one] using ht

end QCode
