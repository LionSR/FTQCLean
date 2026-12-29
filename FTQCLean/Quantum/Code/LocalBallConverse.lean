/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.BallTest
import FTQCLean.Quantum.Code.LocalDistanceConverse

/-!
# Linear distance exponent for coherent Hamming balls in sparse commuting-projector codes

Combining `QCode.LogicalDimensionGE.exp_mul_ball_le_moment` (`BallTest.lean`) with
`QCode.CheckedBy.weighted_hammingDist_le` (`SpreadMoment.lean`) lifts the length-free
linear distance exponent of `LocalDistanceConverse.lean` from single basis words (`R = 0`)
to **arbitrary coherent superpositions** `ψ` supported on a Hamming ball of radius `R`
around `x`:

`exp (ℓ / (640 * D)) * ‖P (U ψ)‖² ≤ 2 ^ (3 * R) * ‖ψ‖²`,

where `D = 1 + s * δ * (t * w - 1)` depends only on forward/backward spreads `(s, t)` and
check weight/degree `(w, δ)`. There is no dependence on block length `n`, alphabet size,
ball volume, code rate, or discarded workspace size (`CheckedBy.exp_mul_ball_dataOp_le`),
and no sparsity threshold on the distance.
-/

open Matrix Finset Module Real

namespace QCode

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  [Fintype κ] {U : Matrix (ι → X) (ι → X) ℂ}
  {Q : QCode (ι → X)} {L : Set (Matrix (ι → X) (ι → X) ℂ)}
  {C : κ → Matrix (ι → X) (ι → X) ℂ} {s t ℓ K R w δ : ℕ}

/-- **Linear distance exponent for coherent Hamming balls on a protected subsystem.**
Combines the signed shell-filter ball test at scale `2 * D` with weighted Hamming-moment
transfer at `a = 1/2, q = 2`, removing all dependence on register length or ball volume. -/
theorem CheckedBy.exp_mul_ball_le_of_logicalDimensionGE (hQ : Q.CheckedBy C)
    (hL : Q.LogicalDimensionGE L K) (hk : 2 ≤ K) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (x : ι → X) (ψ : EuclideanSpace ℂ (ι → X))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (640 * D)) * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤
      2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  intro D
  have hD : 0 < D := by unfold D; omega
  let v : (ι → X) → ℂ := Q.projMatrix *ᵥ (U *ᵥ ψ.ofLp)
  have hv : v ∈ Q := Q.projMatrix_mulVec_mem _
  let B : Finset (ι → X) := univ.filter fun y => hammingDist x y ≤ R
  have hball := hL.exp_mul_ball_le_moment (R := R) h hk hd (D := 2 * D) (by omega) x hv
  have htrans := hQ.weighted_hammingDist_le A hs hw hδ h x (a := 1 / 2) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) ψ.ofLp
  have hwt : ∑ y, ‖ψ.ofLp y‖ ^ 2 * (1 / 2 : ℝ)⁻¹ ^ hammingDist x y ≤ 2 ^ R * ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : ψ y = 0
    · simp [hy]
    · have hle : (2 : ℝ) ^ hammingDist x y ≤ 2 ^ R :=
        pow_le_pow_right₀ (by norm_num) (hψ y hy)
      rw [one_div, inv_inv, mul_comm (2 ^ R)]
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hball_le : exp ((ℓ : ℝ) / (320 * D)) * (∑ y ∈ B, ‖(Uᴴ *ᵥ v) y‖ ^ 2) ≤
      2 ^ (6 * R) * ‖ψ‖ ^ 2 := by
    have h1 := hball.trans (mul_le_mul_of_nonneg_left (htrans.trans hwt) (by positivity))
    have hexp : (ℓ : ℝ) / (160 * ((2 * D : ℕ) : ℝ)) = (ℓ : ℝ) / (320 * (D : ℝ)) := by
      push_cast
      ring
    have hpow : (2 : ℝ) ^ (5 * R) * (2 ^ R * ‖ψ‖ ^ 2) = 2 ^ (6 * R) * ‖ψ‖ ^ 2 := by
      rw [← mul_assoc, ← pow_add, show 5 * R + R = 6 * R by omega]
    rw [hexp, hpow] at h1
    exact h1
  let p : ℝ := ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2
  have hp_nonneg : 0 ≤ p := sq_nonneg _
  have hproj_eq : star ψ.ofLp ⬝ᵥ (Uᴴ *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    simpa only [Q.projMatrix_mulVec_of_mem hv] using
      (star_projMatrix_mulVec_dotProduct Q (U *ᵥ ψ.ofLp) v).symm
  have hp_eq : p = (star v ⬝ᵥ v).re := (re_star_dotProduct_self_eq_norm_sq v).symm
  have hdot_B : star ψ.ofLp ⬝ᵥ (Uᴴ *ᵥ v) = ∑ y ∈ B, star (ψ.ofLp y) * (Uᴴ *ᵥ v) y := by
    rw [dotProduct, ← sum_filter_add_sum_filter_not univ (fun y => hammingDist x y ≤ R)]
    simp only [Pi.star_apply]
    have h0 : ∑ y ∈ univ.filter (fun y => ¬hammingDist x y ≤ R),
        star (ψ.ofLp y) * (Uᴴ *ᵥ v) y = 0 := by
      refine sum_eq_zero fun y hy => ?_
      have hψ0 : ψ y = 0 := by
        by_contra hne
        exact (mem_filter.mp hy).2 (hψ y hne)
      simp [hψ0]
    rw [h0, add_zero]
  have hp_le_sum : p ≤ ∑ y ∈ B, ‖ψ.ofLp y‖ * ‖(Uᴴ *ᵥ v) y‖ := by
    calc
      p = (star ψ.ofLp ⬝ᵥ (Uᴴ *ᵥ v)).re := by rw [hp_eq, hproj_eq]
      _ ≤ ‖star ψ.ofLp ⬝ᵥ (Uᴴ *ᵥ v)‖ := Complex.re_le_norm _
      _ = ‖∑ y ∈ B, star (ψ.ofLp y) * (Uᴴ *ᵥ v) y‖ := by rw [hdot_B]
      _ ≤ ∑ y ∈ B, ‖star (ψ.ofLp y) * (Uᴴ *ᵥ v) y‖ := norm_sum_le _ _
      _ = ∑ y ∈ B, ‖ψ.ofLp y‖ * ‖(Uᴴ *ᵥ v) y‖ := by
        refine sum_congr rfl fun y _ => ?_
        rw [norm_mul, norm_star]
  have hcs : p ^ 2 ≤ ‖ψ‖ ^ 2 * (∑ y ∈ B, ‖(Uᴴ *ᵥ v) y‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ hp_nonneg hp_le_sum 2
    have hB_le : ∑ y ∈ B, ‖ψ.ofLp y‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => sq_nonneg _
    exact hsq.trans ((Finset.sum_mul_sq_le_sq_mul_sq B (fun y => ‖ψ.ofLp y‖)
      (fun y => ‖(Uᴴ *ᵥ v) y‖)).trans
      (mul_le_mul_of_nonneg_right hB_le (sum_nonneg fun _ _ => sq_nonneg _)))
  have hsq_final : (exp ((ℓ : ℝ) / (640 * D)) * p) ^ 2 ≤ (2 ^ (3 * R) * ‖ψ‖ ^ 2) ^ 2 := by
    calc
      (exp ((ℓ : ℝ) / (640 * D)) * p) ^ 2
          = exp ((ℓ : ℝ) / (320 * D)) * p ^ 2 := by
            rw [mul_pow, ← Real.exp_natCast_mul]
            congr 2
            push_cast
            ring
      _ ≤ exp ((ℓ : ℝ) / (320 * D)) * (‖ψ‖ ^ 2 * ∑ y ∈ B, ‖(Uᴴ *ᵥ v) y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (exp_pos _).le
      _ = ‖ψ‖ ^ 2 * (exp ((ℓ : ℝ) / (320 * D)) * ∑ y ∈ B, ‖(Uᴴ *ᵥ v) y‖ ^ 2) := by ring
      _ ≤ ‖ψ‖ ^ 2 * (2 ^ (6 * R) * ‖ψ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hball_le (sq_nonneg _)
      _ = (2 ^ (3 * R) * ‖ψ‖ ^ 2) ^ 2 := by
            rw [mul_pow, ← pow_mul, show 3 * R * 2 = 6 * R by omega]
            ring
  have hlhs : 0 ≤ exp ((ℓ : ℝ) / (640 * D)) * p := mul_nonneg (exp_pos _).le hp_nonneg
  have hrhs : 0 ≤ (2 : ℝ) ^ (3 * R) * ‖ψ‖ ^ 2 := by positivity
  nlinarith

/-- **Linear distance exponent for arbitrary coherent Hamming balls**, with no condition
on block length, code rate, ball volume, alphabet size, or number of checks. -/
theorem CheckedBy.exp_mul_ball_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t)
    (hd : Q.DistGE (s * ℓ + 1)) (hk : 2 ≤ finrank ℂ Q) (x : ι → X)
    (ψ : EuclideanSpace ℂ (ι → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (640 * D)) * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤
      2 ^ (3 * R) * ‖ψ‖ ^ 2 :=
  hQ.exp_mul_ball_le_of_logicalDimensionGE Q.logicalDimensionGE_self hk A hs hw hδ
    h hd.commute_logical x ψ hψ

variable {η : Type*} [Fintype η] [DecidableEq η]
  {W : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ}

/-- **Linear distance exponent for arbitrary coherent Hamming balls with unlimited
discarded workspace.** Neither the register length nor the workspace size enters the
prefactor or exponent. -/
theorem CheckedBy.exp_mul_ball_dataOp_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread W s t)
    (hd : Q.DistGE (s * ℓ + 1)) (hk : 2 ≤ finrank ℂ Q) (x : ι ⊕ η → X)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (640 * D)) *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (toEuclideanLin W ψ)‖ ^ 2 ≤
        2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  obtain ⟨A', hs', hw', hδ', _⟩ := exists_dataOp_supports η A hs hw hδ
  rw [← projMatrix_withWorkspace]
  exact hQ.withWorkspace.exp_mul_ball_le_of_logicalDimensionGE
    Q.logicalDimensionGE_withWorkspace hk A' hs' hw' hδ' h hd.commute_withWorkspace x ψ hψ

end QCode
