/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.SpreadMoment
import FTQCLean.Quantum.Code.Preparation.HammingOperator
import FTQCLean.Quantum.Code.Preparation.Workspace
import FTQCLean.ForMathlib.Coding.ExponentialFilter

/-!
# Linear distance exponent for commuting-projector codes

For any check presentation with weight `w` and degree `δ`, write
`D = 1 + sδ(tw-1)` using truncated subtraction, where `s,t` are forward
and backward spread. If the distance is at least `sℓ+1` and the code
protects at least a qubit, acceptance is at most `exp(-ℓ/(80D))`.
Arbitrarily many discarded workspace sites are allowed.

Compare Bravyi, Lee, Li and Yoshida (arXiv:2405.01332, Theorem 1).
The moment argument controls the full postselection test with explicit
polynomial dependence on the locality and spread parameters. It does
not require distance above a sparsity-dependent threshold.
-/

open Matrix Finset Module Polynomial Real

namespace QCode

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {U : Matrix (ι → X) (ι → X) ℂ}
    {Q : QCode (ι → X)} {L : Set (Matrix (ι → X) (ι → X) ℂ)}
    {s t ℓ K D w δ : ℕ}

/-- The mass on a single input of any logical state is bounded by
its backwards Hamming moment divided by the gain of a signed filter.
The logical state need not be normalized. -/
theorem LogicalDimensionGE.mul_atom_le_moment (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hk : 2 ≤ K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    {a : ℝ} (F : ExponentialFilter ℓ D a) (x : ι → X) {v : (ι → X) → ℂ} (hv : v ∈ Q) :
    a * ‖(Uᴴ *ᵥ v) x‖ ^ 2 ≤ ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * 2 ^ (hammingDist x y / D) := by
  let p (y : ι → X) := F.poly.eval (hammingDist x y : ℝ)
  have hc (B : Matrix (ι → X) (ι → X) ℂ) (hb : B ∈ L) :
      Commute B (Q.projMatrix * (U * diagonal (fun y => (p y : ℂ)) * Uᴴ) * Q.projMatrix) := by
    have he := h.conjugate_mem_siteErrors (diagonal_hammingOn_eval_mem univ x F.poly)
    simp only [hammingOn_univ] at he
    exact commute_compress_of_siteErrors
      (fun E hE => hd _ (hE.trans (Nat.mul_le_mul_left _ F.degree)) B hb) he
  have ht := hL.sum_nonpos_of_exceptions U p hc {x} (by rw [card_singleton]; omega)
    (fun y hy => F.nonpos _ (hammingDist_pos.mpr (by simpa [ne_comm] using hy))) v hv
  let μ (y : ι → X) := ‖(Uᴴ *ᵥ v) y‖ ^ 2
  let g (y : ι → X) := (2 : ℝ) ^ (hammingDist x y / D)
  have h₀ (y : ι → X) : 0 ≤ μ y := sq_nonneg _
  have h₁ (y : ι → X) : (if x = y then a * μ x else 0) ≤ μ y * p y + μ y * g y := by
    by_cases hxy : x = y
    · subst y
      simp only [↓reduceIte, p, hammingDist_self, Nat.cast_zero, g, Nat.zero_div, pow_zero]
      linarith [mul_le_mul_of_nonneg_right F.origin (h₀ x)]
    · rw [ite_eq_right hxy, ← mul_add]
      exact mul_nonneg (h₀ _) (neg_le_iff_add_nonneg.mp
        (F.envelope _ (hammingDist_pos.mpr hxy)))
  have h₂ := sum_le_sum (s := univ) fun y _ => h₁ y
  rw [sum_ite_eq, ite_eq_left (mem_univ _), sum_add_distrib] at h₂
  exact h₂.trans (add_le_of_nonpos_left ht)

/-- Convert a bound on the return moment into a projection bound.
This only uses protection of one qubit, and the moment may include
a penalty for a whole list of check outcomes. -/
theorem LogicalDimensionGE.exp_mul_prepared_of_moment (hL : Q.LogicalDimensionGE L K)
    (hk : 2 ≤ K) (h : Spread U s t)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix)) (x : ι → X)
    {c : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hm : ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ U.col x)) y‖ ^ 2 * 2 ^ (hammingDist x y / D) ≤ c ^ 2) :
    exp ((ℓ : ℝ) / (80 * D)) * ‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2 ≤ c := by
  obtain ⟨F⟩ := ExponentialFilter.exists_exp (d := ℓ) (D := D) hD
  let v := Q.projMatrix *ᵥ U.col x
  have hv : v ∈ Q := Q.projMatrix_mulVec_mem _
  have h₁ := (hL.mul_atom_le_moment h hk hd F x hv).trans hm
  let p := ‖WithLp.toLp 2 v‖ ^ 2
  have hn : (Uᴴ *ᵥ v) x = star v ⬝ᵥ v := by
    change star (U.col x) ⬝ᵥ v = _
    simpa only [Q.projMatrix_mulVec_of_mem hv] using
      (star_projMatrix_mulVec_dotProduct Q (U.col x) v).symm
  have he : p ≤ ‖(Uᴴ *ᵥ v) x‖ := by
    rw [hn]
    exact le_trans (re_star_dotProduct_self_eq_norm_sq v).symm.le (Complex.re_le_norm _)
  have h₂ : (exp ((ℓ : ℝ) / (80 * D)) * p) ^ 2 ≤ c ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul,
      show (↑(2 : ℕ) : ℝ) * ((ℓ : ℝ) / (80 * D)) = (ℓ : ℝ) / (40 * D) by
        push_cast; ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) he 2)
      (exp_pos _).le).trans h₁
  exact le_of_sq_le_sq h₂ hc

variable [Fintype κ] {C : κ → Matrix (ι → X) (ι → X) ℂ}

/-- **Strong distance converse for a protected subsystem.** A commuting
check description is required for the whole subspace. Local errors
need only commute with the protected actions after compression. -/
theorem CheckedBy.exp_mul_prepared_le_of_logicalDimensionGE (hQ : Q.CheckedBy C)
    (hL : Q.LogicalDimensionGE L K) (hk : 2 ≤ K) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix)) (x : ι → X) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (80 * D)) * ‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2 ≤ 1 := by
  intro D
  apply hL.exp_mul_prepared_of_moment hk h hd x zero_le_one (by unfold D; omega)
  rw [one_pow]
  exact hQ.sum_pow_hammingDist_le A hs hw hδ h x

/-- **Linear distance exponent**, with no condition on the code rate,
alphabet size or number of checks. -/
theorem CheckedBy.exp_mul_prepared_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t)
    (hd : Q.DistGE (s * ℓ + 1)) (hk : 2 ≤ finrank ℂ Q) (x : ι → X) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (80 * D)) * ‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2 ≤ 1 := by
  exact hQ.exp_mul_prepared_le_of_logicalDimensionGE Q.logicalDimensionGE_self hk A hs hw hδ
    h hd.commute_logical x

variable {η : Type*} [Fintype η] [DecidableEq η]
    {W : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ}

/-- **Linear distance exponent with unlimited discarded workspace.**
The prefactor and exponent are unchanged by any number of extra sites. -/
theorem CheckedBy.exp_mul_prepared_dataOp_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread W s t)
    (hd : Q.DistGE (s * ℓ + 1)) (hk : 2 ≤ finrank ℂ Q) (x : ι ⊕ η → X) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (80 * D)) *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (prepared W x)‖ ^ 2 ≤ 1 := by
  obtain ⟨A', hs', hw', hδ', _⟩ := exists_dataOp_supports η A hs hw hδ
  rw [← projMatrix_withWorkspace]
  exact hQ.withWorkspace.exp_mul_prepared_le_of_logicalDimensionGE
    Q.logicalDimensionGE_withWorkspace hk A' hs' hw' hδ' h hd.commute_withWorkspace x

end QCode
