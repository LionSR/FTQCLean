/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.KyFan

/-!
# Subadditivity of Ky Fan sums

For self-adjoint `T` on an `n`-dimensional space with eigenvalues `λ₀ ≥ λ₁ ≥ ⋯`, write
`Fₖ(T) = λ₀ + ⋯ + λ_{k-1}` for the Ky Fan `k`-sum.  By Ky Fan's maximum principle,
`Fₖ(T) = max ∑ᵢ re ⟪T uᵢ, uᵢ⟫` over orthonormal `k`-families, so:

* `kyFan_add_le`: `Fₖ(S + T) ≤ Fₖ(S) + Fₖ(T)`.  Together with `Fₙ = tr`, this says that the
  spectrum of `S + T` is majorized by `λ(S) + λ(T)` (Fan 1949);
* `kyFan_smul_le`: `Fₖ(c T) ≤ c Fₖ(T)` for `c ≥ 0`;
* `kyFan_convex`: `Fₖ` is convex.  The case `k = 1` gives convexity of `λ_max`
  (`eigenvalue_zero_convex`).
-/

open RCLike Module Finset CourantFischer

namespace KyFanSubadditive

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n)

/-- The Ky Fan `k`-sum. -/
noncomputable def kyFan {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (k : ℕ) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < k), hT.eigenvalues hn j

/-- The Ky Fan sum is attained by the top eigenvectors. -/
lemma kyFan_eq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (k : ℕ) :
    kyFan hn hT k = ∑ j : (univ.filter fun j : Fin n => (j : ℕ) < k),
      re (inner 𝕜 (T (hT.eigenvectorBasis hn j)) (hT.eigenvectorBasis hn j)) := by
  rw [kyFan, ← KyFan.sum_eigenvectors hn hT k]
  exact (sum_coe_sort _ _).symm

/-- **Ky Fan's maximum principle**, upper half: any orthonormal family of size `k ≤ n`. -/
lemma sum_le_kyFan {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {ι : Type*} [Fintype ι] (u : ι → E)
    (hu : Orthonormal 𝕜 u) : ∑ i, re (inner 𝕜 (T (u i)) (u i)) ≤ kyFan hn hT (Fintype.card ι) :=
  KyFan.sum_le hn hT u hu

/-- The top `k` eigenvectors, indexed by the filter subtype, are orthonormal. -/
lemma orthonormal_top {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (k : ℕ) :
    Orthonormal 𝕜 (fun j : (univ.filter fun j : Fin n => (j : ℕ) < k) =>
      hT.eigenvectorBasis hn j) :=
  (hT.eigenvectorBasis hn).orthonormal.comp _ Subtype.val_injective

lemma card_top (k : ℕ) (hk : k ≤ n) :
    Fintype.card (univ.filter fun j : Fin n => (j : ℕ) < k) = k := by
  rw [Fintype.card_coe]; exact KyFan.card_filter_lt hk

/-- **Subadditivity** of the Ky Fan sums. -/
theorem kyFan_add_le {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric) (k : ℕ)
    (hk : k ≤ n) :
    kyFan hn (hS.add hT) k ≤ kyFan hn hS k + kyFan hn hT k := by
  rw [kyFan_eq hn (hS.add hT)]
  have hu := orthonormal_top hn (hS.add hT) k
  have h1 := sum_le_kyFan hn hS _ hu
  have h2 := sum_le_kyFan hn hT _ hu
  rw [card_top k hk] at h1 h2
  simp only [LinearMap.add_apply, inner_add_left, map_add, sum_add_distrib]
  linarith

/-- Positive homogeneity of the Ky Fan sums. -/
theorem kyFan_smul_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (hk : k ≤ n) (hcT : ((c : 𝕜) • T).IsSymmetric) :
    kyFan hn hcT k ≤ c * kyFan hn hT k := by
  rw [kyFan_eq hn hcT]
  have h := sum_le_kyFan hn hT _ (orthonormal_top hn hcT k)
  rw [card_top k hk] at h
  have : ∀ j : (univ.filter fun j : Fin n => (j : ℕ) < k),
      re (inner 𝕜 (((c : 𝕜) • T) (hcT.eigenvectorBasis hn j)) (hcT.eigenvectorBasis hn j)) =
        c * re (inner 𝕜 (T (hcT.eigenvectorBasis hn j)) (hcT.eigenvectorBasis hn j)) :=
    fun j => by rw [LinearMap.smul_apply, inner_smul_left, conj_ofReal, re_ofReal_mul]
  simp only [this, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h hc

/-- **Convexity** of the Ky Fan sums. -/
theorem kyFan_convex {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) (hk : k ≤ n)
    (hST : (((1 - t : ℝ) : 𝕜) • S + ((t : ℝ) : 𝕜) • T).IsSymmetric) :
    kyFan hn hST k ≤ (1 - t) * kyFan hn hS k + t * kyFan hn hT k := by
  rw [kyFan_eq hn hST]
  have hu := orthonormal_top hn hST k
  have h1 := sum_le_kyFan hn hS _ hu
  have h2 := sum_le_kyFan hn hT _ hu
  rw [card_top k hk] at h1 h2
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_smul_left,
    conj_ofReal, map_add, re_ofReal_mul, sum_add_distrib, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1), mul_le_mul_of_nonneg_left h2 ht0]

/-- `λ_max` is convex. -/
theorem eigenvalue_zero_convex {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hpos : 0 < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hST : (((1 - t : ℝ) : 𝕜) • S + ((t : ℝ) : 𝕜) • T).IsSymmetric) :
    hST.eigenvalues hn ⟨0, hpos⟩ ≤
      (1 - t) * hS.eigenvalues hn ⟨0, hpos⟩ + t * hT.eigenvalues hn ⟨0, hpos⟩ := by
  have h := kyFan_convex hn hS hT ht0 ht1 1 hpos hST
  have hone : ∀ {R : E →ₗ[𝕜] E} (hR : R.IsSymmetric),
      kyFan hn hR 1 = hR.eigenvalues hn ⟨0, hpos⟩ := fun hR => by
    rw [kyFan]
    have : (univ.filter fun j : Fin n => (j : ℕ) < 1) = {⟨0, hpos⟩} := by
      ext j; simp [Fin.ext_iff]
    rw [this, sum_singleton]
  rwa [hone, hone, hone] at h

end KyFanSubadditive
