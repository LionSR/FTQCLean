/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# A linear map with every vector an eigenvector is a scalar

If a linear endomorphism of a vector space sends every vector to a multiple of itself, then it
is multiplication by one scalar. The statement has no restriction on the dimension. This is the
step of quantum error correction that makes the factor by which a corrected error rescales a
state independent of the state.

Source: Gottesman, Proposition 2.2 (p. 31), the superposition argument.

## Main statements

* `LinearMap.exists_eq_smul_id_of_forall_exists_smul`.
* `Matrix.exists_eq_smul_one_of_forall_exists_smul`: the same for a square matrix.
-/

open Matrix

/-- A linear endomorphism of a vector space that sends every vector to a multiple of itself is
multiplication by a scalar. -/
theorem LinearMap.exists_eq_smul_id_of_forall_exists_smul {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (f : V →ₗ[K] V) (h : ∀ v, ∃ c : K, f v = c • v) :
    ∃ c : K, f = c • LinearMap.id := by
  by_cases h0 : ∃ v₀ : V, v₀ ≠ 0
  · obtain ⟨v₀, hv₀⟩ := h0
    obtain ⟨c₀, hc₀⟩ := h v₀
    refine ⟨c₀, LinearMap.ext fun v ↦ ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    by_cases hv : v ∈ Submodule.span K {v₀}
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul, hc₀, smul_comm]
    · obtain ⟨c, hc⟩ := h v
      obtain ⟨d, hd⟩ := h (v + v₀)
      have key : (d - c) • v + (d - c₀) • v₀ = 0 := by
        rw [map_add, hc, hc₀, smul_add] at hd
        rw [sub_smul, sub_smul, ← sub_eq_zero.mpr hd.symm]; abel
      have hdc : d = c := by
        by_contra hne
        apply hv
        refine Submodule.mem_span_singleton.mpr ⟨-(d - c)⁻¹ * (d - c₀), ?_⟩
        rw [mul_smul, neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left key,
          smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
      rw [hdc, sub_self, zero_smul, zero_add, smul_eq_zero, sub_eq_zero] at key
      rw [hc, key.resolve_right hv₀]
  · push Not at h0
    exact ⟨0, LinearMap.ext fun v ↦ by simp [h0 v]⟩

/-- A square matrix that sends every vector to a multiple of itself is a scalar matrix. -/
theorem Matrix.exists_eq_smul_one_of_forall_exists_smul {n K : Type*} [Fintype n]
    [DecidableEq n] [Field K] (A : Matrix n n K) (h : ∀ v : n → K, ∃ c : K, A *ᵥ v = c • v) :
    ∃ c : K, A = c • (1 : Matrix n n K) := by
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_exists_smul A.mulVecLin h
  refine ⟨c, Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)⟩
  simpa using LinearMap.congr_fun hc v
