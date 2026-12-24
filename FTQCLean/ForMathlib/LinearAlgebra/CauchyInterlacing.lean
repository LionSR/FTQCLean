/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.CourantFischer
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Cauchy's interlacing theorem

Let `T` be self-adjoint on an `n`-dimensional inner product space `E`, and let `U ≤ E` be a
subspace of dimension `m`.  The *compression* of `T` to `U` is `T_U = P_U ∘ T|_U : U → U`,
where `P_U` is the orthogonal projection.  For matrices this is a principal `m × m`
submatrix.  It is self-adjoint and its quadratic form is that of `T` restricted to `U`.

**Theorem** (Cauchy interlacing).  With eigenvalues sorted decreasingly and `d = n - m`,

`λ_{k+d}(T) ≤ λ_k(T_U) ≤ λ_k(T)`  for `0 ≤ k < m`.

For `m = n - 1` this is the classical interlacing
`λ₀(T) ≥ λ₀(T_U) ≥ λ₁(T) ≥ λ₁(T_U) ≥ ⋯`.

Both inequalities follow from the Courant–Fischer principle (`CourantFischer`), applied to
subspaces of `U` regarded as subspaces of `E`.
-/

open RCLike Module Submodule CourantFischer

namespace CauchyInterlacing

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The compression `P_U ∘ T|_U` of `T` to the subspace `U`. -/
noncomputable def compress (U : Submodule 𝕜 E) (T : E →ₗ[𝕜] E) : U →ₗ[𝕜] U :=
  (U.orthogonalProjectionOnto : E →L[𝕜] U).toLinearMap ∘ₗ T ∘ₗ U.subtype

lemma inner_compress_left (U : Submodule 𝕜 E) (T : E →ₗ[𝕜] E) (x y : U) :
    inner 𝕜 (compress U T x) y = inner 𝕜 (T x) (y : E) := by
  simp [compress]

lemma inner_compress_right (U : Submodule 𝕜 E) (T : E →ₗ[𝕜] E) (x y : U) :
    inner 𝕜 x (compress U T y) = inner 𝕜 (x : E) (T y) := by
  simp [compress]

/-- The compression of a self-adjoint operator is self-adjoint. -/
theorem isSymmetric_compress (U : Submodule 𝕜 E) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    (compress U T).IsSymmetric := by
  intro x y
  rw [inner_compress_left, inner_compress_right, hT]

variable {n m : ℕ} (hn : finrank 𝕜 E = n) (U : Submodule 𝕜 E) (hm : finrank 𝕜 U = m)
  {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

lemma k_lt (hmn : m ≤ n) (k : Fin m) : (k : ℕ) < n := lt_of_lt_of_le k.isLt hmn

/-- **Upper interlacing**: `λ_k(T_U) ≤ λ_k(T)`. -/
theorem eigenvalues_compress_le (hmn : m ≤ n) (k : Fin m) :
    (isSymmetric_compress U hT).eigenvalues hm k ≤ hT.eigenvalues hn ⟨k, k_lt hmn k⟩ := by
  set hTU := isSymmetric_compress U hT
  obtain ⟨V', hdim, hV'⟩ := exists_subspace_le hm hTU k
  obtain ⟨x, hxV, hx0, hle⟩ := exists_mem_le_of_finrank hn hT ⟨k, k_lt hmn k⟩
    (V'.map U.subtype) (by rw [Submodule.finrank_map_subtype_eq, hdim])
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hxV
  have h1 := hV' y hy
  rw [inner_compress_left] at h1
  have hle' : re (inner 𝕜 (T y) (y : E)) ≤ hT.eigenvalues hn ⟨k, k_lt hmn k⟩ * ‖y‖ ^ 2 := hle
  have hy0 : 0 < ‖y‖ ^ 2 := by
    have : y ≠ 0 := fun h => hx0 (by simp [h])
    positivity
  have : hTU.eigenvalues hm k * ‖y‖ ^ 2 ≤ hT.eigenvalues hn ⟨k, k_lt hmn k⟩ * ‖y‖ ^ 2 :=
    h1.trans hle'
  exact le_of_mul_le_mul_right this hy0

lemma kd_lt (hmn : m ≤ n) (k : Fin m) : (k : ℕ) + (n - m) < n := by
  have := k.isLt; omega

/-- **Lower interlacing**: `λ_{k + (n - m)}(T) ≤ λ_k(T_U)`. -/
theorem le_eigenvalues_compress (hmn : m ≤ n) (k : Fin m) :
    hT.eigenvalues hn ⟨k + (n - m), kd_lt hmn k⟩ ≤
      (isSymmetric_compress U hT).eigenvalues hm k := by
  set hTU := isSymmetric_compress U hT
  set B' := span 𝕜 (Set.range fun i : (Finset.Ici k) => hTU.eigenvectorBasis hm i)
  set W := span 𝕜 (Set.range fun i : (Finset.Iic (⟨k + (n - m), kd_lt hmn k⟩ : Fin n)) =>
    hT.eigenvectorBasis hn i)
  obtain ⟨x, hxW, hxB, hx0⟩ := exists_mem_inf_ne_zero hn W (B'.map U.subtype) (by
    rw [Submodule.finrank_map_subtype_eq, finrank_span, finrank_span, Fin.card_Ici, Fin.card_Iic]
    dsimp only
    have := k.isLt
    omega)
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hxB
  have h1 := le_of_mem_top hn hT _ hxW
  have h2 := le_of_mem_bot hm hTU k hy
  rw [inner_compress_left] at h2
  have h1' : hT.eigenvalues hn ⟨k + (n - m), kd_lt hmn k⟩ * ‖y‖ ^ 2 ≤
      re (inner 𝕜 (T y) (y : E)) := h1
  have hy0 : 0 < ‖y‖ ^ 2 := by
    have : y ≠ 0 := fun h => hx0 (by simp [h])
    positivity
  exact le_of_mul_le_mul_right (h1'.trans h2) hy0

end CauchyInterlacing
