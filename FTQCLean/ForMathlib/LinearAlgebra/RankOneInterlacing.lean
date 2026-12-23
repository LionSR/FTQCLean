/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.CourantFischer
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Interlacing for rank-one updates

Let `T` and `T'` be self-adjoint, with eigenvalues `λ₀ ≥ λ₁ ≥ ⋯` and `λ'₀ ≥ λ'₁ ≥ ⋯`.

* `mono_of_form`: if `⟨T x, x⟩ ≤ ⟨T' x, x⟩` for all `x`, then `λₖ ≤ λ'ₖ`.
* `interlace_of_form`: if the quadratic forms of `T` and `T'` agree on `v^⊥` for some vector `v`,
  then `λ'_{k+1} ≤ λₖ`. Intersect the top-`(k+2)` eigenspace of `T'` with `v^⊥` (dimension at
  least `k + 1`) and with the span of the eigenvectors `k, …, n-1` of `T`
  (dimension `n - k`).
* `rank_one_interlacing`: in particular, for a positive semidefinite rank-one update
  `T' = T + c |v⟩⟨v|`, `c ≥ 0`, the eigenvalues interlace:
  `λ'₀ ≥ λ₀ ≥ λ'₁ ≥ λ₁ ≥ ⋯`.

## References

* J. H. Wilkinson, *The Algebraic Eigenvalue Problem*, Oxford (1965), §2.39.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge (2013), Theorem 4.3.9.
-/

open RCLike Module Finset Submodule CourantFischer

namespace RankOneInterlacing

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T T' : E →ₗ[𝕜] E}
  (hT : T.IsSymmetric) (hT' : T'.IsSymmetric)

/-- Comparison of quadratic forms gives comparison of every eigenvalue. -/
theorem mono_of_form (h : ∀ x, re (inner 𝕜 (T x) x) ≤ re (inner 𝕜 (T' x) x)) (k : Fin n) :
    hT.eigenvalues hn k ≤ hT'.eigenvalues hn k := by
  obtain ⟨V, hVdim, hV⟩ := exists_subspace_le hn hT k
  obtain ⟨x, hxV, hx0, hx⟩ := exists_mem_le_of_finrank hn hT' k V hVdim.ge
  have h1 := hV x hxV
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right ((h1.trans (h x)).trans hx) hx2

include hn in
lemma finrank_orthogonal_singleton_ge (v : E) : n - 1 ≤ finrank 𝕜 (𝕜 ∙ v)ᗮ := by
  have h := (𝕜 ∙ v).finrank_add_finrank_orthogonal
  have h1 : finrank 𝕜 (𝕜 ∙ v) ≤ 1 := by
    by_cases hv : v = 0
    · rw [hv, span_singleton_eq_bot.2 rfl, finrank_bot]; omega
    · rw [finrank_span_singleton hv]
  omega

/-- If the forms of `T` and `T'` agree on `v^⊥`, then `λ'_{k+1} ≤ λₖ`. -/
theorem interlace_of_form (v : E)
    (h : ∀ x, inner 𝕜 v x = 0 → re (inner 𝕜 (T' x) x) = re (inner 𝕜 (T x) x))
    (k : ℕ) (hk : k + 1 < n) :
    hT'.eigenvalues hn ⟨k + 1, hk⟩ ≤ hT.eigenvalues hn ⟨k, by omega⟩ := by
  set W := span 𝕜 (Set.range fun i : (Iic (⟨k + 1, hk⟩ : Fin n)) => hT'.eigenvectorBasis hn i)
  have hW : finrank 𝕜 W = k + 2 := by rw [finrank_span, Fin.card_Iic]
  set P := (𝕜 ∙ v)ᗮ
  have hP : n - 1 ≤ finrank 𝕜 P := finrank_orthogonal_singleton_ge hn v
  have hWP : k + 1 ≤ finrank 𝕜 ↥(W ⊓ P) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W P
    have hsup : finrank 𝕜 ↥(W ⊔ P) ≤ n := hn ▸ Submodule.finrank_le _
    omega
  obtain ⟨x, hxWP, hxB, hx0⟩ := exists_mem_inf_ne_zero hn (W ⊓ P)
    (span 𝕜 (Set.range fun i : (Ici (⟨k, by omega⟩ : Fin n)) => hT.eigenvectorBasis hn i))
    (by rw [finrank_span, Fin.card_Ici]; dsimp only; omega)
  have h1 := le_of_mem_top hn hT' ⟨k + 1, hk⟩ (mem_inf.1 hxWP).1
  have h2 := le_of_mem_bot hn hT ⟨k, by omega⟩ hxB
  have hv : inner 𝕜 v x = 0 := mem_orthogonal_singleton_iff_inner_right.1 (mem_inf.1 hxWP).2
  rw [h x hv] at h1
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (h1.trans h2) hx2

/-- **Interlacing for a rank-one update** `T' = T + c |v⟩⟨v|`, `c ≥ 0`:
`λₖ ≤ λ'ₖ` and `λ'_{k+1} ≤ λₖ`. -/
theorem rank_one_interlacing (v : E) {c : ℝ} (hc : 0 ≤ c)
    (hTT' : ∀ x, T' x = T x + ((c : 𝕜) * inner 𝕜 v x) • v) (k : ℕ) (hk : k + 1 < n) :
    hT.eigenvalues hn ⟨k + 1, hk⟩ ≤ hT'.eigenvalues hn ⟨k + 1, hk⟩ ∧
      hT'.eigenvalues hn ⟨k + 1, hk⟩ ≤ hT.eigenvalues hn ⟨k, by omega⟩ := by
  have hform : ∀ x, re (inner 𝕜 (T' x) x) =
      re (inner 𝕜 (T x) x) + c * ‖inner 𝕜 v x‖ ^ 2 := fun x => by
    have e : (starRingEnd 𝕜) ((c : 𝕜) * inner 𝕜 v x) * inner 𝕜 v x =
        ((c * ‖inner 𝕜 v x‖ ^ 2 : ℝ) : 𝕜) := by
      rw [map_mul, conj_ofReal, mul_assoc, RCLike.conj_mul]; push_cast; ring
    rw [hTT', inner_add_left, inner_smul_left, map_add, e, ofReal_re]
  refine ⟨mono_of_form hn hT hT' (fun x => ?_) _, interlace_of_form hn hT hT' v (fun x hx => ?_)
    k hk⟩
  · rw [hform]; nlinarith [sq_nonneg ‖inner 𝕜 v x‖]
  · rw [hform, hx, norm_zero]; ring

end RankOneInterlacing
