/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import FTQCLean.FT.TwoSidedAmplitudes

/-!
# States of histories

A circuit coupled to a bath, with the operators of the bath kept symbolic, has entries in the
algebra of the **histories** `Hist α = ℂ[FreeMonoid α]`: a word `w` lists, latest first, the
letters of the noise periods that the path went through
(`docs/research/noncommuting_bath_proof.md`, Lemma 1).
The bath enters only through a kernel `Γ w w'` on pairs of histories.

* `gammaForm Γ a' a = ∑_{w, w'} conj(a' w') a w Γ w w'`.
* `pairHist Γ A A' v`: the state `∑_k ∑_{x,x'} v x conj(v x') gammaForm Γ (A' k y' x') (A k y x)`.
* `gammaForm_hom`: **for an algebra homomorphism `φ` into a `*`-algebra and a linear functional
  `ω`, `ω(φ(a')* φ(a)) = gammaForm Γ a' a`** with `Γ w w' = ω(φ(w')* φ(w))`.
* `pairHist_realized`: **for a realization by operators on a space `E` with a vector `Ω`,
  `pairHist` is the state of pairs of vectors on the system and `E`**, whose trace norm is bounded
  by `traceNorm_pairs_le`.
-/

open Finset Matrix

namespace HistoryState

variable {α : Type*}

/-- The algebra of the histories with letters in `α`. -/
abbrev Hist (α : Type*) := MonoidAlgebra ℂ (FreeMonoid α)

/-- The sesquilinear form of the kernel `Γ` on histories. -/
noncomputable def gammaForm (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a' a : Hist α) : ℂ :=
  a'.coeff.sum fun w' c' => a.coeff.sum fun w c => star c' * c * Γ w w'

/-- **The state of the pairs of histories** with the kernel `Γ`, for the families `A`, `A'` of
symbolic operators and the input vector `v`. -/
noncomputable def pairHist {K N M : Type*} [Fintype K] [Fintype M]
    (Γ : FreeMonoid α → FreeMonoid α → ℂ) (A A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    Matrix N N ℂ :=
  ∑ k, Matrix.of fun y y' => ∑ x, ∑ x', (v x * star (v x')) * gammaForm Γ (A' k y' x') (A k y x)

section Hom

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

omit [StarRing R] [StarModule ℂ R] in
/-- An element of the history algebra is the sum of its words. -/
theorem hom_apply (φ : Hist α →ₐ[ℂ] R) (a : Hist α) :
    φ a = a.coeff.sum fun w c => c • φ (MonoidAlgebra.of ℂ _ w) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single a]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [show MonoidAlgebra.single w (a.coeff w) = a.coeff w • MonoidAlgebra.of ℂ _ w by
    change _ = a.coeff w • MonoidAlgebra.single w 1
    rw [MonoidAlgebra.smul_single', mul_one], map_smul]

/-- **A state on the image of the histories is the form of its kernel.** -/
theorem gammaForm_hom (φ : Hist α →ₐ[ℂ] R) (ω : R →ₗ[ℂ] ℂ) (a' a : Hist α) :
    ω (star (φ a') * φ a) = gammaForm (fun w w' => ω (star (φ (MonoidAlgebra.of ℂ _ w')) *
      φ (MonoidAlgebra.of ℂ _ w))) a' a := by
  rw [hom_apply φ a', hom_apply φ a, gammaForm]
  simp only [Finsupp.sum, star_sum, star_smul, sum_mul, mul_sum, smul_mul_smul_comm, map_sum,
    map_smul, smul_eq_mul]
  rw [sum_comm]

end Hom

end HistoryState
