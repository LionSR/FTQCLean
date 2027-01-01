/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import FTQCLean.FT.Hamiltonian.FaultPaths.TwoSidedAmplitudes

/-!
# States of histories

A circuit coupled to a bath, with the operators of the bath kept symbolic, has entries in the
algebra of the **histories** `Hist α = ℂ[FreeMonoid α]`: a word `w` lists, latest first, the
letters of the noise periods that the path went through
(`docs/research/baths/noncommuting_bath_proof.md`, Lemma 1).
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

section Realized

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The kernel of a realization by operators on `E` with the vector `Ω`. -/
noncomputable def realKernel (φ : Hist α →ₐ[ℂ] Matrix E E ℂ) (Ω : E → ℂ)
    (w w' : FreeMonoid α) : ℂ :=
  star (φ (MonoidAlgebra.of ℂ _ w') *ᵥ Ω) ⬝ᵥ (φ (MonoidAlgebra.of ℂ _ w) *ᵥ Ω)

/-- The vectors of the system and `E` of a family of symbolic operators. -/
noncomputable def realVec {K N M : Type*} [Fintype M] (φ : Hist α →ₐ[ℂ] Matrix E E ℂ)
    (Ω : E → ℂ) (A : K → Matrix N M (Hist α)) (v : M → ℂ) : K × E → N → ℂ :=
  fun q y => ∑ x, v x * (φ (A q.1 y x) *ᵥ Ω) q.2

/-- **A realized kernel gives the state of pairs of vectors** of the system and `E`. -/
theorem pairHist_realized {K N M : Type*} [Fintype K] [Fintype M]
    (φ : Hist α →ₐ[ℂ] Matrix E E ℂ) (Ω : E → ℂ) (A A' : K → Matrix N M (Hist α))
    (v : M → ℂ) :
    pairHist (realKernel φ Ω) A A' v =
      ∑ q : K × E, vecMulVec (realVec φ Ω A v q) (star (realVec φ Ω A' v q)) := by
  have hω : ∀ a' a : Hist α, gammaForm (realKernel φ Ω) a' a =
      star (φ a' *ᵥ Ω) ⬝ᵥ (φ a *ᵥ Ω) := by
    intro a' a
    let ω : Matrix E E ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X => star Ω ⬝ᵥ (X *ᵥ Ω)
        map_add' := fun X Y => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c X => by rw [smul_mulVec, dotProduct_smul]; rfl }
    have h := gammaForm_hom φ ω a' a
    have e : ∀ X Y : Matrix E E ℂ, ω (star X * Y) = star (X *ᵥ Ω) ⬝ᵥ (Y *ᵥ Ω) := by
      intro X Y
      change star Ω ⬝ᵥ ((star X * Y) *ᵥ Ω) = _
      rw [star_eq_conjTranspose, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    rw [e] at h
    rw [h]
    unfold realKernel
    congr 1
    funext w w'
    rw [e]
  have key : ∀ (a b : M → E → ℂ), ∑ e, (∑ x, v x * a x e) * star (∑ x', v x' * b x' e) =
      ∑ x, ∑ x', (v x * star (v x')) * ∑ e, star (b x' e) * a x e := by
    intro a b
    simp only [star_sum, star_mul']
    simp only [Finset.sum_mul_sum]
    conv_rhs => simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun x' _ => sum_congr rfl fun e _ => by ring
  rw [pairHist, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  ext y y'
  simp only [of_apply, hω, Matrix.sum_apply, vecMulVec_apply, realVec, Pi.star_apply]
  rw [key (fun x e => (φ (A k y x) *ᵥ Ω) e) (fun x e => (φ (A' k y' x) *ᵥ Ω) e)]
  rfl

end Realized

section Twist

/-- The words weighted by a character. -/
noncomputable def twistHom (χ : FreeMonoid α →* ℂ) : FreeMonoid α →* Hist α where
  toFun w := χ w • MonoidAlgebra.of ℂ _ w
  map_one' := by simp; rfl
  map_mul' u v := by rw [map_mul, map_mul, smul_mul_smul_comm]

/-- **The twist of the histories by a character**: `w ↦ χ w • w`. -/
noncomputable def twist (χ : FreeMonoid α →* ℂ) : Hist α →ₐ[ℂ] Hist α :=
  MonoidAlgebra.lift ℂ (Hist α) (FreeMonoid α) (twistHom χ)

theorem twist_coeff (χ : FreeMonoid α →* ℂ) (a : Hist α) (w : FreeMonoid α) :
    (twist χ a).coeff w = χ w * a.coeff w := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of u =>
    rw [twist, MonoidAlgebra.lift_of]
    change (χ u • MonoidAlgebra.single u (1 : ℂ)).coeff w = χ w * (MonoidAlgebra.single u 1).coeff w
    rw [MonoidAlgebra.smul_single', mul_one, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  | add a b ha hb => rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, ha, hb, mul_add]
  | smul c a ha => rw [map_smul, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, ha, smul_eq_mul, smul_eq_mul]; ring

/-- `gammaForm` as a sum over supersets of the supports. -/
theorem gammaForm_eq_sum {Γ : FreeMonoid α → FreeMonoid α → ℂ} {a' a : Hist α}
    {s' s : Finset (FreeMonoid α)} (hs' : a'.coeff.support ⊆ s') (hs : a.coeff.support ⊆ s) :
    gammaForm Γ a' a = ∑ w' ∈ s', ∑ w ∈ s, star (a'.coeff w') * a.coeff w * Γ w w' := by
  rw [gammaForm, Finsupp.sum_of_support_subset _ hs' _ (fun w' _ => by simp)]
  refine sum_congr rfl fun w' _ => ?_
  rw [Finsupp.sum_of_support_subset _ hs _ (fun w _ => by simp)]

/-- **The twist moves into the kernel.** -/
theorem gammaForm_twist (χ : FreeMonoid α →* ℂ) (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (a' a : Hist α) :
    gammaForm Γ (twist χ a') (twist χ a) =
      gammaForm (fun w w' => star (χ w') * χ w * Γ w w') a' a := by
  classical
  have hsub : ∀ b : Hist α, (twist χ b).coeff.support ⊆ b.coeff.support := fun b w hw => by
    rw [Finsupp.mem_support_iff, twist_coeff] at hw
    exact Finsupp.mem_support_iff.2 fun h => hw (by rw [h, mul_zero])
  rw [gammaForm_eq_sum (hsub a') (hsub a), gammaForm_eq_sum subset_rfl subset_rfl]
  refine sum_congr rfl fun w' _ => sum_congr rfl fun w _ => ?_
  rw [twist_coeff, twist_coeff, star_mul']
  ring

end Twist

end HistoryState
