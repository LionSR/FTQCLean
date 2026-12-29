/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.CompressedMoment
import FTQCLean.Quantum.Code.DiagonalConverse
import FTQCLean.Quantum.Code.SpreadOverlap
import FTQCLean.ForMathlib.Probability.ColoredMoment
import Mathlib.InformationTheory.Hamming

/-!
# Hamming tails of a pulled-back code projection

Start with a basis input, run a bounded-spread unitary, apply the
commuting code projector, and undo the unitary. Measure in the input
basis. Even if the code contains arbitrary unprotected space, the
unnormalized outcome distribution satisfies a dimension-independent
exponential moment bound in the Hamming distance to the input.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QCode

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {U : Matrix (ι → X) (ι → X) ℂ}
    {Q : QCode (ι → X)} {C : κ → Matrix (ι → X) (ι → X) ℂ}

private def failures (x y : ι → X) : Finset ι := univ.filter fun i => x i ≠ y i

private noncomputable def tilt (U : Matrix (ι → X) (ι → X) ℂ) (x : ι → X)
    (S : Finset ι) : Matrix (ι → X) (ι → X) ℂ :=
  U * diagonal (fun y => (2 : ℂ) ^ (failures x y ∩ S).card) * Uᴴ

private theorem inputTests_tilt (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X) :
    (inputTests hu x).DoubleMoment (tilt U x) where
  empty := by
    simpa [tilt, diagonal_one] using (show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hu)
  nonneg S := by
    have h₀ : 0 ≤ fun y => (2 : ℂ) ^ (failures x y ∩ S).card :=
      fun y => pow_nonneg (by norm_num) _
    exact ((PosSemidef.diagonal h₀).mul_mul_conjTranspose_same U).nonneg
  insert i S hi := by
    let D (S : Finset ι) := diagonal (fun y => (2 : ℂ) ^ (failures x y ∩ S).card)
    have hD : D (insert i S) = D S + D S - basisProjector x {i} * D S := by
      unfold D basisProjector
      rw [diagonal_mul_diagonal, diagonal_add, diagonal_sub]
      congr 1
      funext y
      by_cases h : x i = y i
      · have he : failures x y ∩ insert i S = failures x y ∩ S := by
          ext j
          by_cases hh : j = i <;> simp [failures, hh, h]
        simp [he, h]
      · have he : failures x y ∩ insert i S = insert i (failures x y ∩ S) := by
          ext j
          by_cases hh : j = i <;> simp [failures, hh, h]
        simp [he, hi, Ne.symm h, pow_succ, mul_two]
    have he : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hu
    change U * D (insert i S) * Uᴴ = U * D S * Uᴴ + U * D S * Uᴴ -
      (U * basisProjector x {i} * Uᴴ) * (U * D S * Uᴴ)
    rw [hD, Matrix.mul_assoc (U * basisProjector x {i}), ← Matrix.mul_assoc Uᴴ,
      ← Matrix.mul_assoc Uᴴ, he, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]

variable [Finite κ]

private theorem CheckedBy.tilt_le (hQ : Q.CheckedBy C) (hu : U ∈ unitaryGroup (ι → X) ℂ)
    (x : ι → X) (S : Finset ι) (hs : (S : Set ι).Pairwise fun i j => ∀ a,
      Commute (C a) ((inputTests hu x).joint {i}) ∨
      Commute (C a) ((inputTests hu x).joint {j})) :
    ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ U.col x)) y‖ ^ 2 *
      2 ^ (failures x y ∩ S).card ≤ 1 := by
  let J := (inputTests hu x).joint S
  have hfix : J *ᵥ U.col x = U.col x := by
    conv_lhs => rhs; rw [← inputTests_apply hu x]
    rw [mulVec_mulVec, show J = _ from rfl, (inputTests hu x).union,
      union_eq_right.mpr (subset_univ _), inputTests_apply]
  have hh : J.IsHermitian := (inputTests hu x).hermitian _
  have h₀ : (1 - J * (Q.projMatrix * tilt U x S * Q.projMatrix) * J).PosSemidef :=
    (sub_nonneg.mpr (hQ.doubleMoment_le_one (inputTests_tilt hu x) S hs)).posSemidef
  have hv : (star (U.col x) ⬝ᵥ U.col x).re = 1 := by
    calc
      _ = ‖prepared U x‖ ^ 2 := re_star_dotProduct_self_eq_norm_sq _
      _ = 1 := by rw [norm_prepared hu, one_pow]
  have he := h₀.re_dotProduct_nonneg (U.col x)
  change 0 ≤ Complex.re (star (U.col x) ⬝ᵥ _ *ᵥ U.col x) at he
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, hv, sub_nonneg,
    ← mulVec_mulVec, hfix, ← mulVec_mulVec, Matrix.star_dotProduct_mulVec, hh.eq, hfix,
    QCode.star_dotProduct_projMatrix_mul_mul_mulVec] at he
  have hm := re_dotProduct_diagonal U
    (fun y => (2 : ℝ) ^ (failures x y ∩ S).card) (Q.projMatrix *ᵥ U.col x)
  simp only [Complex.ofReal_pow, Complex.ofReal_ofNat] at hm
  rwa [← hm]

variable [Fintype κ] {s t w δ : ℕ}

/-- **Backwards Hamming moment.** The coefficient of a basis
outcome `y` is its joint probability with passing the code test.
The exponential rate depends on spread, weight and degree alone. -/
theorem CheckedBy.sum_pow_hammingDist_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t) (x : ι → X) :
    let D := 1 + s * δ * (t * w - 1)
    ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ U.col x)) y‖ ^ 2 * 2 ^ (hammingDist x y / D) ≤ 1 := by
  intro D
  let E (i : ι) (a : κ) := Commute (C a) ((inputTests h.unitary x).joint {i})
  let R (i j : ι) := ∀ a, E i a ∨ E j a
  obtain ⟨_, N, _, _, hi, hn, hsep⟩ := h.exists_active A hs hw hδ
  exact sum_pow_two_card_div_le (D := D) (by unfold D; omega) R
    (fun _ _ h a => (h a).symm) N hi hn
    (fun i j hij a => (hsep i j hij a).imp (· x) (· x)) (failures x)
    (fun y => ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ U.col x)) y‖ ^ 2) (fun _ => sq_nonneg _)
    (hQ.tilt_le h.unitary x)

end QCode
