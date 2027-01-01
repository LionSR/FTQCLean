/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.BandComparison
import FTQCLean.Quantum.Code.Preparation.SpreadMoment

/-!
# Hamming moment after coherent energy selection

Apply `U`, project onto any set of outcomes with at most `b` failed
commuting checks, then apply `Uᴴ`. At a parameter `0 < a < 1`, the
unnormalized exponential moment of the final Hamming weight increases
by at most `(1-a)^(-2b)` relative to an initial base-two moment.
The output exponent is slowed by the conflict degree `D` and the
integer `q` satisfying `(1+a/2)^q ≥ 2`.
-/

open Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QCode.CheckBand

variable {ι X κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [Fintype κ] [DecidableEq κ] {Q : QCode (ι → X)} {P : JointTests κ (ι → X)}
    {A : Finset Ω} {V : Ω → QCode (ι → X)} {F : Ω → Finset κ}
    {U : Matrix (ι → X) (ι → X) ℂ} {a : ℝ} {s t w δ b q : ℕ}

private theorem compatible_moment (hQ : Q.CheckBand P A V F)
    (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X) (S : Finset ι)
    (hs : P.Separated (inputTests hu x) S) (ha : 0 < a) (ha' : a < 1)
    (hb : ∀ y ∈ A, (P.hits (inputTests hu x) S (F y)).card ≤ b)
    (v : (ι → X) → ℂ) :
    ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ v)) y‖ ^ 2 * (1 + a / 2) ^ (failures x y ∩ S).card ≤
      ((1 - a)⁻¹ ^ b) ^ 2 * ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * 2 ^ (failures x y ∩ S).card := by
  have hp := hQ.compare_rewards hs ha ha' hb
  rw [noncommProd_inputTests hu x (a / 2) ((inputTests hu x).reward (a / 2)) (fun _ => rfl),
    noncommProd_inputTests hu x 1 ((inputTests hu x).reward 1) (fun _ => rfl),
    one_add_one_eq_two] at hp
  have hh := (le_iff.mp hp).re_dotProduct_nonneg v
  change 0 ≤ Complex.re (star v ⬝ᵥ _ *ᵥ v) at hh
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg,
    QCode.star_dotProduct_projMatrix_mul_mul_mulVec, ← Complex.coe_smul, smul_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hh
  have hd (c : ℝ) (u : (ι → X) → ℂ) := re_dotProduct_diagonal U
    (fun y => c ^ (failures x y ∩ S).card) u
  simp only [Complex.ofReal_pow] at hd
  rwa [← hd, ← hd]

/-- **Width-free Hamming transfer.** Only sectors in the accepted list
must have bounded check cost. The input vector is unrestricted. -/
theorem weighted_hammingDist_le (hQ : Q.CheckBand P A V F)
    (T : κ → Finset ι) (hs : ∀ k, (P.joint {k}).IsSupportedOn (T k))
    (hw : ∀ k, (T k).card ≤ w) (hδ : ∀ i, #{k | i ∈ T k} ≤ δ) (h : Spread U s t)
    (ha : 0 < a) (ha' : a < 1) (hq : 2 ≤ (1 + a / 2) ^ q) (hb : ∀ y ∈ A, (F y).card ≤ b)
    (x : ι → X) (v : (ι → X) → ℂ) :
    let D := 1 + s * δ * (t * w - 1)
    ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ (U *ᵥ v))) y‖ ^ 2 * 2 ^ (hammingDist x y / (q * D)) ≤
      ((1 - a)⁻¹ ^ b) ^ 2 * ∑ y, ‖v y‖ ^ 2 * 2 ^ hammingDist x y := by
  refine h.color_bound T hs hw hδ x (by linarith : 1 ≤ 1 + a / 2) hq _ ?_
  intro S hS
  have hsep : P.Separated (inputTests h.unitary x) S := hS
  have he := hQ.compatible_moment h.unitary x S hsep ha ha'
    (fun y hy => (hsep.card_hits_le (F y)).trans (hb y hy)) (U *ᵥ v)
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem h.unitary
  have hf : Uᴴ *ᵥ (U *ᵥ v) = v := by rw [mulVec_mulVec, hu, one_mulVec]
  rw [hf] at he
  refine he.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (card_le_card inter_subset_left)) (sq_nonneg _)

end QCode.CheckBand
