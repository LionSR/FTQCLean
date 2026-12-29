/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.LinePacking
import FTQCLean.Quantum.Channel.UnitaryTransfer

/-!
# Testing an instrument through conserved observables

Averaging the simultaneous input and output actions of a finite unitary
group projects the operator space onto its commutant. Every branch target
in this commutant passes at most the projected fraction. The bound uses
only the unconditional channel even for branch-dependent targets.
-/

open Finset Matrix

namespace KrausFamily

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype G] [Group G]

local notation "M" => Matrix ι ι ℂ

open scoped Matrix.Norms.Frobenius in
omit [Nonempty ι] in
/-- Any unitary input and output observables have normalized transfer
of modulus at most one, even if the channel is not unital. -/
theorem IsTP.norm_transfer_le {K : KrausFamily ι ι} (h : K.IsTP) {P R : M}
    (hp : P ∈ unitaryGroup ι ℂ) (hr : R ∈ unitaryGroup ι ℂ) :
    ‖K.transfer P R‖ ≤ Fintype.card ι := by
  rw [transfer_eq_coefficient, Matrix.IsHSReflection.coefficient, ← h.sum_sq_norm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_hsPair_le _ _).trans_eq ?_)
  have hn := hsPair_twoSided_unitary hp hr (K.op i) (K.op i)
  rw [hsPair_self, hsPair_self, Complex.ofReal_inj, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hn
  rw [hn, sq]

/-- A reference test with any choice of target commuting with the
representation on each record is bounded by the mean transfer over
that representation. No absolute values are needed. -/
theorem instrumentScore_group (K : KrausFamily ι ι) (Z : K.Index → M) (ρ : G →* M)
    (hu : ∀ x, ρ x ∈ unitaryGroup ι ℂ)
    (hz : ∀ x i, twoSided (ρ x) (ρ x) (Z i) = Z i) :
    Fintype.card G * (K.instrumentScore Z * Fintype.card ι) ≤
      ∑ x, (K.transfer (ρ x) (ρ x)).re := by
  let Y := fun x i => twoSided (ρ x) (ρ x) (K.op i)
  have hs (x : G) (i : K.Index) : hsPair (Z i) (Y x i) = hsPair (Z i) (K.op i) := by
    have h := hsPair_twoSided_unitary (hu x) (hu x) (Z i) (K.op i)
    rw [hz] at h
    exact h
  have hi (x : G) : (ρ x)ᴴ = ρ x⁻¹ := by
    have hx : (ρ x)ᴴ * ρ x = 1 := mem_unitaryGroup_iff'.mp (hu x)
    rw [← Matrix.one_mul (ρ x⁻¹), ← hx, Matrix.mul_assoc, ← map_mul, mul_inv_cancel,
      map_one, Matrix.mul_one]
  have ht (x : G) : (∑ y, (∑ i, hsPair (Y x i) (Y y i)).re) =
      ∑ y, (K.transfer (ρ y) (ρ y)).re := by
    simp only [Y, sum_hsPair_twoSided, hi, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft (x⁻¹)) (fun y => (K.transfer (ρ y) (ρ y)).re)
  have h := lineWeight_gram Z K.op Y hs
  simp only [ht, sum_const, card_univ, nsmul_eq_mul] at h
  rw [instrumentScore, div_mul_cancel₀ _ (by positivity)]
  exact le_of_mul_le_mul_left h (by positivity : (0 : ℝ) < Fintype.card G)

end KrausFamily
