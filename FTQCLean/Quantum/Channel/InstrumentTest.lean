/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.Reflections
import FTQCLean.Quantum.Channel.KrausFamily

/-!
# A two-observable converse for projective instruments

The input is maximally entangled with a reference. Each reported label specifies one
target Choi vector. The score is the total probability of passing the corresponding
rank-one test. We work first in Kraus coordinates, allowing even the refined Kraus
index to determine the label. See `InstrumentChoi` for the representation by output maps.
-/

open Finset Matrix Matrix.IsHSReflection
open scoped Matrix.Norms.Frobenius

namespace KrausFamily

variable {ι : Type} [Fintype ι]

local notation "M" => Matrix ι ι ℂ

/-- Probability of passing the target Choi-line test. This uses normalized input and
counts every refined outcome, including those with a zero target (automatic rejection). -/
noncomputable def instrumentScore (K : KrausFamily ι ι) (target : K.Index → M) : ℝ :=
  (∑ i, lineWeight (target i) (K.op i)) / Fintype.card ι

theorem instrumentScore_nonneg (K : KrausFamily ι ι) (target : K.Index → M) :
    0 ≤ K.instrumentScore target := by
  unfold instrumentScore lineWeight
  positivity

theorem IsTP.sum_sq_norm [DecidableEq ι] {K : KrausFamily ι ι} (hK : K.IsTP) :
    (∑ i, ‖K.op i‖ ^ 2) = (Fintype.card ι : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast, ← Matrix.trace_one (R := ℂ),
    ← isTP_iff_effect_eq_one.mp hK, effect, Matrix.trace_sum]
  exact sum_congr rfl fun i _ => (hsPair_self _).symm

theorem IsTP.instrumentScore_le_one [DecidableEq ι] [Nonempty ι] {K : KrausFamily ι ι}
    (hK : K.IsTP) (target : K.Index → M) : K.instrumentScore target ≤ 1 := by
  rw [instrumentScore, div_le_one (by positivity), ← hK.sum_sq_norm]
  refine sum_le_sum fun i _ => ?_
  by_cases ht : target i = 0
  · simp [lineWeight, ht]
  rw [lineWeight, div_le_iff₀ (pow_pos (norm_pos_iff.mpr ht) 2), mul_comm]
  simpa only [mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_hsPair_le (target i) (K.op i)) 2

/-- Unnormalized diagonal transfer coefficient in the Heisenberg picture. -/
noncomputable def transfer (K : KrausFamily ι ι) (P : M) : ℂ :=
  (K.adjoint.map P * Pᴴ).trace

/-- Conjugation acting additively on the Hilbert–Schmidt space. -/
noncomputable def conjugation (P : M) : M →+ M := (single P).map.toAddMonoidHom

theorem conjugation_apply (P X : M) : conjugation P X = P * X * Pᴴ := map_single P X

theorem conjugation_mul (P Q : M) : conjugation (P * Q) =
    (conjugation P).comp (conjugation Q) := by
  ext X : 1
  simp only [AddMonoidHom.comp_apply, conjugation_apply, conjTranspose_mul, Matrix.mul_assoc]

theorem conjugation_commute {P Q : M} (h : P * Q = Q * P) :
    Function.Commute (conjugation P) (conjugation Q) := by
  intro X
  change ((conjugation P).comp (conjugation Q)) X = ((conjugation Q).comp (conjugation P)) X
  rw [← conjugation_mul, ← conjugation_mul, h]

theorem reflection_conjugation [DecidableEq ι] {P : M} (h : P.IsHermitian) (h2 : P * P = 1) :
    IsHSReflection (conjugation P) where
  inv X := by
    change ((conjugation P).comp (conjugation P)) X = X
    rw [← conjugation_mul, h2, conjugation_apply, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  adj X Y := by
    simp only [hsPair, conjugation_apply, conjTranspose_mul, h.eq,
      Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm P]
    simp only [Matrix.mul_assoc]

private theorem transfer_eq_moment (K : KrausFamily ι ι) (P : M)
    (hp : IsHSReflection (conjugation P)) :
    K.transfer P = (moment (conjugation P) K.op : ℂ) := by
  rw [transfer, map_apply, Matrix.sum_mul, Matrix.trace_sum, moment, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  change (((K.op i)ᴴ * P * ((K.op i)ᴴ)ᴴ) * Pᴴ).trace = _
  rw [conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P,
    ← conjugation_apply]
  change hsPair (K.op i) (conjugation P (K.op i)) = _
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, hsPair, ← Matrix.trace_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]
  exact hp.adj _ _

private theorem reflection_comp {A B : Matrix ι ι ℂ →+ Matrix ι ι ℂ}
    (ha : IsHSReflection A) (hb : IsHSReflection B) (hab : Function.Commute A B) :
    IsHSReflection (A.comp B) where
  inv X := by simp only [AddMonoidHom.comp_apply, ← hab (B X), hb.inv, ha.inv]
  adj X Y := by rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ha.adj, hb.adj, hab Y]

/-- If the normalized diagonal transfer coefficients factor on commuting Hermitian
involutions, the score against any targets that the involutions carry to the same
orthogonal line is at most one half. There is no restriction on the Kraus rank. -/
theorem IsTP.instrumentScore_le_half [DecidableEq ι] [Nonempty ι] {K : KrausFamily ι ι}
    (hK : K.IsTP) {P Q : M} (hp : P.IsHermitian) (hp2 : P * P = 1)
    (hq : Q.IsHermitian) (hq2 : Q * Q = 1) (hcomm : P * Q = Q * P)
    (hprod : (Fintype.card ι : ℂ) * K.transfer (P * Q) = K.transfer P * K.transfer Q)
    (target : K.Index → M)
    (he : ∀ i, P * target i * Pᴴ = Q * target i * Qᴴ)
    (ho : ∀ i, hsPair (target i) (P * target i * Pᴴ) = 0) :
    K.instrumentScore target ≤ 1 / 2 := by
  have ha := reflection_conjugation hp hp2
  have hb := reflection_conjugation hq hq2
  have hab := conjugation_commute hcomm
  have hc := reflection_comp ha hb hab
  rw [← conjugation_mul] at hc
  rw [transfer_eq_moment _ _ ha, transfer_eq_moment _ _ hb, transfer_eq_moment _ _ hc,
    conjugation_mul] at hprod
  have h := ha.two_mul_sum_lineWeight_le hb hab target K.op
    (by simpa only [conjugation_apply] using he)
    (by simpa only [conjugation_apply] using ho) (by
      rw [hK.sum_sq_norm]
      apply Complex.ofReal_injective
      push_cast
      exact hprod)
  rw [hK.sum_sq_norm] at h
  rw [instrumentScore, div_le_iff₀ (by positivity)]
  linarith only [h]

end KrausFamily
