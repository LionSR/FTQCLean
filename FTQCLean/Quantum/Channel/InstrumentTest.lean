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

/-- Unnormalized transfer coefficient for output observable `P` and input observable `R`. -/
noncomputable def transfer (K : KrausFamily ι ι) (P R : M) : ℂ :=
  (K.adjoint.map P * Rᴴ).trace

/-- Left and right action on the Hilbert–Schmidt space. -/
noncomputable def twoSided (P R : M) : M →+ M where
  toFun X := P * X * Rᴴ
  map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]

theorem twoSided_apply (P R X : M) : twoSided P R X = P * X * Rᴴ := rfl

theorem twoSided_mul (P Q R S : M) : twoSided (P * Q) (R * S) =
    (twoSided P R).comp (twoSided Q S) := by
  ext X : 1
  simp only [AddMonoidHom.comp_apply, twoSided_apply, conjTranspose_mul, Matrix.mul_assoc]

theorem twoSided_commute {P Q R S : M} (h : P * Q = Q * P) (h' : R * S = S * R) :
    Function.Commute (twoSided P R) (twoSided Q S) := by
  intro X
  change ((twoSided P R).comp (twoSided Q S)) X = ((twoSided Q S).comp (twoSided P R)) X
  rw [← twoSided_mul, ← twoSided_mul, h, h']

theorem reflection_twoSided [DecidableEq ι] {P R : M}
    (hp : P.IsHermitian) (hp2 : P * P = 1) (hr : R.IsHermitian) (hr2 : R * R = 1) :
    IsHSReflection (twoSided P R) where
  inv X := by
    change ((twoSided P R).comp (twoSided P R)) X = X
    rw [← twoSided_mul, hp2, hr2, twoSided_apply, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
  adj X Y := by
    simp only [hsPair, twoSided_apply, conjTranspose_mul, hp.eq, hr.eq, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm R]
    simp only [Matrix.mul_assoc]

private theorem transfer_eq_moment (K : KrausFamily ι ι) (P R : M)
    (hp : IsHSReflection (twoSided P R)) :
    K.transfer P R = (moment (twoSided P R) K.op : ℂ) := by
  rw [transfer, map_apply, Matrix.sum_mul, Matrix.trace_sum, moment, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  change (((K.op i)ᴴ * P * ((K.op i)ᴴ)ᴴ) * Rᴴ).trace = _
  rw [conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P,
    ← twoSided_apply]
  change hsPair (K.op i) (twoSided P R (K.op i)) = _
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

/-- If two normalized transfer coefficients factor, the score against any targets
that the two reflections carry to the same orthogonal line is at most one half.
The two input observables can be entirely different from the two output observables. -/
theorem IsTP.instrumentScore_le_half [DecidableEq ι] [Nonempty ι] {K : KrausFamily ι ι}
    (hK : K.IsTP) {P Q R S : M} (hp : P.IsHermitian) (hp2 : P * P = 1)
    (hq : Q.IsHermitian) (hq2 : Q * Q = 1) (hcomm : P * Q = Q * P)
    (hr : R.IsHermitian) (hr2 : R * R = 1) (hs : S.IsHermitian) (hs2 : S * S = 1)
    (hcomm' : R * S = S * R)
    (hprod : (Fintype.card ι : ℂ) * K.transfer (P * Q) (R * S) =
      K.transfer P R * K.transfer Q S)
    (target : K.Index → M)
    (hfix : ∀ i, (P * Q) * target i * (R * S)ᴴ = target i)
    (ho : ∀ i, hsPair (target i) (P * target i * Rᴴ) = 0) :
    K.instrumentScore target ≤ 1 / 2 := by
  have ha := reflection_twoSided hp hp2 hr hr2
  have hb := reflection_twoSided hq hq2 hs hs2
  have hab := twoSided_commute hcomm hcomm'
  have hc := reflection_comp ha hb hab
  rw [← twoSided_mul] at hc
  rw [transfer_eq_moment _ _ _ ha, transfer_eq_moment _ _ _ hb, transfer_eq_moment _ _ _ hc,
    twoSided_mul] at hprod
  have he (i : K.Index) : twoSided P R (target i) = twoSided Q S (target i) := by
    have h := hfix i
    rw [← twoSided_apply, twoSided_mul, AddMonoidHom.comp_apply] at h
    exact (congrArg (twoSided P R) h.symm).trans (ha.inv _)
  have h := ha.two_mul_sum_lineWeight_le hb hab target K.op he ho (by
    rw [hK.sum_sq_norm]
    apply Complex.ofReal_injective
    push_cast
    exact hprod)
  rw [hK.sum_sq_norm] at h
  rw [instrumentScore, div_le_iff₀ (by positivity)]
  linarith only [h]

end KrausFamily
