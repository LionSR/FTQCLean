/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.ApproximateQEC

/-!
# Overlap of two decoding tests

For a decoder D, the map taking X to the vector of traces of Dᵢ X
computes the amplitudes of a maximally entangled test. Its adjoint
lifts a vector of amplitudes back into the space of encoders.

The crucial estimate is `KrausFamily.bellAdjoint_cross_le`. For two
decoders on disjoint systems the overlap of the lifted tests is at
most the mean squared norm of their input amplitudes, independently
of every dimension. We regroup the sums so that each decoder acts
on the other test's amplitudes and apply trace preservation. This
gives a direct Kraus proof of the disjoint case of the overlap
principle in Kondra et al., arXiv:2608.01308, Lemma S4.
-/

open Matrix Finset Capacity

namespace KrausFamily

variable {A B k : Type} [Fintype A] [Fintype B] [Fintype k]

/-- The unnormalized adjoint of the trace-amplitude map. -/
noncomputable def bellAdjoint (D : KrausFamily A k) (x : D.Index → ℂ) : Matrix A k ℂ :=
  of fun a r => ∑ i, star (D.op i r a) * x i

theorem bellAdjoint_pairing (D : KrausFamily A k) (x : D.Index → ℂ) (X : Matrix A k ℂ) :
    ∑ a, ∑ r, X a r * star (D.bellAdjoint x a r) =
      ∑ i, (D.op i * X).trace * star (x i) := by
  simp only [bellAdjoint, of_apply, star_sum, star_mul, star_star, Matrix.trace,
    diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun a i => X a _ * (star (x i) * D.op i _ a))]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  ring

/-- A single decoding test has squared operator norm at most the
logical dimension. Dual form of `ApproxQEC.sum_normSq_trace_op_mul_le`. -/
theorem hsNormSq_bellAdjoint_le [DecidableEq A] {D : KrausFamily A k} (hD : D.IsTP)
    (x : D.Index → ℂ) :
    hsNormSq (D.bellAdjoint x) ≤ Fintype.card k * ∑ i, Complex.normSq (x i) := by
  let X := D.bellAdjoint x
  have he : (hsNormSq X : ℂ) = ∑ i, (D.op i * X).trace * star (x i) := by
    rw [← bellAdjoint_pairing]
    simp only [hsNormSq, Complex.ofReal_sum, X, Complex.star_def, Complex.mul_conj]
  have hc := normSq_sum_mul_le (fun i => (D.op i * X).trace) (fun i => star (x i))
  rw [← he, Complex.normSq_ofReal] at hc
  simp only [Complex.star_def, Complex.normSq_conj] at hc
  have hp : 0 ≤ ∑ i, Complex.normSq (x i) := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rcases (hsNormSq_nonneg X).eq_or_lt with hz | hx
  · exact hz.ge.trans (by positivity)
  apply le_of_mul_le_mul_left _ hx
  refine hc.trans ((mul_le_mul_of_nonneg_right
    (ApproxQEC.sum_normSq_trace_op_mul_le hD X) hp).trans_eq ?_)
  ring

/-- Select input basis vectors, keeping the Kraus indices unchanged. -/
def columns (D : KrausFamily A k) (f : B → A) : KrausFamily B k :=
  ⟨D.Index, fun i => of fun r b => D.op i r (f b)⟩

omit [Fintype A] [Fintype B] in
theorem IsTP.columns [DecidableEq A] [DecidableEq B] {D : KrausFamily A k}
    (hD : D.IsTP) {f : B → A} (hf : Function.Injective f) : (D.columns f).IsTP := by
  rw [isTP_iff_effect_eq_one]
  ext b b'
  have h := congrFun (congrFun (isTP_iff_effect_eq_one.1 hD) (f b)) (f b')
  simpa only [effect, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    KrausFamily.columns, of_apply, Matrix.one_apply, hf.eq_iff] using! h

private theorem reorder {I J : Type} [Fintype I] [Fintype J] (f : A → B → I → J → ℂ) :
    ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ i, ∑ j, ∑ b, ∑ a, f a b i j := by
  simp_rw [← Fintype.sum_prod_type' (fun i j => f _ _ i j)]
  rw [← Fintype.sum_prod_type' (fun a b => ∑ ij : I × J, f a b ij.1 ij.2), Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => Finset.sum_comm

omit [Fintype k] in
private theorem cross_eq (D : KrausFamily A k) (E : KrausFamily B k)
    (X : Matrix B D.Index ℂ) (Y : Matrix A E.Index ℂ) (r : k) :
    ∑ a, ∑ b, (D.bellAdjoint (X b) a r * star (E.bellAdjoint (Y a) b r)).re =
      ∑ i, ∑ j, ((E.op j * X) r i * star ((D.op i * Y) r j)).re := by
  simp only [← Complex.re_sum]
  congr 1
  simp only [bellAdjoint, of_apply, Matrix.mul_apply, star_sum, star_mul, star_star,
    Finset.sum_mul_sum]
  rw [reorder]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  ring

theorem abs_re_pair_le (z w : ℂ) :
    |(z * star w).re| ≤ (Complex.normSq z + Complex.normSq w) / 2 := by
  rw [Complex.star_def]
  rw [abs_le]
  constructor
  · linarith only [Complex.normSq_nonneg (z + w), Complex.normSq_add z w]
  linarith only [Complex.normSq_nonneg (z - w), Complex.normSq_sub z w]

/-- Overlap after exchanging the private systems of the two decoding
tests. X carries the Kraus index of D and a basis index of the input
of E, and conversely for Y. -/
theorem bellAdjoint_cross_le [DecidableEq A] [DecidableEq B]
    {D : KrausFamily A k} {E : KrausFamily B k} (hD : D.IsTP) (hE : E.IsTP)
    (X : Matrix B D.Index ℂ) (Y : Matrix A E.Index ℂ) :
    |∑ r, ∑ a, ∑ b, (D.bellAdjoint (X b) a r * star (E.bellAdjoint (Y a) b r)).re| ≤
      (hsNormSq X + hsNormSq Y) / 2 := by
  simp_rw [cross_eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
        abs_re_pair_le ((E.op j * X) r i) ((D.op i * Y) r j)))).trans_eq ?_)
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [← ApproxQEC.sum_hsNormSq_op_mul hE X, ← ApproxQEC.sum_hsNormSq_op_mul hD Y]
  congr 2
  · simp only [hsNormSq]
    rw [Finset.sum_comm (f := fun j r => ∑ i, Complex.normSq ((E.op j * X) r i))]
    exact sum_congr rfl fun r _ => Finset.sum_comm
  exact Finset.sum_comm

end KrausFamily
