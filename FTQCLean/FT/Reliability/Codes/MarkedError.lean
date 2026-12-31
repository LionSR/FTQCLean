/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Register.QubitOp
import FTQCLean.Quantum.Channel.Twirling
import Mathlib.Analysis.Matrix.Order

/-!
# Projection after a joint error

The norm on Pauli coefficients corresponds to the normalized trace.
For a family of operations with a common bound on the sum of the squares,
one can first discard all terms of the multiplier that cannot reach the
desired Pauli coefficients. We apply this observation both to specified
sites and to a bound on the number of sites.
-/

open Matrix Pauli
open scoped MatrixOrder ComplexOrder

namespace Reliability.MarkedError

noncomputable section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Synthesis of a Pauli expansion. -/
def synth (f : Symp ι F2 → ℂ) : QubitOp ι := ∑ u, f u • (hermBasis ι).op u

/-- Squared norm of the coefficients on T. -/
def mass (T : Finset (Symp ι F2)) (f : Symp ι F2 → ℂ) : ℝ :=
  ∑ v ∈ T, ‖f v‖ ^ 2

/-- Discard coefficients outside T. -/
def cut (T : Finset (Symp ι F2)) (f : Symp ι F2 → ℂ) (v : Symp ι F2) : ℂ :=
  if v ∈ T then f v else 0

/-- The Pauli labels of weight at most t. -/
def ball (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) : Finset (Symp ι F2) :=
  Finset.univ.filter fun u ↦ Symp.weight u ≤ t

/-- The labels of weight at most t off S. -/
def outside (S : Finset ι) (t : ℕ) : Finset (Symp ι F2) :=
  Finset.univ.filter fun u ↦ (Symp.support u \ S).card ≤ t

theorem coeff_synth (f : Symp ι F2 → ℂ) : (hermBasis ι).coeff (synth f) = f :=
  funext ((hermBasis ι).coeff_sum_smul f)

theorem mass_cut (T : Finset (Symp ι F2)) (f : Symp ι F2 → ℂ) :
    mass Finset.univ (cut T f) = mass T f := by
  simp [mass, cut, apply_ite]

private theorem vanish (u w v : Symp ι F2) (h : w + v ≠ u) :
    (hermBasis ι).coeff ((hermBasis ι).op w * (hermBasis ι).op v) u = 0 := by
  rw [HermitianErrorBasis.coeff, hermBasis_op, hermBasis_op, hermBasis_op,
    ← map_mul, ← map_mul, trace_toMatrix, GenPauli.toSymp_mul, GenPauli.toSymp_mul,
    toSymp_herm, toSymp_herm, toSymp_herm, ite_eq_right
      (fun he ↦ h (symp_add_eq_zero_iff.mp he).symm), mul_zero]

/-- Only the labels v that can combine with a nonzero coefficient of A
to give u affect the u coefficient of the product. -/
theorem discard (A : QubitOp ι) (f : Symp ι F2 → ℂ) (T : Finset (Symp ι F2))
    (u : Symp ι F2) (h : ∀ w v, (hermBasis ι).coeff A w ≠ 0 → w + v = u → v ∈ T) :
    (hermBasis ι).coeff (A * synth f) u =
      (hermBasis ι).coeff (A * synth (cut T f)) u := by
  have he (v : Symp ι F2) (hv : v ∉ T) :
      (hermBasis ι).coeff (A * (hermBasis ι).op v) u = 0 := by
    conv_lhs => rw [(hermBasis ι).eq_sum_coeff A]
    simp only [Matrix.sum_mul, Matrix.smul_mul, HermitianErrorBasis.coeff_sum_smul']
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : (hermBasis ι).coeff A w = 0
    · exact mul_eq_zero_of_left hw _
    rw [vanish u w v (fun e ↦ hv (h w v hw e)), mul_zero]
  simp only [synth, Matrix.mul_sum, Matrix.mul_smul, HermitianErrorBasis.coeff_sum_smul']
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ T
  · rw [cut, ite_eq_left hv]
  rw [he v hv, mul_zero, mul_zero]

private theorem parseval (A : QubitOp ι) :
    mass Finset.univ ((hermBasis ι).coeff A) =
      (Fintype.card (ι → F2) : ℝ)⁻¹ * (Aᴴ * A).trace.re := by
  have h := congrArg Complex.re ((hermBasis ι).sum_normSq_coeff A)
  rw [Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul] at h
  simpa only [mass, Complex.normSq_eq_norm_sq] using h

/-- The squared norm bound is paid only once across all outcomes. -/
theorem joint (A : J → QubitOp ι) {c : ℝ} (ha : ∑ j, (A j)ᴴ * A j ≤ (c : ℂ) • (1 : QubitOp ι))
    (D : QubitOp ι) :
    ∑ j, mass Finset.univ ((hermBasis ι).coeff (A j * D)) ≤
      c * mass Finset.univ ((hermBasis ι).coeff D) := by
  have hp := nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha)
  have he := (Complex.nonneg_iff.mp (hp.conjTranspose_mul_mul_same D).trace_nonneg).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul, trace_sub, trace_smul,
    smul_eq_mul, trace_sum, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum,
    Matrix.mul_assoc] at he
  simp only [parseval, conjTranspose_mul, Matrix.mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp he) (by positivity)

/-- A bound for any two collections of input and output labels. The
condition on T only concerns Pauli products with nonzero coefficients. -/
theorem projection (A : J → QubitOp ι) {c : ℝ} (ha : ∑ j, (A j)ᴴ * A j ≤ (c : ℂ) • (1 : QubitOp ι))
    (f : Symp ι F2 → ℂ) (U T : Finset (Symp ι F2))
    (h : ∀ j w v, (hermBasis ι).coeff (A j) w ≠ 0 → w + v ∈ U → v ∈ T) :
    ∑ j, mass U ((hermBasis ι).coeff (A j * synth f)) ≤ c * mass T f := by
  have he := joint A ha (synth (cut T f))
  rw [coeff_synth, mass_cut] at he
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) he
  calc
    _ = mass U ((hermBasis ι).coeff (A j * synth (cut T f))) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [discard (A j) f T u fun w v hw e ↦ h j w v hw (e.symm ▸ hu)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun _ _ _ ↦ sq_nonneg _)

/-- Support estimate. The multiplier can be arbitrary,
including a diagonal density minus the identity. -/
theorem marked (A : J → QubitOp ι) {c : ℝ} (ha : ∑ j, (A j)ᴴ * A j ≤ (c : ℂ) • (1 : QubitOp ι))
    (f : Symp ι F2 → ℂ) (S : Finset ι) (t : ℕ)
    (hs : ∀ j w, (hermBasis ι).coeff (A j) w ≠ 0 → Symp.support w ⊆ S) :
    ∑ j, mass (ball ι t) ((hermBasis ι).coeff (A j * synth f)) ≤
      c * mass (outside S t) f := by
  refine projection A ha f _ _ fun j w v hw hv ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_trans (Finset.card_le_card ?_) (Finset.mem_filter.mp hv).2⟩
  have he := Symp.support_add_subset (-w) (w + v)
  rw [neg_add_cancel_left, Symp.support_neg] at he
  intro i hi
  obtain ⟨hi', hiS⟩ := Finset.mem_sdiff.mp hi
  exact (Finset.mem_union.mp (he hi')).resolve_left fun h ↦ hiS (hs j w hw h)

/-- Degree estimate. Every operator may superpose terms
of weight at most s. The output cutoff t need not equal s. -/
theorem degree (A : J → QubitOp ι) {c : ℝ} (ha : ∑ j, (A j)ᴴ * A j ≤ (c : ℂ) • (1 : QubitOp ι))
    (f : Symp ι F2 → ℂ) (s t : ℕ)
    (hs : ∀ j w, (hermBasis ι).coeff (A j) w ≠ 0 → Symp.weight w ≤ s) :
    ∑ j, mass (ball ι t) ((hermBasis ι).coeff (A j * synth f)) ≤
      c * mass (ball ι (s + t)) f := by
  refine projection A ha f _ _ fun j w v hw hv ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ?_⟩
  have he := Symp.weight_add_le (-w) (w + v)
  rw [neg_add_cancel_left, Symp.weight_neg] at he
  exact he.trans (Nat.add_le_add (hs j w hw) (Finset.mem_filter.mp hv).2)

variable {K : KrausFamily (ι → F2) (ι → F2)}

private theorem effect_le (hk : K.IsTP) :
    ∑ j, (K.op j)ᴴ * K.op j ≤ ((1 : ℝ) : ℂ) • (1 : QubitOp ι) := by
  rw [Complex.ofReal_one, one_smul]
  exact (KrausFamily.isTP_iff_effect_eq_one.mp hk).le

/-- Support estimate for a channel acting jointly on S. -/
theorem channel_marked (hk : K.IsTP) (f : Symp ι F2 → ℂ) (S : Finset ι) (t : ℕ)
    (hs : ∀ j, Matrix.IsSupportedOn (X := fun _ : ι ↦ F2) (K.op j) S) :
    ∑ j, mass (ball ι t) ((hermBasis ι).coeff (K.op j * synth f)) ≤
      mass (outside S t) f := by
  refine le_trans (marked K.op (effect_le hk) f S t ?_) (one_mul _).le
  intro j w hw
  by_contra hn
  have he : ¬ (herm w).support ⊆ S := by simpa [GenPauli.support_def] using hn
  have ht := GenPauli.trace_toMatrix_mul_eq_zero_of_not_subset phaseChar
    isPrimitive_phaseChar_toPhase he (hs j)
  apply hw
  rw [HermitianErrorBasis.coeff, hermBasis_op]
  exact mul_eq_zero_of_right _ ht

/-- Degree estimate for coherent combinations of errors on at most s sites,
with the cutoff t allowed to differ from s. -/
theorem channel_degree (hk : K.IsTP) (f : Symp ι F2 → ℂ) (s t : ℕ)
    (hs : K.IsSiteErrors (X := fun _ : ι ↦ F2) s) :
    ∑ j, mass (ball ι t) ((hermBasis ι).coeff (K.op j * synth f)) ≤
      mass (ball ι (s + t)) f := by
  refine le_trans (degree K.op (effect_le hk) f s t ?_) (one_mul _).le
  intro j w hw
  by_contra hn
  have he := hs j
  rw [← Pauli.span_toMatrix_weight_le] at he
  refine hw ((hermBasis ι).coeff_eq_zero_of_mem_span ?_ he)
  rintro _ ⟨P, hp, rfl⟩
  have hne : (herm w * P).toSymp ≠ 0 := by
    rw [GenPauli.toSymp_mul, toSymp_herm, ne_eq, symp_add_eq_zero_iff]
    intro h
    exact hn (h.symm ▸ (show Symp.weight P.toSymp ≤ s from hp))
  rw [HermitianErrorBasis.coeff, hermBasis_op, ← map_mul, trace_toMatrix,
    ite_eq_right hne, mul_zero]


end

end Reliability.MarkedError
