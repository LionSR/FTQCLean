/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.ReversibleArithmetic
import QICLean.Channel.KrausMap.KrausFamilyAncilla
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# The polynomial-code SUM syndrome half-round

The data word controls an addition into a fresh target uniform on a classical
additive code. The coherent operator retains that target. Slicing it at any
raw target word gives a scalar times the projector onto one coset.

A reference is included in the input basis using the projection to the data
word as the control. The matrix identities apply to arbitrary joint operators.

## Source calculation

In Aharonov–Ben-Or, DOI 10.1137/S0097539799359385, published §4.10,
the basis-word arrow suppresses the codeword component of the data.
For data word `w + e` and target word `u`, a SUM sends the target to
`u + w + e`. The target becomes uniform on `C + e` after summing over
`u ∈ C`, since translation by `w ∈ C` permutes `C`.
`coherentSyndromeOp_apply` and `syndromeBranch_on_coset` give the literal
basis action and the resulting linear identity, respectively.
-/

open scoped Matrix
open Matrix BigOperators
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

section Syndrome

attribute [local instance] Classical.propDecidable

variable {A W : Type} [Fintype A] [DecidableEq A] [AddCommGroup W] [Fintype W]
  [DecidableEq W]

/-- The common amplitude of words in the normalized uniform target. -/
noncomputable def syndromeAmplitude (C : AddSubgroup W) : ℂ :=
  ((Real.sqrt (Nat.card C : ℝ))⁻¹ : ℝ)

/-- The target ket is uniform on the computational words of the code. -/
noncomputable def syndromeTarget (C : AddSubgroup W) (u : W) : ℂ :=
  if u ∈ C then syndromeAmplitude C else 0

omit [Fintype W] [DecidableEq W] in
private theorem syndromeAmplitude_star_mul (C : AddSubgroup W) :
    star (syndromeAmplitude C) * syndromeAmplitude C = (Nat.card C : ℂ)⁻¹ := by
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Nat.card C))
  simp only [syndromeAmplitude, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_inv, ← Complex.ofReal_natCast]
  congr 1
  rw [← mul_inv, ← pow_two, hsq]

omit [DecidableEq W] in
theorem syndromeTarget_normalized (C : AddSubgroup W) :
    ∑ u : W, star (syndromeTarget C u) * syndromeTarget C u = 1 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hterm (u : W) : star (syndromeTarget C u) * syndromeTarget C u =
      if u ∈ C then (Nat.card C : ℂ)⁻¹ else 0 := by
    by_cases hu : u ∈ C
    · simpa only [syndromeTarget, ite_eq_left hu] using syndromeAmplitude_star_mul C
    · simp [syndromeTarget, hu]
  simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard.ne')

/-- The coherent half-round, with the raw target still present. For a joint
input on reference and data use `word := Prod.snd`. -/
noncomputable def coherentSyndromeOp (word : A → W) (C : AddSubgroup W) :
    Matrix (A × W) A ℂ :=
  forwardMatrix (controlledAdd word) *
    (KrausFamily.attach A (fun _ : Unit => syndromeTarget C)).op ()

theorem coherentSyndromeOp_isometry (word : A → W) (C : AddSubgroup W) :
    (coherentSyndromeOp word C)ᴴ * coherentSyndromeOp word C = 1 := by
  let U := forwardMatrix (controlledAdd word)
  have hU : Uᴴ * U = 1 := by
    change (Equiv.Perm.permMatrix ℂ (controlledAdd word).symm)ᴴ *
      Equiv.Perm.permMatrix ℂ (controlledAdd word).symm = 1
    simp only [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
      mul_inv_cancel, Matrix.permMatrix_one]
  rw [coherentSyndromeOp, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc ((KrausFamily.attach A (fun _ : Unit => syndromeTarget C)).op ())ᴴ,
    hU, Matrix.mul_one,
    KrausFamily.conjTranspose_attach_op_mul (fun _ : Unit => syndromeTarget C) ()]
  change (∑ u : W, star (syndromeTarget C u) * syndromeTarget C u) • _ = _
  rw [syndromeTarget_normalized, one_smul]

theorem coherentSyndromeOp_apply (word : A → W) (C : AddSubgroup W)
    (a b : A) (r : W) :
    coherentSyndromeOp word C (a, r) b =
      if a = b then syndromeTarget C (r - word a) else 0 := by
  classical
  change (forwardMatrix (controlledAdd word)).mulVec
    (fun s => (KrausFamily.attach A (fun _ : Unit => syndromeTarget C)).op () s b)
    (a, r) = _
  rw [forwardMatrix_mulVec]
  rfl

/-- The fixed-record Kraus operator, with its physical amplitude. -/
noncomputable def syndromeBranch (word : A → W) (C : AddSubgroup W) (r : W) :
    Matrix A A ℂ :=
  (KrausFamily.traceRight A W).op r * coherentSyndromeOp word C

theorem syndromeBranch_apply (word : A → W) (C : AddSubgroup W) (r : W) (a b : A) :
    syndromeBranch word C r a b =
      if a = b then syndromeTarget C (r - word a) else 0 := by
  classical
  rw [syndromeBranch, KrausFamily.traceRight_op, Matrix.conjTranspose_basisInclusion_mul_apply,
    coherentSyndromeOp_apply]
  rfl

/-- Project onto data whose coset agrees with the raw record. -/
noncomputable def syndromeCosetProjector (word : A → W) (C : AddSubgroup W) (r : W) :
    Matrix A A ℂ :=
  Matrix.diagonal fun a => if r - word a ∈ C then 1 else 0

theorem syndromeBranch_eq_smul_projector (word : A → W) (C : AddSubgroup W) (r : W) :
    syndromeBranch word C r = syndromeAmplitude C • syndromeCosetProjector word C r := by
  ext a b
  rw [syndromeBranch_apply]
  by_cases hab : a = b
  · subst b
    by_cases h : r - word a ∈ C <;> simp [syndromeTarget, syndromeCosetProjector, h]
  · simp [hab, syndromeCosetProjector]

private theorem syndromeBranch_eq_diagonal (word : A → W) (C : AddSubgroup W) (r : W) :
    syndromeBranch word C r =
      Matrix.diagonal (fun a => syndromeTarget C (r - word a)) := by
  ext a b
  rw [syndromeBranch_apply, Matrix.diagonal_apply]

/-- A fixed record scales each surviving joint matrix entry by the reciprocal
of the code size. Entries across incompatible cosets vanish. -/
theorem syndromeBranch_conjugation_apply (word : A → W) (C : AddSubgroup W) (r : W)
    (ρ : Matrix A A ℂ) (a b : A) :
    (syndromeBranch word C r * ρ * (syndromeBranch word C r)ᴴ) a b =
      if r - word a ∈ C ∧ r - word b ∈ C then (Nat.card C : ℂ)⁻¹ * ρ a b else 0 := by
  rw [syndromeBranch_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  change syndromeTarget C (r - word a) * ρ a b *
    star (syndromeTarget C (r - word b)) = _
  by_cases ha : r - word a ∈ C <;> by_cases hb : r - word b ∈ C
  · simp only [syndromeTarget, ha, hb, and_self, ite_true]
    rw [mul_right_comm, mul_comm (syndromeAmplitude C), syndromeAmplitude_star_mul]
  all_goals simp [syndromeTarget, ha, hb]

/-- On a single data coset the raw record either keeps the whole joint
operator with its original unnormalized factor, or gives a zero branch. -/
theorem syndromeBranch_on_coset (word : A → W) (C : AddSubgroup W) (e r : W)
    (ρ : Matrix A A ℂ)
    (hρ : ∀ a b, ρ a b ≠ 0 → word a - e ∈ C ∧ word b - e ∈ C) :
    syndromeBranch word C r * ρ * (syndromeBranch word C r)ᴴ =
      if r - e ∈ C then (Nat.card C : ℂ)⁻¹ • ρ else 0 := by
  have hmem (a : A) (ha : word a - e ∈ C) :
      r - word a ∈ C ↔ r - e ∈ C := by
    rw [show r - e = (r - word a) + (word a - e) by abel]
    exact (C.add_mem_cancel_right ha).symm
  ext a b
  rw [syndromeBranch_conjugation_apply]
  by_cases h : ρ a b = 0
  · by_cases hr : r - e ∈ C <;> simp [hr, h]
  · by_cases hr : r - e ∈ C <;> simp [hmem a (hρ a b h).1, hmem b (hρ a b h).2, hr]

/-- A permutation of the data and a shift by `b` on the target immediately
after SUM shift the raw record by `b` and leave the data permutation at the
output. Choosing translations at one coordinate gives the joint dit-flip
fault on the two outputs of that coordinate gate. -/
theorem syndromeBranch_after_output_shift (word : A → W) (C : AddSubgroup W)
    (e : Equiv.Perm A) (b r : W) :
    (KrausFamily.traceRight A W).op r *
      (forwardMatrix (e.prodCongr (Equiv.addRight b)) * coherentSyndromeOp word C) =
      forwardMatrix e * syndromeBranch word C (r - b) := by
  ext a x
  rw [KrausFamily.traceRight_op, Matrix.conjTranspose_basisInclusion_mul_apply]
  change ((forwardMatrix (e.prodCongr (Equiv.addRight b))).mulVec
    (fun z => coherentSyndromeOp word C z x)) (a, r) =
      (forwardMatrix e).mulVec (fun z => syndromeBranch word C (r - b) z x) a
  rw [forwardMatrix_mulVec, forwardMatrix_mulVec]
  change coherentSyndromeOp word C (e.symm a, (Equiv.addRight b).symm r) x =
    syndromeBranch word C (r - b) (e.symm a) x
  simp only [Equiv.addRight_symm_apply, ← sub_eq_add_neg, coherentSyndromeOp_apply,
    syndromeBranch_apply]

/-- The complete raw-readout family. Its indices include impossible records. -/
noncomputable def syndromeReadout (word : A → W) (C : AddSubgroup W) : KrausFamily A A :=
  ⟨W, syndromeBranch word C⟩

theorem syndromeReadout_isTP (word : A → W) (C : AddSubgroup W) :
    (syndromeReadout word C).IsTP := by
  let V := coherentSyndromeOp word C
  rw [KrausFamily.isTP_iff_effect_eq_one]
  change ∑ r : W, ((KrausFamily.traceRight A W).op r * V)ᴴ *
    ((KrausFamily.traceRight A W).op r * V) = 1
  calc
    _ = Vᴴ * (KrausFamily.traceRight A W).effect * V := by
      rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [KrausFamily.isTP_iff_effect_eq_one.mp KrausFamily.isTP_traceRight,
        Matrix.mul_one, coherentSyndromeOp_isometry]

/-- Discarding the coherent target sums all raw readout branches on the
joint input matrix, including any reference. -/
theorem partialTrace_coherentSyndromeOp (word : A → W) (C : AddSubgroup W)
    (ρ : Matrix A A ℂ) :
    Matrix.partialTraceRight
        (coherentSyndromeOp word C * ρ * (coherentSyndromeOp word C)ᴴ) =
      (syndromeReadout word C).map ρ := by
  rw [← KrausFamily.map_traceRight, KrausFamily.map_apply, KrausFamily.map_apply]
  simp only [syndromeReadout, syndromeBranch, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rfl

end Syndrome
end FTQCLean.AharonovBenOr
