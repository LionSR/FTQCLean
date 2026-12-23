/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ReadDecoder

/-!
# Normalizing the operation on the damaged neighbor

The Kraus coefficient of a correctable port need not have unit modulus.
The full physical channel supplies exactly the Gram identity needed on
the other port. This calculation never divides by the mass of a history.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

theorem logicalSUM_gram (q : ℕ) [Fact q.Prime] :
    (logicalSUM q)ᴴ * logicalSUM q = 1 := by
  let e : (ZMod q × ZMod q) ≃ (ZMod q × ZMod q) :=
    ⟨fun y => (y.1, y.2 - y.1), fun x => (x.1, x.2 + x.1),
      fun _ => Prod.ext rfl (sub_add_cancel _ _),
      fun _ => Prod.ext rfl (add_sub_cancel_right _ _)⟩
  have h : logicalSUM q =
      (1 : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ).submatrix e (Equiv.refl _) := by
    ext
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    rfl
  rw [h, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.submatrix_one_equiv]

section General

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    [DecidableEq B] [DecidableEq C]

omit [Fintype A] [DecidableEq C] in
theorem strip_isometry {K : KrausFamily A C} (ht : K.IsTP) {V : Matrix C B ℂ}
    (hv : Vᴴ * V = 1) (M : K.Index → Matrix B A ℂ) (he : ∀ i, K.op i = V * M i) :
    ∑ i, (M i)ᴴ * M i = 1 := by
  refine Eq.trans ?_ (show ∑ i, (K.op i)ᴴ * K.op i = 1 from ht)
  refine sum_congr rfl fun i _ => ?_
  rw [he, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul]

omit [Fintype A] [DecidableEq C] in
theorem strip_control (b : B) {J : Type} [Fintype J] (M : J → Matrix C A ℂ)
    (h : ∑ i, ((1 : Matrix B B ℂ) ⊗ₖ M i)ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ M i) = 1) :
    (KrausFamily.mk J M).IsTP := by
  change ∑ i, (M i)ᴴ * M i = 1
  ext x y
  have he := congrArg (fun U : Matrix (B × A) (B × A) ℂ => U (b, x) (b, y)) h
  simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.sum_apply, Matrix.kronecker_apply,
    Matrix.one_apply_eq, one_mul, Matrix.one_apply, Prod.mk.injEq, true_and, eq_self] using he

omit [Fintype A] [DecidableEq C] in
theorem strip_target (b : B) {J : Type} [Fintype J] (M : J → Matrix C A ℂ)
    (h : ∑ i, (M i ⊗ₖ (1 : Matrix B B ℂ))ᴴ * (M i ⊗ₖ (1 : Matrix B B ℂ)) = 1) :
    (KrausFamily.mk J M).IsTP := by
  change ∑ i, (M i)ᴴ * M i = 1
  ext x y
  have he := congrArg (fun U : Matrix (A × B) (A × B) ℂ => U (x, b) (y, b)) h
  simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.sum_apply, Matrix.kronecker_apply,
    Matrix.one_apply_eq, mul_one, Matrix.one_apply, Prod.mk.injEq, and_true, eq_self] using he

end General

variable {f} (d : f.ReadDecoder) (K : KrausFamily (WordPair I p) (WordPair I p))

def ReadDecoder.compare {X Y : Type} (A : Matrix W X ℂ) (B : Matrix W Y ℂ) :
    KrausFamily (X × Y) Log :=
  d.pair.comp (K.comp (KrausFamily.single (pack A B)))

theorem ReadDecoder.compare_tp (ht : K.IsTP)
    {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {A : Matrix W X ℂ} {B : Matrix W Y ℂ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (d.compare K A B).IsTP := by
  refine d.pair_tp.comp (ht.comp ?_)
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
    pack_gram, ha, hb, Matrix.one_kronecker_one]

theorem ReadDecoder.compare_op {X Y : Type} (A : Matrix W X ℂ) (B : Matrix W Y ℂ)
    (i : (d.compare K A B).Index) :
    (d.compare K A B).op i = d.pair.op i.1 * (K.op i.2.1 * pack A B) := rfl

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
