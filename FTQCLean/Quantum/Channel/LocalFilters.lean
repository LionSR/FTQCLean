/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.QubitOp
import FTQCLean.Quantum.Channel.Control.InstrumentTest
import FTQCLean.Quantum.Register.Support
import FTQCLean.Binary.F2

/-!
# Independence under local filters on a Choi ensemble

A left action is supported in an output region and a right action in an input
region. The output and input partitions may be different. We use an unnormalized
form of independence so that conditioning on a projection of probability zero
never requires a division.
-/

open Matrix Matrix.IsHSReflection Finset KrausFamily
open scoped Matrix.Norms.Frobenius

namespace TransferTest

abbrev Action (ι : Type) := QubitOp ι →+ QubitOp ι

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
  {U V W T : Finset ι} {A B C : Action ι} {X : I → QubitOp ι}

/-- An elementary action on output register `U` and input register `W`. -/
def Local (U W : Finset ι) (A : Action ι) : Prop :=
  ∃ P R : QubitOp ι, P.IsSupportedOn U ∧ R.IsSupportedOn W ∧ A = twoSided P R

theorem Local.one (U W : Finset ι) : Local U W (AddMonoidHom.id _) := by
  refine ⟨1, 1, Matrix.isSupportedOn_one _, Matrix.isSupportedOn_one _, ?_⟩
  ext Z : 1
  rw [AddMonoidHom.id_apply, twoSided_apply, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

theorem Local.neg (h : Local U W A) : Local U W (-A) := by
  obtain ⟨P, R, hp, hr, rfl⟩ := h
  refine ⟨-P, R, hp.neg, hr, ?_⟩
  ext Z : 1
  rw [AddMonoidHom.neg_apply, twoSided_apply, twoSided_apply, Matrix.neg_mul, Matrix.neg_mul]

theorem Local.comp (h : Local U W A) (h' : Local U W B) : Local U W (A.comp B) := by
  obtain ⟨P, R, hp, hr, rfl⟩ := h
  obtain ⟨Q, S, hq, hs, rfl⟩ := h'
  exact ⟨_, _, hp.mul hq, hr.mul hs, (twoSided_mul _ _ _ _).symm⟩

theorem Local.commute (h : Local U W A) (h' : Local V T B)
    (hd : Disjoint U V) (hd' : Disjoint W T) : Function.Commute A B := by
  obtain ⟨P, R, hp, hr, rfl⟩ := h
  obtain ⟨Q, S, hq, hs, rfl⟩ := h'
  exact twoSided_commute (hp.commute_of_disjoint hq hd) (hr.commute_of_disjoint hs hd')

/-- The expectation of every product factors across the two pairs of regions. -/
structure Independent (X : I → QubitOp ι) (U V W T : Finset ι) : Prop where
  output : Disjoint U V
  input : Disjoint W T
  factor : ∀ ⦃A B : Action ι⦄, Local U W A → Local V T B →
    coefficient (AddMonoidHom.id _) X * coefficient (A.comp B) X =
      coefficient A X * coefficient B X

theorem Independent.symm (h : Independent X U V W T) : Independent X V U T W where
  output := h.output.symm
  input := h.input.symm
  factor A B ha hb := by
    have he : A.comp B = B.comp A := AddMonoidHom.ext (ha.commute hb h.output.symm h.input.symm)
    rw [he, h.factor hb ha, mul_comm]

/-- Keep twice the positive projection of a reflection. -/
def keep (A : Action ι) (X : I → QubitOp ι) (i : I) := X i + A (X i)

private theorem coefficient_keep (X : I → QubitOp ι) (ha : IsHSReflection A) (B : Action ι) :
    coefficient B (keep A X) =
      coefficient B X + coefficient (B.comp A) X +
        (coefficient (A.comp B) X + coefficient (A.comp (B.comp A)) X) := by
  simp only [coefficient, keep, map_add, hsPair_add_left, hsPair_add_right, ha.adj,
    AddMonoidHom.comp_apply, sum_add_distrib]
  abel

private theorem reweight (h : Independent X U V W T) (ha : IsHSReflection A)
    (hl : Local U W A) (hb : Local U W B) (hc : Local V T C) :
    coefficient (AddMonoidHom.id _) X * coefficient (B.comp C) (keep A X) =
      coefficient B (keep A X) * coefficient C X := by
  have he : (B.comp C).comp A = (B.comp A).comp C := by
    ext Z : 1
    simp only [AddMonoidHom.comp_apply, hl.commute hc h.output h.input Z]
  have h₁ := h.factor hb hc
  have h₂ := h.factor (hb.comp hl) hc
  have h₃ := h.factor (hl.comp hb) hc
  have h₄ := h.factor ((hl.comp hb).comp hl) hc
  rw [coefficient_keep X ha, coefficient_keep X ha, he]
  simp only [mul_add, add_mul, ← AddMonoidHom.comp_assoc,
    h₁, h₂, h₃, h₄]

private theorem zero_of_coefficient (hz : coefficient (AddMonoidHom.id _) X = 0) :
    ∀ i, X i = 0 := by
  rw [coefficient_id, Complex.ofReal_eq_zero] at hz
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖X i‖)).mp hz
  exact fun i => norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (mem_univ _)))

/-- Conditioning on one local sign preserves the entire factorization property. -/
theorem Independent.keep_left (h : Independent X U V W T) (ha : IsHSReflection A)
    (hl : Local U W A) : Independent (keep A X) U V W T where
  output := h.output
  input := h.input
  factor B C hb hc := by
    by_cases hz : coefficient (AddMonoidHom.id _) X = 0
    · simp [coefficient, keep, zero_of_coefficient hz, hsPair]
    apply mul_left_cancel₀ hz
    have h₁ := reweight h ha hl hb hc
    have h₂ := reweight h ha hl (Local.one U W) hc
    rw [AddMonoidHom.id_comp] at h₂
    rw [mul_left_comm, h₁, mul_left_comm (coefficient _ X), h₂]
    ring

theorem Independent.block (h : Independent X U V W T)
    (ha : IsHSReflection A) (hb : IsHSReflection B) (hl : Local U W A) (hr : Local V T B) :
    Independent (fun i => IsHSReflection.block A B (X i)) U V W T := by
  have he : (fun i => IsHSReflection.block A B (X i)) = keep A (keep B X) := by
    funext i
    simp only [keep, IsHSReflection.block, map_add]
    abel
  rw [he]
  exact (h.symm.keep_left hb hr).symm.keep_left ha hl

theorem Independent.moment_product (h : Independent X U V W T)
    (ha : IsHSReflection A) (hb : IsHSReflection B) (hl : Local U W A) (hr : Local V T B) :
    (∑ i, ‖X i‖ ^ 2) * moment (A.comp B) X = moment A X * moment B X := by
  have hc := ha.comp hb (hl.commute hr h.output h.input)
  have he := h.factor hl hr
  rw [coefficient_id, ha.coefficient_eq, hb.coefficient_eq, hc.coefficient_eq] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  exact he

end TransferTest
