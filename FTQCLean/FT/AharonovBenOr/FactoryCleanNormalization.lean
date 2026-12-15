/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryMatrixIsometry
import FTQCLean.FT.AharonovBenOr.RecoveryComplementaryFactory

/-!
# The actual clean premeasurement factory is an isometry

The proof follows the native preparation order. It uses normalized
resource kets, finite-coordinate unitary gates and real basis births,
not a trace-preservation assumption on the unknown full factory.
-/

open Matrix Finset
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes FTQCLean.CircuitGram FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "TRef" => TailReference R I p
local notation "Pre" => WithPreBank R I p
local notation "Work" => TailOutput R I p

local instance instFintypeSpectatorsCleanNorm : Fintype (Spectators R I p) := inferInstance
local instance instFintypeHeadCleanNorm : Fintype (Head R I p) := inferInstance
local instance instFintypePreCleanNorm : Fintype Pre := inferInstance
local instance instFintypeTRefCleanNorm : Fintype TRef := inferInstance
local instance instFintypeTailInputCleanNorm : Fintype (TailInput R I p) := inferInstance
local instance instFintypeLiveTRefCleanNorm : Fintype (PairedReplacement.Live TRef I p) :=
  inferInstance
local instance instFintypeBankCleanNorm : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance instFintypeOutputTRefCleanNorm : Fintype (PairedReplacement.Output TRef I p) :=
  inferInstance
local instance instFintypeWorkCleanNorm : Fintype Work := inferInstance
local instance instDecidableEqSpectatorsCleanNorm : DecidableEq (Spectators R I p) := inferInstance
local instance instDecidableEqHeadCleanNorm : DecidableEq (Head R I p) := inferInstance
local instance instDecidableEqPreCleanNorm : DecidableEq Pre := inferInstance
local instance instDecidableEqTRefCleanNorm : DecidableEq TRef := inferInstance
local instance instDecidableEqTailInputCleanNorm : DecidableEq (TailInput R I p) := inferInstance

private theorem pairSUM_gram : (pairSUM (I := I) p)ᴴ * pairSUM p = 1 := by
  rw [pairSUM_eq]
  exact Matrix.mem_unitaryGroup_iff'.mp (Equiv.Perm.permMatrix_mem_unitaryGroup _)

theorem sum12_isometry : (sum12 (R := R) (I := I) p)ᴴ * sum12 p = 1 := by
  unfold sum12
  exact lift_isometry _ _ (pairSUM_gram p)

theorem sum34_isometry : (sum34 (R := R) (I := I) p)ᴴ * sum34 p = 1 := by
  unfold sum34
  exact lift_isometry _ _ (pairSUM_gram p)

theorem rotate13_isometry (w : I → (ZMod p)ˣ) :
    (rotate13 (R := R) p w)ᴴ * rotate13 p w = 1 := by
  unfold rotate13
  have h := Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p w).op_mem_unitaryGroup
  exact lift_isometry _ _ (isometry_tensor h h)

theorem undoFirst_isometry (w : I → (ZMod p)ˣ) :
    (undoFirst (R := R) p w)ᴴ * undoFirst p w = 1 := by
  unfold undoFirst
  exact lift_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp
    (weightedFourierCircuit p w).adjoint.op_mem_unitaryGroup)

/-- The reference remains live while attaching the five source
resources. The fourth may be any independently normalized ket. -/
theorem attachHeadWithFourth_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (β : W → ℂ)
    (hβ : ∑ x, star (β x) * β x = 1) :
    (attachHeadWithFourth p R α ha h₀ e β)ᴴ * attachHeadWithFourth p R α ha h₀ e β = 1 := by
  classical
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  let A := attachHeadWithFourth p R α ha h₀ e β
  have hA (t : Head R I p) (r : R) :
      A t r = headTensor p (Pi.single r 1) S S S β S t := by
    have h := congrFun (attachHeadWithFourth_mulVec p α ha h₀ e β (Pi.single r 1)) t
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at h
    exact h
  have hn : ∑ x : W, star (S x) * S x = 1 :=
    syndromeTarget_normalized (zeroLabelCode α h₀ d).toAddSubgroup
  ext r r'
  change (Aᴴ * A) r r' = _
  rw [Matrix.mul_apply]
  have hterm (t : Head R I p) :
      Aᴴ r t * A t r' =
        (if t.1.1.1.1.1 = r ∧ t.1.1.1.1.1 = r' then 1 else 0) *
          (star (S t.1.1.1.1.2) * S t.1.1.1.1.2) *
          (star (S t.1.1.1.2) * S t.1.1.1.2) *
          (star (S t.1.1.2) * S t.1.1.2) *
          (star (S t.1.2) * S t.1.2) * (star (β t.2) * β t.2) := by
    simp only [Matrix.conjTranspose_apply, hA, headTensor, Pi.single_apply, star_mul]
    by_cases h : t.1.1.1.1.1 = r <;> by_cases h' : t.1.1.1.1.1 = r' <;>
      simp [h, h'] <;> ring_nf
  let z : R → ℂ := fun a => if a = r ∧ a = r' then 1 else 0
  let w : W → ℂ := fun t => star (S t) * S t
  let v : W → ℂ := fun t => star (β t) * β t
  let g₁ : R × W → ℂ := fun t => z t.1 * w t.2
  let g₂ : (R × W) × W → ℂ := fun t => g₁ t.1 * w t.2
  let g₃ : ((R × W) × W) × W → ℂ := fun t => g₂ t.1 * w t.2
  let g₄ : (((R × W) × W) × W) × W → ℂ := fun t => g₃ t.1 * w t.2
  have attachSum {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℂ) (g : Y → ℂ)
      (hg : ∑ y, g y = 1) : (∑ t : X × Y, f t.1 * g t.2) = ∑ x, f x := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hg, mul_one]
  have hzsum : (∑ a, z a) = (1 : Matrix R R ℂ) r r' := by
    unfold z
    rw [Matrix.one_apply]
    by_cases hr : r = r'
    · subst r'
      simp
    · apply (sum_eq_zero fun x _ => ?_).trans (ite_eq_right hr).symm
      exact ite_eq_right (fun h => hr (h.1.symm.trans h.2))
  calc
    _ = ∑ t : Head R I p, g₄ t.1 * v t.2 := sum_congr rfl fun t _ => hterm t
    _ = ∑ t, g₄ t := attachSum g₄ v hβ
    _ = ∑ t, g₃ t := attachSum g₃ w hn
    _ = ∑ t, g₂ t := attachSum g₂ w hn
    _ = ∑ t, g₁ t := attachSum g₁ w hn
    _ = ∑ t, z t := attachSum z w hn
    _ = _ := hzsum

theorem attachHead_zero_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    (attachHead p R α ha h₀ e 0)ᴴ * attachHead p R α ha h₀ e 0 = 1 := by
  unfold attachHead
  apply attachHeadWithFourth_isometry
  have hshift : (Equiv.addRight (0 : W)) = Equiv.refl W := by
    exact Equiv.ext fun x => add_zero x
  rw [hshift, forwardMatrix_mulVec]
  simp only [Equiv.refl_symm, Equiv.refl_apply, FifthPreparation.preparationOp_zero,
    FactoryProbes.labelZero_eq p]
  exact syndromeTarget_normalized (zeroLabelCode α h₀ d).toAddSubgroup

/-- All gates through the input of the paired tail preserve the Gram
matrix of any isometric head, including the native zero resources. -/
theorem beforeTail_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) {A : Matrix (Head R I p) R ℂ} (hA : Aᴴ * A = 1) :
    (beforeTail p α ha h₀ d A)ᴴ * beforeTail p α ha h₀ d A = 1 := by
  classical
  unfold beforeTail
  apply isometry_mul (undoFirst_isometry p _)
  apply isometry_mul
  · rw [PrivateRejectionFlags.prepareAndControl_eq]
    exact Matrix.basisInclusion_isIsometry _
  apply isometry_mul (rotate13_isometry p _)
  apply isometry_mul (sum34_isometry p)
  exact isometry_mul (sum12_isometry p) hA

/-- The clean native factory prefix is norm preserving for arbitrary
reference vectors before any flag is read. -/
theorem cleanBeforeReadout_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    (RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e)ᴴ *
      RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e = 1 := by
  classical
  unfold RecoveryComplementaryFactory.cleanBeforeReadout
  apply isometry_mul
  · rw [ElementaryReplacement.prepareAndReplace_eq]
    exact @Matrix.basisInclusion_isIsometry Work (TailInput R I p) _
      (ElementaryReplacement.instDecidableEqWithWork p) _ _
  rw [gram_reindex_rows]
  exact beforeTail_isometry p α ha h₀ d (attachHead_zero_isometry p α ha h₀ e)

end FTQCLean.AharonovBenOr.PreparedFactory
