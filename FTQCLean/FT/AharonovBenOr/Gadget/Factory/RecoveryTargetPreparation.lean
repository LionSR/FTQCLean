/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BoundaryFaults
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ResourceBoundary

/-!
# A native preparation for both uniform extraction target codes

The existing systematic zero-label preparation, followed by a layer of
onsite multiplicative basis permutations, gives the full evaluation
code. The preparation includes the exact normalization of the bank.
-/

open Matrix QuantumCircuit

namespace FTQCLean.AharonovBenOr.RecoveryResourceBoundary

open JointExtractionFault (Word Raw)

variable {I : Type} [Fintype I] [DecidableEq I] {p k : ℕ} [Fact p.Prime]

local notation "W" => Word I p

/-- The inverse node scaling is physically sitewise. The tensor of its
single-dit permutations is placed after the usual Fourier and SUM fill. -/
noncomputable def nodeUnscale (α : W) (h₀ : ∀ i, α i ≠ 0) :
    Matrix W W ℂ :=
  Matrix.piKronecker fun i =>
    Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i))

omit [DecidableEq I] in
theorem nodeUnscale_eq (α : W) (h₀ : ∀ i, α i ≠ 0) :
    nodeUnscale α h₀ = Qudit.permMatrix (scaleByNodes α h₀).symm.toEquiv := by
  classical
  ext x y
  rw [nodeUnscale, Matrix.piKronecker_apply, Qudit.permMatrix_apply]
  by_cases h : x = (scaleByNodes α h₀).symm y
  · subst x
    simp [Qudit.permMatrix_apply, scaleByNodes]
  · rw [ite_eq_right (show x ≠ (scaleByNodes α h₀).symm.toEquiv y from h)]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Qudit.permMatrix_apply]
    exact ite_eq_right hi

omit [Fintype I] [DecidableEq I] in
theorem scale_mem_zeroLabel_iff (α : W) (h₀ : ∀ i, α i ≠ 0) (y : W) :
    scaleByNodes α h₀ y ∈ zeroLabelCode α h₀ k ↔ y ∈ reedSolomon α k := by
  change scaleByNodes α h₀ y ∈ (reedSolomon α k).map (scaleByNodes α h₀).toLinearMap ↔ _
  rw [Submodule.mem_map]
  exact ⟨fun ⟨x, hx, he⟩ => (LinearEquiv.injective (scaleByNodes α h₀) he) ▸ hx,
    fun hy => ⟨y, hy, rfl⟩⟩

/-- One target block starts in the all-zero basis state. -/
noncomputable def targetPrepare (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (s : Fin k ↪ I) : Matrix W W ℂ :=
  nodeUnscale α h₀ * FifthPreparation.preparationOp p α hα h₀ s

/-- The physical Fourier, native SUM fill and onsite unscale prepare
the exact uniform ket required by the recovery half. -/
theorem targetPrepare_zero (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (s : Fin k ↪ I) (x : W) :
    targetPrepare α hα h₀ s x 0 = syndromeTarget (reedSolomon α k).toAddSubgroup x := by
  classical
  let C := reedSolomon α k
  let D := zeroLabelCode α h₀ k
  let P := scaleByNodes α h₀
  let e : C ≃ D :=
    { toFun := fun a => ⟨P a.val, (scale_mem_zeroLabel_iff α h₀ a.val).mpr a.property⟩
      invFun := fun b => ⟨P.symm b.val,
        (scale_mem_zeroLabel_iff α h₀ _).mp
          ((P.apply_symm_apply b.val).symm ▸ b.property)⟩
      left_inv := fun a => Subtype.ext (P.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (P.apply_symm_apply b.val) }
  have hcard : Nat.card D.toAddSubgroup = Nat.card C.toAddSubgroup := (Nat.card_congr e).symm
  rw [targetPrepare, nodeUnscale_eq, Qudit.permMatrix_mul_apply,
    FifthPreparation.preparationOp_zero, FactoryProbes.labelZero_eq]
  change syndromeTarget D.toAddSubgroup (P x) = syndromeTarget C.toAddSubgroup x
  unfold syndromeTarget syndromeAmplitude
  rw [hcard]
  exact ite_congr (propext (scale_mem_zeroLabel_iff α h₀ x)) (fun _ => rfl) (fun _ => rfl)

/-- The addressed target blocks are independent before extraction. All
copy slots receive the native prepared word at their own addresses. -/
noncomputable def nativeTargetBank (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (s : Fin k ↪ I) (t : Raw I p) : ℂ :=
  ∏ j, targetPrepare α hα h₀ s (t j) 0

theorem nativeTargetBank_eq (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (s : Fin k ↪ I) :
    nativeTargetBank α hα h₀ s = uniformBank (reedSolomon α k) := by
  funext t
  simp only [nativeTargetBank, uniformBank, targetPrepare_zero]

open PreparedFactory AddressedFaultSupport

/-- Coherent amplitude multiplier at the original seed coordinate
after onsite unscaling. The denominator is the ideal Fourier column. -/
noncomputable def seedMultiplier (α : W) (i : I) (a : ZMod p → ℂ) (z : ZMod p) : ℂ :=
  (weightedFourier p 1 *ᵥ a) (α i * z) / weightedFourier p 1 (α i * z) 0

private theorem fourier_col_ne (u : ZMod p) : weightedFourier p 1 u 0 ≠ 0 := by
  rw [weightedFourier_apply]
  simp [(Fact.out : Nat.Prime p).ne_zero]

/-- A fault in a seed initializer, before its native Fourier, equals
an outgoing one-coordinate diagonal operator. The fill can correlate
the other words with that seed, while leaving its physical value
available to carry the entire amplitude multiplier. -/
theorem targetPrepare_seedInitialization (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (s : Fin k ↪ I) (j : Fin k) (a : ZMod p → ℂ) (x : W) :
    (targetPrepare α hα h₀ s *ᵥ seedInitializationKet p (s j) a) x =
      seedMultiplier α (s j) a (x (s j)) *
        syndromeTarget (reedSolomon α k).toAddSubgroup x := by
  classical
  let L := ZeroLabelEncoder.encode α hα h₀ s
  let gs := ZeroLabelEncoder.schedule s L
  let F := FeedbackGate.schedulePerm gs
  let y := (scaleByNodes α h₀) x
  let v := F.symm y
  let K := weightedFourier p 1 * replaceBasis 0 a
  have hK (u : ZMod p) : K u 0 = (weightedFourier p 1 *ᵥ a) u := by
    simp [K, replaceBasis, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hperm (β : W → ℂ) :
      (Qudit.permMatrix F *ᵥ β) y = β v := by
    simp only [Matrix.mulVec, dotProduct, Qudit.permMatrix_apply, ← F.symm_apply_eq, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, v]
  have haddr : v (s j) = α (s j) * x (s j) := by
    have hv := ZeroLabelEncoder.schedule_apply s L v (s j)
    rw [ite_eq_left (show s j ∈ Set.range s from ⟨j, rfl⟩)] at hv
    change F (F.symm y) (s j) = _ at hv
    rw [Equiv.apply_symm_apply] at hv
    exact hv.symm
  have hw : syndromeTarget (reedSolomon α k).toAddSubgroup x =
      seedReplacementColumn p s j (weightedFourier p 1) v := by
    rw [← targetPrepare_zero α hα h₀ s x, targetPrepare, nodeUnscale_eq,
      Qudit.permMatrix_mul_apply, FifthPreparation.preparationOp, FeedbackGate.eval_addressed]
    change (Qudit.permMatrix F * (FifthPreparation.seedFourier p s).op :
      Matrix W W ℂ) y 0 = _
    rw [Qudit.permMatrix_mul_apply, seedReplacementColumn_ideal]
  rw [targetPrepare, ← Matrix.mulVec_mulVec, nodeUnscale_eq]
  have hscale (β : W → ℂ) :
      (Qudit.permMatrix (scaleByNodes α h₀).symm.toEquiv *ᵥ β) x = β y := by
    have hx (i : W) : x = (scaleByNodes α h₀).symm.toEquiv i ↔ y = i := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · change scaleByNodes α h₀ x = i
        rw [h]
        exact (scaleByNodes α h₀).apply_symm_apply i
      · rw [← h]
        exact ((scaleByNodes α h₀).symm_apply_apply x).symm
    simp only [Matrix.mulVec, dotProduct, Qudit.permMatrix_apply, hx, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hscale, seedInitialization_eq]
  change (seedReplacementLinear p α hα h₀ s j K) y = _
  change (eval (gs.map FeedbackGate.addressed) *ᵥ seedReplacementColumn p s j K) y = _
  rw [FeedbackGate.eval_addressed, hperm, hw]
  simp only [seedReplacementColumn, hK, seedMultiplier, haddr]
  field_simp [fourier_col_ne]

/-- The one faulty native seed initializer in the indicated copy
block. The other copies keep their own uniform amplitudes. -/
noncomputable def seedFaultBank (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (s : Fin k ↪ I) (copy : I) (j : Fin k) (a : ZMod p → ℂ)
    (t : Raw I p) : ℂ :=
  ∏ r, if r = copy then (targetPrepare α hα h₀ s *ᵥ seedInitializationKet p (s j) a) (t r)
    else targetPrepare α hα h₀ s (t r) 0

/-- The fault matrix passed to the common resource budget for a native
seed initializer. Its physical site is the original seed, in that bank. -/
noncomputable def seedLoad (α : W) (s : Fin k ↪ I) (copy : I) (j : Fin k) (a : ZMod p → ℂ) :
    LoadFault I p :=
  .target copy (s j) (Matrix.diagonal (seedMultiplier α (s j) a))

theorem seedFaultBank_eq (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (s : Fin k ↪ I) (copy : I) (j : Fin k) (a : ZMod p → ℂ)
    (t : Raw I p) :
    seedFaultBank α hα h₀ s copy j a t =
      seedMultiplier α (s j) a (t copy (s j)) * uniformBank (reedSolomon α k) t := by
  classical
  rw [seedFaultBank, uniformBank,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ copy),
    ← Finset.mul_prod_erase (Finset.univ : Finset I) _ (Finset.mem_univ copy),
    ite_eq_left rfl, targetPrepare_seedInitialization, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl (fun r hr => by
    rw [ite_eq_right (Finset.mem_erase.mp hr).1, targetPrepare_zero])

/-- The faulty native family is wired into the very same half-round
as its addressed seed perturbation. The equality holds for arbitrary
reference amplitudes, including any simultaneous live data error. -/
theorem loadedHalf_seedFault {R : Type} (s : RecoveryFaultLocations.Schedule I)
    (α : W) (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (seeds : Fin k ↪ I) (q : ℕ) (b : W) (copy : I) (j : Fin k) (a : ZMod p → ℂ)
    (ψ : R × W → ℂ) :
    loadedHalf s (reedSolomon α k) q b 1 1 (seedFaultBank α hα h₀ seeds copy j a) ψ =
      loadedHalf s (reedSolomon α k) q b (seedLoad α seeds copy j a).inputOp 1
        (nativeTargetBank α hα h₀ seeds) ψ := by
  classical
  rw [nativeTargetBank_eq]
  apply loadedHalf_move_target
  intro r
  funext w
  obtain ⟨⟨x, t⟩, rfl⟩ :=
    (RepeatedExtraction.wordBasis (I := I) (J := I) (p := p)).symm.surjective w
  rw [seedLoad, targetLoad_apply]
  simp only [loadTargets, Equiv.apply_symm_apply, seedFaultBank_eq, diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Function.update_eq_self]

end FTQCLean.AharonovBenOr.RecoveryResourceBoundary
