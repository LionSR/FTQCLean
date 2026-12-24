/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BackAction
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ResourceBoundary

/-!
# One disturbed target of repeated extraction

Preparation of the syndrome targets, and correction when one target is disturbed.
-/

open Matrix QuantumCircuit

/-!
## A native preparation for both uniform extraction target codes

The existing systematic zero-label preparation, followed by a layer of
onsite multiplicative basis permutations, gives the full evaluation
code. The preparation includes the exact normalization of the bank.
-/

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

section

open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryResourceBoundary

section

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault

/-!
## Input errors and prepared recovery resources

The two budgets are checked together at the appropriate extraction
boundaries. The compiled tail may add a residual without increasing
the earlier report's radius. Both report banks and all reference and
workspace amplitudes stay live.
-/

section

open RecoveryLaneFault RecoveryFaultLocations RecoveryFaultSets
open CompiledRecoveryAttachment (rotateRun selectBoth selectBoth_stitched
  radius_le_minDist)
open RepeatedExtraction (addressedExtraction)

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {R : Type}

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Out" => Output I p

/-- Linear form of the loaded half, with its normalized bank and
initializer replacement matrices on their actual domains. -/
noncomputable def LoadFault.run (f : LoadFault I p)
    (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Out → ℂ) :=
  runHalfInput C b (eval (addressedExtraction s.visits) * f.inputOp)
    (eval (tailGates C q s.order) * f.tailOp b)

theorem LoadFault.run_native (f : LoadFault I p) (s : Schedule I)
    (α : W) (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {k : ℕ} (seeds : Fin k ↪ I) (q : ℕ) (b : W) (ψ : R × W → ℂ) :
    f.run s (reedSolomon α k) q b ψ =
      loadedHalf s (reedSolomon α k) q b f.inputOp (f.tailOp b)
        (nativeTargetBank α hα h₀ seeds) ψ := by
  rw [nativeTargetBank_eq, loadedHalf_uniform]
  rfl

theorem LoadFault.run_weyl (f : LoadFault I p) (s : Schedule I)
    (C : LinearCode (ZMod p) I) (q : ℕ) (b e z : W) (he : phaseBudget f.targetSites e ≤ q)
    (hD : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    f.run s C q b (dataWeyl e z ψ) ∈
      weylSetSpan (f.targetSites ∪ f.tailSites) (dataWeyl 0 z ψ) := by
  rw [LoadFault.run, ← loadedHalf_uniform]
  exact loadedHalf_weyl s C q b _ _ _ _ f.input_supported (f.tail_supported b) e z he hD ψ hψ

private theorem rotated_run_weyl (f : LoadFault I p) (s : Schedule I)
    (C : LinearCode (ZMod p) I) (q : ℕ) (c : I → (ZMod p)ˣ) (b a z : W) (D : Finset I)
    (ha : wordSupport a ⊆ D) (hz : phaseBudget f.targetSites z ≤ q)
    (hD : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    rotateRun p c (f.run s C q b) (dataWeyl a z ψ) ∈
      weylSetSpan ((D ∪ f.targetSites) ∪ f.tailSites) ψ := by
  let v := wordAction (weightedFourierCircuit p c).op ψ
  let e := weightedFourierPhaseShift p c z
  let t := forwardPhase c a
  have he : phaseBudget f.targetSites e ≤ q := by
    simpa only [e, phaseBudget_weightedFourierPhaseShift] using hz
  have ht : wordSupport t ⊆ D := by simpa only [t, wordSupport_forwardPhase] using ha
  have hF : wordAction (weightedFourierCircuit p c).op (dataWeyl a z ψ) =
      QuditPauli.phaseChar p (t ⬝ᵥ e) • dataWeyl e t v := forwardFourier_dataWeyl c a z ψ
  rw [rotateRun, LinearMap.comp_apply, LinearMap.comp_apply, hF, map_smul, map_smul]
  apply Submodule.smul_mem
  apply inverseFourier_weylSetSpan
  exact weylSetSpan_phase_base D _ _ t
    (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right) ht (Finset.subset_union_left.trans Finset.subset_union_left)
    v (f.run_weyl s C q b e t he hD v hψ)

/-- The two half-rounds with native target initialization, explicit
reserves, and actual weighted rotations. No resource wire is traced
out between these components. -/
noncomputable def nativeRun (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (seedsX : Fin (d + 1) ↪ I) (seedsZ : Fin (2 * d + 1) ↪ I)
    (fX fZ : LoadFault I p) (bX bZ : W) (ψ : R × W → ℂ) :
    (R × Env) × Out → ℂ :=
  let c := polynomialFourierWeights p α hα h₀
  let B := reedSolomon α (d + 1)
  let C := reedSolomon α (2 * d + 1)
  let first := loadedHalf sX B d bX fX.inputOp (fX.tailOp bX)
    (nativeTargetBank α hα h₀ seedsX) ψ
  onData (weightedFourierCircuit p c).adjoint.op
    (loadedHalf sZ C (d / 2) bZ fZ.inputOp (fZ.tailOp bZ)
      (nativeTargetBank α hα h₀ seedsZ)
      (wordAction (weightedFourierCircuit p c).op (keepEarlierPorts first)))

/-- With both loads fault free the complete native preparation
and correction agrees with the compiled attachment. -/
theorem nativeRun_clean (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (seedsX : Fin (d + 1) ↪ I) (seedsZ : Fin (2 * d + 1) ↪ I)
    (bX bZ : W) (ψ : R × W → ℂ) :
    nativeRun sX sZ α hα h₀ seedsX seedsZ .clean .clean bX bZ ψ =
      CompiledRecoveryAttachment.run p sX sZ α hα h₀ d bX bZ ψ := by
  simp only [nativeRun, LoadFault.inputOp, LoadFault.tailOp, nativeTargetBank_eq, loadedHalf_clean]
  rfl

/-- Two distinct checks combine incoming errors and resource locations.
A target disturbance consumes the same coordinate budget as the
incoming shift. An earlier tail disturbance enters the later phase
budget. The last tail affects only the outgoing residual. -/
theorem nativeRun_recovered (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (seedsX : Fin (d + 1) ↪ I) (seedsZ : Fin (2 * d + 1) ↪ I)
    (fX fZ : LoadFault I p) (bX bZ e z : W)
    (hx : phaseBudget fX.targetSites e ≤ d)
    (hz : phaseBudget ((fX.targetSites ∪ fX.tailSites) ∪ fZ.targetSites) z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw I p) :
    let v := polynomialJointKet α h₀ d ψ
    selectBoth p rawX rawZ (nativeRun sX sZ α hα h₀ seedsX seedsZ fX fZ bX bZ
      (dataWeyl e z v)) ∈
        stitchedWeylSpan (((fX.targetSites ∪ fX.tailSites) ∪ fZ.targetSites) ∪ fZ.tailSites) v := by
  intro v
  let c := polynomialFourierWeights p α hα h₀
  let B := reedSolomon α (d + 1)
  let C := reedSolomon α (2 * d + 1)
  let D := fX.targetSites ∪ fX.tailSites
  let E := (D ∪ fZ.targetSites) ∪ fZ.tailSites
  have hB : ∀ y, v y ≠ 0 → y.2 ∈ B := polynomialJointKet_support α h₀ d ψ
  have hC : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C := by
    simpa only [c, v, C, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α hα h₀ (d := d) (by omega) ψ
  have hX := radius_le_minDist p α hα (k := d + 1) (q := d) (by omega) (by omega)
  have hZ := radius_le_minDist p α hα (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  change selectBoth p rawX rawZ (nativeRun sX sZ α hα h₀ seedsX seedsZ fX fZ bX bZ
    (dataWeyl e z v)) ∈ stitchedWeylSpan E v
  apply selectBoth_stitched
  unfold nativeRun
  dsimp only
  rw [← fX.run_native sX α hα h₀ seedsX, ← fZ.run_native sZ α hα h₀ seedsZ]
  let w := fX.run sX B d bX (dataWeyl e z v)
  let L := rotateRun (R := R × Env) p c (fZ.run sZ C (d / 2) bZ)
  change L (keepEarlierPorts w) ∈ stitchedWeylSpan E v
  refine branch_after_weylSetSpan c z D E v hC L ?_ w (fX.run_weyl sX B d bX e z hx hX v hB)
  intro a t ha ht v' hv'
  exact rotated_run_weyl fZ sZ C (d / 2) c bZ a (t + z) D ha
    ((phaseBudget_add_le_union D fZ.targetSites z t ht).trans hz) hZ v' hv'

/-- A preparation fault can be in the first or the second half.
Each constructor keeps its own originally addressed initializer. -/
abbrev OneLoadFault (I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  LoadFault I p ⊕ LoadFault I p

def OneLoadFault.first : OneLoadFault I p → LoadFault I p
  | .inl f => f
  | .inr _ => .clean

def OneLoadFault.second : OneLoadFault I p → LoadFault I p
  | .inl _ => .clean
  | .inr f => f

/-- A single resource fault consumes at most one extra coordinate,
even when it occurs in the first half and is observed in the second.
One unit of headroom in both incoming weights is a sufficient bound. -/
theorem nativeRun_one_load (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (seedsX : Fin (d + 1) ↪ I) (seedsZ : Fin (2 * d + 1) ↪ I)
    (f : OneLoadFault I p) (bX bZ e z : W)
    (hx : hammingNorm e + 1 ≤ d) (hz : hammingNorm z + 1 ≤ d / 2)
    (ψ : R × ZMod p → ℂ) :
    let v := polynomialJointKet α h₀ d ψ
    ∃ D : Finset I, D.card ≤ 1 ∧ ∀ rawX rawZ : Raw I p,
      selectBoth p rawX rawZ (nativeRun sX sZ α hα h₀ seedsX seedsZ f.first f.second bX bZ
        (dataWeyl e z v)) ∈ stitchedWeylSpan D v := by
  intro v
  let fX := f.first
  let fZ := f.second
  let D := ((fX.targetSites ∪ fX.tailSites) ∪ fZ.targetSites) ∪ fZ.tailSites
  have hD : D.card ≤ 1 := by
    cases f with
    | inl f | inr f =>
      cases f <;> simp [D, fX, fZ, OneLoadFault.first, OneLoadFault.second,
        LoadFault.targetSites, LoadFault.tailSites]
  have hxD : fX.targetSites.card ≤ 1 := (Finset.card_le_card
    (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans (Finset.subset_union_left : _ ⊆ D)))).trans hD
  have hzD : ((fX.targetSites ∪ fX.tailSites) ∪ fZ.targetSites).card ≤ 1 :=
    (Finset.card_le_card (Finset.subset_union_left : _ ⊆ D)).trans hD
  have hx' := (phaseBudget_le_sum fX.targetSites e).trans (Nat.add_le_add_left hxD _)
  have hz' := (phaseBudget_le_sum ((fX.targetSites ∪ fX.tailSites) ∪ fZ.targetSites) z).trans
    (Nat.add_le_add_left hzD _)
  exact ⟨D, hD, fun rawX rawZ => nativeRun_recovered sX sZ α hα h₀ hm seedsX seedsZ fX fZ
    bX bZ e z (hx'.trans hx) (hz'.trans hz) ψ rawX rawZ⟩

end

/-!
## A single disturbed target in the repeated extraction

The existing compiler uses report j at output coordinate j. A target
confined to one report therefore has a one-lane computational action,
but the complete SUMs pull that target's quantum amplitudes back
through the entire data word before correction.
-/

section

open RecoveryFaultLocations RecoveryFaultSets RecoveryLaneFault
open RepeatedExtraction (wordBasis addressedExtraction extractionSchedule
  coordinateInputs)
open FeedbackGate

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {R : Type}

local notation "W" => Word I p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "In" => Input I p
local notation "Out" => Output I p

/-- One report block supplies the independently prepared ket `β`.
The remaining copy words keep their exact ideal amplitudes. -/
noncomputable def oneTargetBank (C : LinearCode (ZMod p) I) (j : I) (β : W → ℂ) (t : Raw) : ℂ :=
  ∏ i, if i = j then β (t i) else syndromeTarget C.toAddSubgroup (t i)

theorem oneTargetBank_factor (C : LinearCode (ZMod p) I) (j : I) (f : W → ℂ) (t : Raw) :
    oneTargetBank C j (fun x => f x * syndromeTarget C.toAddSubgroup x) t =
      f (t j) * uniformBank C t := by
  classical
  rw [oneTargetBank, uniformBank, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ : Finset I) _ (Finset.mem_univ j),
    ite_eq_left rfl, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1)

/-- Relocate a one-site action on the marked prepared word to the
actual named target input port of the compiled half. -/
theorem loadedHalf_oneTarget_local (s : Schedule I) (C : LinearCode (ZMod p) I)
    (j i : I) (β : W → ℂ) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (hK : β = ManyBody.placeAt i K *ᵥ syndromeTarget C.toAddSubgroup)
    (q : ℕ) (b : W) (ψ : R × W → ℂ) :
    loadedHalf s C q b 1 1 (oneTargetBank C j β) ψ =
      loadedHalf s C q b (LoadFault.target j i K).inputOp 1 (uniformBank C) ψ := by
  classical
  let S := syndromeTarget C.toAddSubgroup
  apply loadedHalf_move_target
  intro r
  funext w
  obtain ⟨⟨x, t⟩, rfl⟩ :=
    (RepeatedExtraction.wordBasis (I := I) (J := I) (p := p)).symm.surjective w
  rw [targetLoad_apply, loadTargets, Equiv.apply_symm_apply]
  let rest := ∏ l ∈ Finset.univ.erase j, S (t l)
  have hleft : oneTargetBank C j β t = β (t j) * rest := by
    rw [oneTargetBank, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.mem_erase.mp hl).1
  have hright (v : ZMod p) :
      uniformBank C (Function.update t j (Function.update (t j) i v)) =
        S (Function.update (t j) i v) * rest := by
    rw [uniformBank, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun l hl =>
      congrArg S (Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _)
  change ψ (r, x) * oneTargetBank C j β t =
    ψ (r, x) * ∑ v, K (t j i) v * uniformBank C (Function.update t j (Function.update (t j) i v))
  rw [hleft, hK, ManyBody.placeAt_mulVec_apply, Finset.sum_mul]
  apply congrArg (ψ (r, x) * ·)
  exact Finset.sum_congr rfl fun v _ => by rw [hright, mul_assoc]

/-- Report j directly drives the jth correction or reserve exchange.
There is no report-majority step in this compiled circuit. -/
theorem terminal_data_apply (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (x : In) (j : I) :
    readData (terminal C q s.order b x) j =
      if hammingNorm (correctionLeader C (fun i => x (some j, i))) ≤ q then
        x (none, j) - correctionLeader C (fun i => x (some j, i)) j else b j := by
  let z := coordinateInputs C q x b
  let e := correctionLeader C (fun i => x (some j, i))
  have h := congrFun
    (PrivateReports.reportAndUse_terminal C q s.order s.order_nodup s.all_lanes x b)
    (j, .data)
  change readData (terminal C q s.order b x) j =
    schedulePerm (CoordinateRecovery.recoverySchedule s.order) z (j, .data) at h
  rw [h, CoordinateRecovery.recoverySchedule_apply s.order s.order_nodup j (s.all_lanes j)]
  by_cases ha : hammingNorm e ≤ q
  · have hr : z (j, .reject) = 0 := ite_eq_right (not_lt_of_ge ha)
    rw [CoordinateRecovery.laneSchedule_accept j z hr rfl, Function.update_self, ite_eq_left ha]
    exact (sub_eq_add_neg _ _).symm
  · have hr : z (j, .reject) = 1 := ite_eq_left (Nat.lt_of_not_ge ha)
    rw [CoordinateRecovery.laneSchedule_reject j z hr rfl, Function.update_of_ne (by simp),
      Function.update_self, ite_eq_right ha]
    rfl

/-- For arbitrary corruption of one target's computational word,
every other output coordinate uses its own ideal report and is
corrected exactly. At the bad lane the result is the actual
leader subtraction or reserve exchange of `terminal_data_apply`. -/
theorem one_bad_target_data (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b c e : W) (t : Raw) (j : I) (hc : c ∈ C) (ht : ∀ i ≠ j, t i ∈ C)
    (he : hammingNorm e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) :
    let x := schedulePerm (extractionSchedule s.visits) (wordBasis.symm (c + e, t))
    ∀ i ≠ j, readData (terminal C q s.order b x) i = c i := by
  intro x i hi
  have hx : wordBasis x = (c + e, fun j => t j + (c + e)) :=
    RepeatedExtraction.extraction_complete s.visits s.visits_nodup s.all_visits _
  have hx₁ : x (none, i) = (c + e) i := congrFun (congrArg Prod.fst hx) i
  have hx₂ : (fun l => x (some i, l)) = t i + c + e := by
    have h := congrFun (congrArg Prod.snd hx) i
    exact h.trans (add_assoc _ _ _).symm
  have hsmall : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
    apply le_trans _ hd
    exact_mod_cast (show 2 * hammingNorm e + 1 ≤ 2 * q + 1 by omega)
  have hl : correctionLeader C (t i + c + e) = e := by
    apply correctionLeader_eq_error C _ _ _ hsmall
    rw [add_sub_cancel_right]
    exact C.add_mem (ht i hi) hc
  rw [terminal_data_apply, hx₁, hx₂, hl, ite_eq_left he]
  exact add_sub_cancel_right _ _

/-- The injective physical routing of the entire input basis. -/
noncomputable def basisOutput (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (x : In) : Out :=
  terminal C q s.order b (schedulePerm (extractionSchedule s.visits) x)

theorem basisOutput_injective (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) :
    Function.Injective (basisOutput s C q b) := by
  intro x y h
  apply (schedulePerm (extractionSchedule s.visits)).injective
  let v := schedulePerm (extractionSchedule s.visits) x
  let w := schedulePerm (extractionSchedule s.visits) y
  have he := (schedulePerm (PrivateReports.reportAndUse C q s.order)).injective h
  funext ⟨a, i⟩
  cases a with
  | none => exact congrFun he (i, .inr 0)
  | some j => exact congrFun he (PrivateReports.rawSite j i)

private theorem basisOutput_entry (s : Schedule I) (C : LinearCode (ZMod p) I)
    (q : ℕ) (b : W) (x : In) (y : Out) :
    ((eval (tailGates C q s.order)).submatrix id (attachTail b) *
      eval (addressedExtraction s.visits) : Matrix Out In ℂ) y x =
        if basisOutput s C q b x = y then 1 else 0 := by
  classical
  let T : Matrix Out Out ℂ := eval (tailGates C q s.order)
  change (T.submatrix id (attachTail b) * eval (addressedExtraction s.visits) :
    Matrix Out In ℂ) y x = _
  rw [addressedExtraction, eval_addressed]
  simp only [Matrix.mul_apply, Qudit.permMatrix_apply, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.submatrix_apply, id_eq]
  let w := attachTail b (schedulePerm (extractionSchedule s.visits) x)
  change (eval ((PrivateReports.reportAndUse C q s.order).map addressed) : Matrix Out Out ℂ)
    y w = _
  rw [eval_addressed, Qudit.permMatrix_apply]
  exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)

open scoped _root_.Classical in
/-- The actual clean extraction and terminal schedules carry a fixed
basis input to its physical output, with the complete joint amplitude
and no normalization. There are no amplitudes off this routing image. -/
theorem loadedHalf_basis_sum (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (β : Raw → ℂ) (ψ : R × W → ℂ) (r : R) (y : Out) :
    loadedHalf s C q b 1 1 β ψ (r, y) =
      ∑ x : In, if basisOutput s C q b x = y then loadTargets ψ β (r, x) else 0 := by
  classical
  let T : Matrix Out Out ℂ := eval (tailGates C q s.order)
  let S : Matrix In In ℂ := eval (addressedExtraction s.visits)
  let M : Matrix Out In ℂ := (T * 1).submatrix id (attachTail b) * (S * 1)
  let v : In → ℂ := fun x => loadTargets ψ β (r, x)
  have he (x : In) : M y x = if basisOutput s C q b x = y then 1 else 0 := calc
    M y x = (T.submatrix id (attachTail b) * S : Matrix Out In ℂ) y x :=
      congrArg (fun L : Matrix Out In ℂ => L y x)
        (congrArg₂ (· * ·) (congrArg (fun N : Matrix Out Out ℂ => N.submatrix id (attachTail b))
          (mul_one T)) (mul_one S))
    _ = _ := basisOutput_entry s C q b x y
  calc
    loadedHalf s C q b 1 1 β ψ (r, y) = (M *ᵥ v) y := rfl
    _ = ∑ x : In, if basisOutput s C q b x = y then v x else 0 := by
      change (∑ x, M y x * v x) = _
      exact Finset.sum_congr rfl fun x _ => by
        rw [he x]
        by_cases hx : basisOutput s C q b x = y
        · simp only [hx, ite_true, one_mul]
        · simp only [hx, ite_false, zero_mul]

theorem loadedHalf_basis_match (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (β : Raw → ℂ) (ψ : R × W → ℂ) (r : R) (x : In) :
    loadedHalf s C q b 1 1 β ψ (r, basisOutput s C q b x) = loadTargets ψ β (r, x) := by
  classical
  rw [loadedHalf_basis_sum]
  simp only [(basisOutput_injective s C q b).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The retained raw report is the exact shifted target word. Even
though the data may be corrected or exchanged, no raw digit is erased. -/
theorem basisOutput_raw (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (x : In) (j : I) :
    PrivateReports.readRaw (basisOutput s C q b x) j = (wordBasis x).2 j + (wordBasis x).1 := by
  change PrivateReports.readRaw (terminal C q s.order b
    (schedulePerm (extractionSchedule s.visits) x)) j = _
  rw [terminal, PrivateReports.reportAndUse_raw C q s.order s.order_nodup s.all_lanes]
  exact congrFun (congrArg Prod.snd
    (RepeatedExtraction.extraction_complete s.visits s.visits_nodup s.all_visits x)) j

/-- A phase in even one prepared target is seen by *all* data
coordinates where that phase has support. The record phase is a
spectator coefficient; the negative phase on data was already
imprinted by the transversal SUM and survives ideal feedback. -/
theorem target_phase_pullback (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (j : I) (z : W) (ψ : R × W → ℂ) (r : R) (y : Out) :
    loadedHalf s C q b 1 1
      (oneTargetBank C j (fun u => QuditPauli.phaseChar p (z ⬝ᵥ u) *
        syndromeTarget C.toAddSubgroup u)) ψ (r, y) =
      QuditPauli.phaseChar p (z ⬝ᵥ PrivateReports.readRaw y j) *
        loadedHalf s C q b 1 1 (uniformBank C) (dataWeyl 0 (-z) ψ) (r, y) := by
  classical
  rw [loadedHalf_basis_sum, loadedHalf_basis_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hx
  · rw [← hx, basisOutput_raw, loadTargets, loadTargets, oneTargetBank_factor]
    simp only [dataWeyl, sub_zero]
    let a := (wordBasis x).1
    let t := (wordBasis x).2
    have hχ : QuditPauli.phaseChar p (z ⬝ᵥ (t j + a)) *
        QuditPauli.phaseChar p ((-z) ⬝ᵥ a) = QuditPauli.phaseChar p (z ⬝ᵥ t j) := by
      rw [← AddChar.map_add_eq_mul, dotProduct_add, neg_dotProduct, add_neg_cancel_right]
    calc
      _ = ψ (r, a) * ((QuditPauli.phaseChar p (z ⬝ᵥ (t j + a)) *
          QuditPauli.phaseChar p ((-z) ⬝ᵥ a)) * uniformBank C t) := by rw [hχ]
      _ = _ := by ring
  · rw [mul_zero]

/-- The report can be read from the spectator part alone. -/
private theorem raw_spectator (x : Out) :
    PrivateReports.readRaw (outputSplit.symm (0, (outputSplit x).2)) =
      PrivateReports.readRaw x := rfl

/-- The actual rotated half with one phased target and all other
locations ideal translates the physical output data. The independently
reported syndrome is computed in the rotated basis before this inverse
Fourier step. -/
theorem phase_target_inverse_output (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (c : I → (ZMod p)ˣ) (j : I) (z : W) (ψ : R × W → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) :
    let v := wordAction (weightedFourierCircuit p c).op ψ
    let targets := oneTargetBank C j (fun u => QuditPauli.phaseChar p (z ⬝ᵥ u) *
      syndromeTarget C.toAddSubgroup u)
    let η : OtherPorts I p → ℂ := fun u =>
      QuditPauli.phaseChar p (z ⬝ᵥ PrivateReports.readRaw (outputSplit.symm (0, u)) j) *
        idealSpectator C q 0 b u
    onData (weightedFourierCircuit p c).adjoint.op (loadedHalf s C q b 1 1 targets v) =
      dataSpectator (dataWeyl (inverseShift c (-z)) 0 ψ) η := by
  intro v targets η
  have hn : hammingNorm (0 : W) = 0 := by simp [hammingNorm_eq_support_card, wordSupport]
  have hhalf := CompiledRecoveryAttachment.ditRun_weyl p s C q 0 (-z) b
    (hn.le.trans (Nat.zero_le q)) hd v hψ
  change runInput C q s.visits s.order b (dataWeyl 0 (-z) v) =
    dataSpectator (dataWeyl 0 (-z) v) (idealSpectator C q 0 b) at hhalf
  have ha : loadedHalf s C q b 1 1 targets v =
      dataSpectator (dataWeyl 0 (-z) v) η := by
    funext ⟨r, y⟩
    rw [show loadedHalf s C q b 1 1 targets v (r, y) = _ from
      target_phase_pullback s C q b j z v r y, loadedHalf_clean, hhalf]
    change _ = dataWeyl 0 (-z) v (r, readData y) *
      (QuditPauli.phaseChar p (z ⬝ᵥ
        PrivateReports.readRaw (outputSplit.symm (0, (outputSplit y).2)) j) *
        idealSpectator C q 0 b (outputSplit y).2)
    rw [raw_spectator]
    simp only [dataSpectator]
    ring
  rw [ha, onData_dataSpectator, inverseFourier_dataWeyl, wordFourier_cancel]
  have h0 : inversePhase c (0 : W) = 0 := by funext i; simp [inversePhase]
  rw [h0, dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]

end

end

/-!
## Native preparation cuts for a disturbed recovery target

An arbitrary replacement can occupy the original fill or onsite
unscale location. A phase on a fill output has an exact pullback
through the remaining SUMs, with support determined by that suffix.
-/

section

open PreparedFactory AddressedFaultSupport FeedbackGate
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations RecoveryFaultSets
open ZeroLabelEncoder (Outside readSeeds schedule_apply)

variable {I : Type} [Fintype I] [DecidableEq I] {p k : ℕ} [Fact p.Prime]

local notation "W" => Word I p

/-- The original fill schedule and native local replacement interface. -/
noncomputable abbrev TargetFill (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) : List (FeedbackGate I p) :=
  ZeroLabelEncoder.schedule seeds (ZeroLabelEncoder.encode α hα h₀ seeds)

/-- Replacing one unscale factor keeps every other onsite gate. -/
noncomputable def unscaleReplacement (α : W) (h₀ : ∀ i, α i ≠ 0) (i : I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix W W ℂ :=
  Matrix.piKronecker (Function.update
    (fun j => Qudit.permMatrix (Equiv.divRight₀ (α j) (h₀ j))) i K)

theorem unscaleReplacement_post (α : W) (h₀ : ∀ i, α i ≠ 0) (i : I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    unscaleReplacement α h₀ i K =
      ManyBody.placeAt i (K * (Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i)))ᴴ) *
        nodeUnscale α h₀ := by
  rw [unscaleReplacement, nodeUnscale, ManyBody.placeAt_eq_piKronecker, piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    have hU : (Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i)))ᴴ *
        Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i)) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp
        (Qudit.permMatrix_mem_unitaryGroup (Equiv.divRight₀ (α i) (h₀ i)))
    simp only [Function.update_self]
    rw [Matrix.mul_assoc, hU, mul_one]
  · simp only [Function.update_of_ne h, one_mul]

/-- The three preparation cuts retain their original gate or
initializer; only one block is prepared by this faulty program. -/
inductive TargetFault (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) where
  | nonseed (i : Outside seeds) (a : ZMod p → ℂ)
  | fill (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
      (cut : TargetFill α hα h₀ seeds = before ++ g :: after)
      (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ)
  | unscale (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)

noncomputable def TargetFault.ket {α : I → ZMod p} {hα : Function.Injective α}
    {h₀ : ∀ i, α i ≠ 0} {seeds : Fin k ↪ I} :
    TargetFault α hα h₀ seeds → W → ℂ
  | .nonseed i a => targetPrepare α hα h₀ seeds *ᵥ seedInitializationKet p i.val a
  | .fill before after g _ K =>
    nodeUnscale α h₀ *ᵥ fourthReplacement p seeds before after g K
  | .unscale i K =>
    unscaleReplacement α h₀ i K *ᵥ (fun x => FifthPreparation.preparationOp p α hα h₀ seeds x 0)

/-- A scaling replacement is exactly one local output operator.
This is the case where the prepared-target budget of #176 applies
directly, with no propagation through later fill gates. -/
theorem TargetFault.unscale_ket (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    (TargetFault.unscale i K : TargetFault α hα h₀ seeds).ket =
      ManyBody.placeAt i (K * (Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i)))ᴴ) *ᵥ
        syndromeTarget (reedSolomon α k).toAddSubgroup := by
  rw [TargetFault.ket, unscaleReplacement_post, ← Matrix.mulVec_mulVec]
  congr 1
  rw [show (fun x => FifthPreparation.preparationOp p α hα h₀ seeds x 0) =
      FifthPreparation.preparationOp p α hα h₀ seeds *ᵥ
        (Pi.single (0 : W) 1) from by rw [Matrix.mulVec_single_one]; rfl,
    Matrix.mulVec_mulVec]
  funext x
  rw [Matrix.mulVec_single_one]
  exact targetPrepare_zero α hα h₀ seeds x

private theorem seedFourier_nonseed_column (seeds : Fin k ↪ I) (i : Outside seeds)
    (b : ZMod p) (w : W) :
    (FifthPreparation.seedFourier p seeds).op w (Pi.single i.val b) =
      (FifthPreparation.seedFourier p seeds).op (w - Pi.single i.val b) 0 := by
  classical
  rw [FifthPreparation.seedFourier, UnitaryCircuit.op_onsite]
  simp only [Matrix.piKronecker_apply]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i.val
  · subst j
    rw [ite_eq_right i.property]
    simp [Matrix.one_apply, sub_eq_zero]
  · simp [Pi.single_eq_of_ne hj]

private theorem nonseed_column (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (i : Outside seeds) (b : ZMod p) (x : W) :
    targetPrepare α hα h₀ seeds x (Pi.single i.val b) =
      targetPrepare α hα h₀ seeds (x - Pi.single i.val (b / α i.val)) 0 := by
  classical
  let F := schedulePerm (TargetFill α hα h₀ seeds)
  let U : Matrix W W ℂ := (FifthPreparation.seedFourier p seeds).op
  simp only [targetPrepare, nodeUnscale_eq, Qudit.permMatrix_mul_apply,
    FifthPreparation.preparationOp, FeedbackGate.eval_addressed]
  let y := scaleByNodes α h₀ x
  let q : W := Pi.single i.val b
  have hscale :
      scaleByNodes α h₀ (x - Pi.single i.val (b / α i.val)) = y - q := by
    rw [map_sub]
    congr 1
    funext j
    by_cases hj : j = i.val
    · subst j
      simp [scaleByNodes, q, mul_div_cancel₀ _ (h₀ i.val)]
    · simp [scaleByNodes, q, Pi.single_eq_of_ne hj]
  have hshift (w : W) : F (w - q) = F w - q := by
    have hread : readSeeds seeds (w - q) = readSeeds seeds w := by
      funext j
      have hne : seeds j ≠ i.val := fun h => i.property ⟨j, h⟩
      simp [readSeeds, q, Pi.single_eq_of_ne hne]
    funext j
    change (schedulePerm (TargetFill α hα h₀ seeds)) (w - q) j =
      (schedulePerm (TargetFill α hα h₀ seeds)) w j - q j
    rw [schedule_apply, schedule_apply, hread]
    by_cases hj : j ∈ Set.range seeds
    · simp [hj]
    · simp [hj]; ring
  have hv : F.symm (y - q) = F.symm y - q := by
    apply F.injective
    rw [Equiv.apply_symm_apply, hshift, Equiv.apply_symm_apply]
  exact (seedFourier_nonseed_column seeds i b (F.symm y)).trans
    ((congrArg (fun t : W => U t 0) hv).symm.trans
      (congrArg (fun t : W => U (F.symm t) 0) hscale).symm)

/-- A changed nonseed blank yields the indicated coherent sum of
single-coordinate translations of the uniform prepared target. Its
translation survives the complete native fill because that wire is
never a control. The terminal scaling rescales the displacement. -/
theorem TargetFault.nonseed_ket (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (i : Outside seeds) (a : ZMod p → ℂ) (x : W) :
    (TargetFault.nonseed i a : TargetFault α hα h₀ seeds).ket x =
      ∑ b : ZMod p, a b *
        syndromeTarget (reedSolomon α k).toAddSubgroup (x - Pi.single i.val (b / α i.val)) := by
  classical
  have hseed : seedInitializationKet p i.val a =
      ∑ b : ZMod p, a b • (Pi.single (Pi.single i.val b : W) 1 : W → ℂ) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    by_cases hy : ∀ j ≠ i.val, y j = 0
    · have h (b : ZMod p) : y = Pi.single i.val b ↔ b = y i.val := by
        constructor
        · intro he
          exact (by simpa using (congrFun he i.val).symm)
        · rintro rfl
          funext j
          by_cases hj : j = i.val
          · subst j
            simp
          · rw [hy j hj, Pi.single_eq_of_ne hj]
      have hprod := Finset.mul_prod_erase (Finset.univ : Finset I)
        (fun j => if j = i.val then a (y j) else (Pi.single (0 : ZMod p) 1 : ZMod p → ℂ) (y j))
        (Finset.mem_univ i.val)
      rw [seedInitializationKet, ← hprod, ite_eq_left rfl]
      have h1 : (∏ j ∈ Finset.univ.erase i.val,
          if j = i.val then a (y j) else (Pi.single (0 : ZMod p) 1 : ZMod p → ℂ) (y j)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hn := (Finset.mem_erase.mp hj).1
        simp [hn, hy j hn]
      rw [h1, mul_one]
      simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · push Not at hy
      obtain ⟨j, hj, hz⟩ := hy
      have hprod : seedInitializationKet p i.val a y = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hz])
      rw [hprod, eq_comm]
      apply Finset.sum_eq_zero
      intro b _
      exact ite_eq_right (fun h => hz (by simpa [Pi.single_eq_of_ne hj] using congrFun h j))
  change (targetPrepare α hα h₀ seeds *ᵥ seedInitializationKet p i.val a) x = _
  rw [hseed, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply,
    Matrix.col_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by
    rw [nonseed_column α hα h₀ seeds i b x, targetPrepare_zero]

/-- The coherent nonseed sum is one actual one-dit matrix on the
prepared codeword, with the initializer amplitude at the rescaled
difference of the two computational labels. -/
theorem TargetFault.nonseed_ket_local (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (i : Outside seeds) (a : ZMod p → ℂ) :
    (TargetFault.nonseed i a : TargetFault α hα h₀ seeds).ket =
      ManyBody.placeAt i.val (Matrix.of fun u v => a ((u - v) * α i.val)) *ᵥ
        syndromeTarget (reedSolomon α k).toAddSubgroup := by
  classical
  funext x
  rw [TargetFault.nonseed_ket, ManyBody.placeAt_mulVec_apply]
  let e : Equiv.Perm (ZMod p) :=
    { toFun := fun b => x i.val - b / α i.val
      invFun := fun v => (x i.val - v) * α i.val
      left_inv := fun b => by
        change (x i.val - (x i.val - b / α i.val)) * α i.val = b
        rw [sub_sub_cancel, div_mul_cancel₀ _ (h₀ i.val)]
      right_inv := fun v => by
        change x i.val - (x i.val - v) * α i.val / α i.val = v
        rw [mul_div_cancel_right₀ _ (h₀ i.val), sub_sub_cancel] }
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro b _
  have hword : x - Pi.single i.val (b / α i.val) = Function.update x i.val (e b) := by
    funext j
    by_cases hj : j = i.val
    · subst j
      simp [e]
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [hword, Matrix.of_apply]
  change _ = a ((x i.val - (x i.val - b / α i.val)) * α i.val) * _
  rw [sub_sub_cancel, div_mul_cancel₀ _ (h₀ i.val)]

/-- Prepare every actual copy target, with one marked location in
one target circuit. Its boundary ket can enter the existing recovery
without any assumption on its output support or phase. -/
noncomputable def nativeFaultBank (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (j : I) (f : TargetFault α hα h₀ seeds)
    (t : Raw I p) : ℂ :=
  ∏ i, if i = j then f.ket (t i) else targetPrepare α hα h₀ seeds (t i) 0

theorem nativeFaultBank_eq (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (j : I) (f : TargetFault α hα h₀ seeds) :
    nativeFaultBank α hα h₀ seeds j f = oneTargetBank (reedSolomon α k) j f.ket := by
  funext t
  simp only [nativeFaultBank, oneTargetBank, targetPrepare_zero]

/-- When the native target fault has a proved one-site output
operator, its complete physical half equals the addressed resource
replacement of the existing input-error budget. This applies to
nonseed initialization and onsite unscale by their exact ket laws. -/
theorem loadedHalf_native_local {R : Type} (s : Schedule I)
    (α : W) (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I)
    (j i : I) (f : TargetFault α hα h₀ seeds) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (hK : f.ket = ManyBody.placeAt i K *ᵥ syndromeTarget (reedSolomon α k).toAddSubgroup)
    (q : ℕ) (b : W) (ψ : R × W → ℂ) :
    loadedHalf s (reedSolomon α k) q b 1 1 (nativeFaultBank α hα h₀ seeds j f) ψ =
      loadedHalf s (reedSolomon α k) q b (LoadFault.target j i K).inputOp 1
        (nativeTargetBank α hα h₀ seeds) ψ := by
  rw [nativeTargetBank_eq, nativeFaultBank_eq]
  exact loadedHalf_oneTarget_local s _ j i f.ket K hK q b ψ

private theorem perm_mulVec (e : Equiv.Perm W) (β : W → ℂ) (x : W) :
    (Qudit.permMatrix e *ᵥ β) x = β (e.symm x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Qudit.permMatrix_apply, ← e.symm_apply_eq, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A literal phase on the target output of the indicated fill SUM.
This is one allowed replacement on that SUM's own ports. -/
noncomputable def fillPhaseOp (g : FeedbackGate I p) (a : ZMod p) : Matrix W W ℂ :=
  ManyBody.placeAt g.target (Matrix.diagonal fun x => QuditPauli.phaseChar p (a * x))

theorem fillPhase_at_location (g : FeedbackGate I p) (a : ZMod p) :
    ∃ K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ,
      fillPhaseOp g a * g.addressed.op = Matrix.placeOn g.ports K := by
  apply afterLocation_as_replacement p g (fillPhaseOp g a)
  exact ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr g.target_mem_ports)
    (ManyBody.placeAt_mem_supportedOperators _ _)

/-- The ideal suffix pulls the local phase back to the original
intermediate dit. This theorem uses a cut in the actual fill list
and keeps the full complex amplitude of the prepared target. -/
theorem fillPhase_ket (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (cut : TargetFill α hα h₀ seeds = before ++ g :: after)
    (a : ZMod p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ)
    (hK : fillPhaseOp g a * g.addressed.op = Matrix.placeOn g.ports K) (x : W) :
    (TargetFault.fill before after g cut K : TargetFault α hα h₀ seeds).ket x =
      QuditPauli.phaseChar p (a * (schedulePerm after).symm (scaleByNodes α h₀ x) g.target) *
        syndromeTarget (reedSolomon α k).toAddSubgroup x := by
  classical
  let U : Matrix W W ℂ := (FifthPreparation.seedFourier p seeds).op
  let G : Matrix W W ℂ := g.addressed.op
  let B : Matrix W W ℂ := eval (before.map FeedbackGate.addressed)
  let D : Matrix W W ℂ := eval (after.map FeedbackGate.addressed)
  let β : W → ℂ := (G * B) *ᵥ (fun x => U x 0)
  let y := (schedulePerm after).symm (scaleByNodes α h₀ x)
  have hclean : syndromeTarget (reedSolomon α k).toAddSubgroup x = β y := by
    rw [← targetPrepare_zero α hα h₀ seeds x, targetPrepare, nodeUnscale_eq,
      Qudit.permMatrix_mul_apply, FifthPreparation.preparationOp]
    change (eval ((TargetFill α hα h₀ seeds).map FeedbackGate.addressed) *
      U : Matrix W W ℂ) (scaleByNodes α h₀ x) 0 = β y
    rw [cut, List.map_append, List.map_cons, eval_append, eval]
    change ((D * G) * B * U : Matrix W W ℂ) (scaleByNodes α h₀ x) 0 = β y
    have hm : ((D * G) * B) * U = D * ((G * B) * U) := by
      simp only [Matrix.mul_assoc]
    rw [hm]
    change (eval (after.map FeedbackGate.addressed) * ((G * B) * U) :
      Matrix W W ℂ) (scaleByNodes α h₀ x) 0 = β y
    rw [eval_addressed, Qudit.permMatrix_mul_apply]
    rfl
  have hstep :
      Matrix.placeOn g.ports K *ᵥ (B *ᵥ (fun x => U x 0)) = fillPhaseOp g a *ᵥ β := by
    rw [← hK]
    change (fillPhaseOp g a * G) *ᵥ (B *ᵥ fun x => U x 0) =
      fillPhaseOp g a *ᵥ ((G * B) *ᵥ fun x => U x 0)
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  change (nodeUnscale α h₀ *ᵥ (eval (after.map FeedbackGate.addressed) *ᵥ
    (Matrix.placeOn g.ports K *ᵥ (B *ᵥ fun x => U x 0)))) x = _
  rw [hstep, nodeUnscale_eq, perm_mulVec, eval_addressed, perm_mulVec]
  change (fillPhaseOp g a *ᵥ β) y = _
  rw [fillPhaseOp, ManyBody.placeAt_diagonal, Matrix.mulVec_diagonal, hclean]

end

end FTQCLean.AharonovBenOr.RecoveryResourceBoundary

end
