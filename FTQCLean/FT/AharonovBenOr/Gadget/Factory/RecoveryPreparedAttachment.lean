/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryTargetPreparation

/-!
# Input errors and prepared recovery resources

The two budgets are checked together at the appropriate extraction
boundaries. The compiled tail may add a residual without increasing
the earlier report's radius. Both report banks and all reference and
workspace amplitudes stay live.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryResourceBoundary

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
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

end FTQCLean.AharonovBenOr.RecoveryResourceBoundary
