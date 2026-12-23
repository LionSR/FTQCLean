/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.DualExtractionFaultSets

/-!
# Compiled polynomial correction with both report banks retained

The clean attachment is the addressed repeated extraction and tail in
each basis. The phase half surrounds that same circuit with the physical
weighted Fourier layers. The two banks of supplied targets and reserve
words are explicit, and both halves retain their raw and work registers.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.CompiledRecoveryAttachment

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations RecoveryFaultSets

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p

/-- A complete ordering of all copy visits and of all private
arithmetic lanes. Either half can use this serial order. -/
noncomputable def schedule (I : Type) [Fintype I] [DecidableEq I] : Schedule I where
  visits := (Finset.univ : Finset (I × I)).toList
  visits_nodup := Finset.nodup_toList _
  all_visits := by simp
  order := (Finset.univ : Finset I).toList
  order_nodup := Finset.nodup_toList _
  all_lanes := by simp

variable {R : Type}

/-- The middle half is an actual rectangular operation, from the live
data to the same data and the fresh compiled output workspace. -/
noncomputable def ditRun (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Out → ℂ) :=
  runInput C q s.visits s.order b

/-- Attach any specified middle program between the real forward and
inverse Fourier layers on the data. -/
noncomputable def rotateRun (c : I → (ZMod p)ˣ)
    (M : (R × W → ℂ) →ₗ[ℂ] (R × Out → ℂ)) :
    (R × W → ℂ) →ₗ[ℂ] (R × Out → ℂ) :=
  (onData (weightedFourierCircuit p c).adjoint.op).comp
    (M.comp (wordAction (weightedFourierCircuit p c).op))

noncomputable def phaseRun (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Out → ℂ) :=
  rotateRun p c (ditRun p s C q b)

/-- The fault-free composite uses one selected word and never erases
a previously produced report, compiler workspace, or reserve. -/
noncomputable def run (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W) :
    (R × W → ℂ) →ₗ[ℂ] ((R × Env) × Out → ℂ) :=
  (phaseRun p sZ (reedSolomon α (2 * d + 1)) (d / 2)
    (polynomialFourierWeights p α hα h₀) bZ).comp
    (keepEarlierPorts.comp (ditRun p sX (reedSolomon α (d + 1)) d bX))

/-- Evaluating a live reference coordinate commutes with the complete
compiled program. The data and both physical output banks are unchanged. -/
theorem run_fiber (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W) (v : R × W → ℂ)
    (r : R) (u : Env) (y : Out) :
    run p sX sZ α hα h₀ d bX bZ v ((r, u), y) =
      run p sX sZ α hα h₀ d bX bZ (fun x : Unit × W => v (r, x.2)) (((), u), y) := rfl

/-- The first raw outcome can still be selected after the phase half. -/
noncomputable def selectEarlier (rawX : Raw I p) :
    ((R × Env) × Out → ℂ) →ₗ[ℂ] ((R × Env) × Out → ℂ) where
  toFun ψ y :=
    if PrivateReports.readRaw (outputSplit.symm (readData y.2, y.1.2)) = rawX then ψ y else 0
  map_add' ψ φ := by
    funext y
    by_cases h : PrivateReports.readRaw (outputSplit.symm (readData y.2, y.1.2)) = rawX <;>
      simp [h]
  map_smul' k ψ := by
    funext y
    by_cases h : PrivateReports.readRaw (outputSplit.symm (readData y.2, y.1.2)) = rawX <;>
      simp [h]

/-- Both raw outcomes are selected, with both physical banks retained. -/
noncomputable def selectBoth (rawX rawZ : Raw I p) :
    ((R × Env) × Out → ℂ) →ₗ[ℂ] ((R × Env) × Out → ℂ) :=
  (selectRaw rawZ).comp (selectEarlier p rawX)

omit [DecidableEq I] in
theorem dataWeyl_zero (ψ : R × W → ℂ) : dataWeyl 0 0 ψ = ψ := by
  funext y
  simp [dataWeyl]

omit [DecidableEq I] in
theorem radius_le_minDist (α : W) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (h : 2 * q + k ≤ Fintype.card I) :
    ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W) := by
  have hm := minDist_reedSolomon hα hk (by omega : k ≤ Fintype.card I)
  have hc : ((2 * q + 1 : ℕ) : ℕ∞) + (k : ℕ∞) ≤ Fintype.card I + 1 := by
    exact_mod_cast (show 2 * q + 1 + k ≤ Fintype.card I + 1 by omega)
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top k)).mp (hm ▸ hc)

private theorem radius_mono (q n : ℕ) (h : n ≤ q) :
    ((2 * n + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
  exact_mod_cast (show 2 * n + 1 ≤ 2 * q + 1 by omega)

theorem ditRun_weyl (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (a z b : W) (ha : hammingNorm a ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    ditRun p s C q b (dataWeyl a z ψ) =
      dataSpectator (dataWeyl 0 z ψ) (idealSpectator C q a b) :=
  runInput_dataWeyl C q s.visits s.visits_nodup s.all_visits
    s.order s.order_nodup s.all_lanes a z b ha ((radius_mono q _ ha).trans hd) ψ hψ

/-- The clean complementary half removes the phase error in its
declared radius, preserving the original dit shift and the exact
coherent report coefficient. -/
theorem phaseRun_weyl (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (a z b : W) (hz : hammingNorm z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    phaseRun p s C q c b (dataWeyl a z ψ) =
      let e := weightedFourierPhaseShift p c z
      QuditPauli.phaseChar p (forwardPhase c a ⬝ᵥ e) •
        dataSpectator (dataWeyl a 0 ψ) (idealSpectator C q e b) := by
  let e := weightedFourierPhaseShift p c z
  let t := forwardPhase c a
  have he : hammingNorm e ≤ q := by simpa only [e, hammingNorm_weightedFourierPhaseShift] using hz
  have hshift : inverseShift c t = a := by
    funext i
    exact mul_div_cancel_left₀ (a i) (c i).ne_zero
  have hphase : inversePhase c 0 = 0 := by
    funext i
    simp [inversePhase]
  simp only [phaseRun, rotateRun, LinearMap.comp_apply]
  rw [forwardFourier_dataWeyl, map_smul, ditRun_weyl p s C q e t b he hd _ hF,
    map_smul, onData_dataSpectator, inverseFourier_dataWeyl, wordFourier_cancel,
    hshift, hphase]
  simp only [dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_smul, e]

omit [DecidableEq I] in
private theorem attachEarlier_support (C : LinearCode (ZMod p) I) (ψ : R × W → ℂ)
    (η : Env → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    ∀ y, attachEarlier ψ η y ≠ 0 → y.2 ∈ C := by
  rintro ⟨⟨r, u⟩, x⟩ h
  apply hψ (r, x)
  intro hzero
  exact h (by simp [attachEarlier, hzero])

private theorem attachEarlier_rotated (c : I → (ZMod p)ˣ) (ψ : R × W → ℂ) (η : Env → ℂ) :
    wordAction (weightedFourierCircuit p c).op (attachEarlier ψ η) =
      attachEarlier (wordAction (weightedFourierCircuit p c).op ψ) η := by
  funext ⟨⟨r, u⟩, x⟩
  simp only [wordAction, LinearMap.coe_mk, AddHom.coe_mk, attachEarlier, Matrix.mulVec, dotProduct,
    ← mul_assoc, Finset.sum_mul]

theorem attachEarlier_rotated_support (C : LinearCode (ZMod p) I)
    (c : I → (ZMod p)ˣ) (ψ : R × W → ℂ) (η : Env → ℂ)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    ∀ y, wordAction (weightedFourierCircuit p c).op (attachEarlier ψ η) y ≠ 0 → y.2 ∈ C := by
  rw [attachEarlier_rotated p c ψ η]
  exact attachEarlier_support p C _ η hF

theorem bothSpectators_product (ψ : R × W → ℂ) (ηX ηZ : Env → ℂ) :
    dataSpectator (attachEarlier ψ ηX) ηZ =
      bothSpectators ψ (fun u => ηX u.1 * ηZ u.2) := by
  funext y
  simp only [dataSpectator, attachEarlier, bothSpectators, mul_assoc]

/-- Exact clean compiled correction of a mixed Weyl error, including
the entire complex coefficient of both physically produced banks. -/
theorem run_weyl (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (bX bZ a z : W) (ha : hammingNorm a ≤ d) (hz : hammingNorm z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) :
    let c := polynomialFourierWeights p α hα h₀
    let B := reedSolomon α (d + 1)
    let C := reedSolomon α (2 * d + 1)
    let v := polynomialJointKet α h₀ d ψ
    run p sX sZ α hα h₀ d bX bZ (dataWeyl a z v) =
      bothSpectators v (fun u => idealSpectator B d a bX u.1 *
        idealSpectator C (d / 2) (weightedFourierPhaseShift p c z) bZ u.2) := by
  intro c B C v
  have hB : ∀ y, v y ≠ 0 → y.2 ∈ B := polynomialJointKet_support α h₀ d ψ
  have hC : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C := by
    simpa only [c, v, C, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α hα h₀ (d := d) (by omega) ψ
  have hBX := radius_le_minDist p α hα (k := d + 1) (q := d) (by omega) (by omega)
  have hCZ := radius_le_minDist p α hα (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  change phaseRun p sZ C (d / 2) c bZ (keepEarlierPorts
    (ditRun p sX B d bX (dataWeyl a z v))) = _
  rw [ditRun_weyl p sX B d a z bX ha hBX v hB, keepEarlierPorts_dataWeyl,
    phaseRun_weyl p sZ C (d / 2) c 0 z bZ hz hCZ _
      (attachEarlier_rotated_support p C c v _ hC), dataWeyl_zero]
  dsimp only
  rw [bothSpectators_product]
  have hzero : forwardPhase c (0 : W) = 0 := by
    funext i
    simp [forwardPhase]
  rw [hzero, zero_dotProduct, AddChar.map_zero_eq_one, one_smul]

end FTQCLean.AharonovBenOr.CompiledRecoveryAttachment
