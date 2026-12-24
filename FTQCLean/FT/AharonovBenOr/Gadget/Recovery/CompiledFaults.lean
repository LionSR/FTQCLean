/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionFaults
import FTQCLean.Classical.StoredControl

/-!
# Compiled correction with stored reports

One fault in the compiled correction with supplied ancillas, both tails attached, and corruption of
stored control bits.
-/

section

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.CompiledRecoveryAttachment

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

/-!
## Compiled polynomial correction with both report banks retained

The clean attachment is the addressed repeated extraction and tail in
each basis. The phase half surrounds that same circuit with the physical
weighted Fourier layers. The two banks of supplied targets and reserve
words are explicit, and both halves retain their raw and work registers.
-/

section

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

end

/-!
## A single fault in supplied-resource compiled correction

The fault is in either of the two native halves. The other half
is the clean compiled circuit. In particular, the first half is
not replaced by an ideal syndrome oracle when the second half fails.
-/

section

open RecoveryFaultLocations RecoveryFaultSets AddressedFaultSupport

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p

/-- The original addressed fault in one half, with the other half clean. -/
abbrev Fault (sX sZ : Schedule I) (α : W) (d : ℕ) :=
  HalfFault sX (reedSolomon α (d + 1)) d ⊕ PhaseFault sZ (reedSolomon α (2 * d + 1)) (d / 2)

variable {R : Type} {sX sZ : Schedule I} {α : I → ZMod p} {d : ℕ}

/-- On an encoded input, restriction to the first extraction code
keeps every nonzero input amplitude. The restricted domain is the
physical initializer interface of the native faulty half. -/
noncomputable def Fault.run (f : Fault p sX sZ α d) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (bX bZ : W) (v : R × W → ℂ) :
    (R × Env) × Out → ℂ :=
  match f with
  | .inl fX =>
    phaseRun p sZ (reedSolomon α (2 * d + 1)) (d / 2)
      (polynomialFourierWeights p α hα h₀) bZ
      (keepEarlierPorts (fX.run 0 bX (fun y => v (y.1, y.2.val))))
  | .inr fZ =>
    fZ.run (polynomialFourierWeights p α hα h₀) 0 bZ
      (keepEarlierPorts (ditRun p sX (reedSolomon α (d + 1)) d bX v))

private theorem lane_of_raw (i : I) (v : R × W → ℂ) (w : R × Out → ℂ)
    (hw : ∀ raw, selectRaw raw w ∈ laneWeylSpan i v) : w ∈ laneWeylSpan i v := by
  classical
  have h : (∑ raw : Raw I p, selectRaw raw w) = w := by
    funext y
    simp [selectRaw]
  rw [← h]
  exact Submodule.sum_mem _ (fun raw _ => hw raw)

private theorem support_single (i : I) (a : ZMod p) : wordSupport (Pi.single i a) ⊆ {i} := by
  intro j hj
  rw [Finset.mem_singleton]
  by_contra h
  have hn : (Pi.single i a : W) j ≠ 0 := (Finset.mem_filter.mp hj).2
  exact hn (by rw [Pi.single_eq_of_ne h])

private theorem norm_single (i : I) (a : ZMod p) : hammingNorm (Pi.single i a : W) ≤ 1 := by
  simpa only [hammingNorm_eq_support_card, Finset.card_singleton] using
    Finset.card_le_card (support_single p i a)

omit [DecidableEq I] in
private theorem norm_zero : hammingNorm (0 : W) = 0 := by
  simp [hammingNorm_eq_support_card, wordSupport]

omit [DecidableEq I] in
private theorem support_zero (i : I) : wordSupport (0 : W) ⊆ {i} := by
  simp [wordSupport]

private theorem phase_after_lane (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (b : W) (hq : 1 ≤ q)
    (hD : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (i : I) (v : R × W → ℂ)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C)
    (w : R × Out → ℂ) (hw : w ∈ laneWeylSpan i v) :
    phaseRun p s C q c b (keepEarlierPorts w) ∈ stitchedWeylSpan {i} v := by
  change w ∈ (stitchedWeylSpan {i} v).comap ((phaseRun p s C q c b).comp keepEarlierPorts)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨⟨⟨a, z⟩, η⟩, rfl⟩
  let A : W := Pi.single i a
  let Z : W := Pi.single i z
  change phaseRun p s C q c b (keepEarlierPorts (dataSpectator (dataWeyl A Z v) η)) ∈
    stitchedWeylSpan {i} v
  rw [keepEarlierPorts_dataWeyl,
    phaseRun_weyl p s C q c A Z b ((norm_single p i z).trans hq) hD _
      (attachEarlier_rotated_support p C c v η hF)]
  dsimp only
  apply Submodule.smul_mem
  have he : dataWeyl A 0 (attachEarlier v η) = attachEarlier (dataWeyl A 0 v) η := by
    funext y
    simp only [dataWeyl, attachEarlier, mul_assoc]
  rw [he, bothSpectators_product]
  exact Submodule.subset_span ⟨A, 0, support_single p i a, support_zero p i, _, rfl⟩

private theorem lane_attach (i : I) (v : R × W → ℂ) (η : Env → ℂ) :
    laneWeylSpan i (attachEarlier v η) ≤ stitchedWeylSpan {i} v := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨⟨a, z⟩, ξ⟩, rfl⟩
  exact Submodule.subset_span
    ⟨Pi.single i a, Pi.single i z, support_single p i a, support_single p i z,
      fun u => η u.1 * ξ u.2, funext fun _ => by
        simp only [dataSpectator, attachEarlier, bothSpectators, dataWeyl, mul_assoc]⟩

/-- Restrict either raw bank without changing the possible residual
data errors. A first-bank predicate depends only on its spectator
ports, even when the second half changes the data word. -/
theorem selectBoth_stitched (rawX rawZ : Raw I p) (D : Finset I) (v : R × W → ℂ)
    (w : (R × Env) × Out → ℂ) (hw : w ∈ stitchedWeylSpan D v) :
    selectBoth p rawX rawZ w ∈ stitchedWeylSpan D v := by
  change w ∈ (stitchedWeylSpan D v).comap (selectBoth p rawX rawZ)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  apply Submodule.subset_span
  refine ⟨a, z, ha, hz,
    fun u => if PrivateReports.readRaw (outputSplit.symm (0, u.1)) = rawX ∧
      PrivateReports.readRaw (outputSplit.symm (0, u.2)) = rawZ then η u else 0, ?_⟩
  funext y
  have hr (x y : W) (u : Env) :
      PrivateReports.readRaw (outputSplit.symm (x, u)) =
      PrivateReports.readRaw (outputSplit.symm (y, u)) := rfl
  change (if PrivateReports.readRaw y.2 = rawZ then
    if PrivateReports.readRaw (outputSplit.symm (readData y.2, y.1.2)) = rawX then
      bothSpectators (dataWeyl a z v) η y else 0 else 0) = _
  have hraw := hr (readData y.2) 0 (outputSplit y.2).2
  rw [show outputSplit.symm (readData y.2, (outputSplit y.2).2) = y.2 from
    outputSplit.symm_apply_apply y.2] at hraw
  rw [hr (readData y.2) 0 y.1.2, hraw]
  by_cases hx : PrivateReports.readRaw (outputSplit.symm (0, y.1.2)) = rawX <;>
    by_cases hz' : PrivateReports.readRaw (outputSplit.symm (0, (outputSplit y.2).2)) = rawZ <;>
    simp [bothSpectators, hx, hz']

/-- Budget B for an arbitrary encoded input with live reference. The
clean companion half is compiled, and the faulty half leaves at most
one data lane in error in every joint raw branch. -/
theorem Fault.recovered (f : Fault p sX sZ α d) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ : W) (ψ : R × ZMod p → ℂ) :
    let v := polynomialJointKet α h₀ d ψ
    ∃ i : I, ∀ rawX rawZ, selectBoth p rawX rawZ (f.run p hα h₀ bX bZ v) ∈
      stitchedWeylSpan {i} v := by
  intro v
  let c := polynomialFourierWeights p α hα h₀
  let B := reedSolomon α (d + 1)
  let C := reedSolomon α (2 * d + 1)
  have hB : ∀ y, v y ≠ 0 → y.2 ∈ B := polynomialJointKet_support α h₀ d ψ
  have hC : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C := by
    simpa only [c, v, C, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α hα h₀ (d := d) (by omega) ψ
  have hBX := radius_le_minDist p α hα (k := d + 1) (q := d) (by omega) (by omega)
  have hCZ := radius_le_minDist p α hα (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  cases f with
  | inl fX =>
    let ψX : R × B → ℂ := fun y => v (y.1, y.2.val)
    have hh : fX.headroom ≤ 1 := by cases fX <;> simp [HalfFault.headroom]
    have hrad : hammingNorm (0 : W) + fX.headroom ≤ d := by rw [norm_zero p]; omega
    obtain ⟨i, hi⟩ := fX.recovered sX α hα (by omega) (by omega) (by omega) 0 bX hrad ψX
    rw [show extendCode B ψX = v from extendCode_restrict B v hB] at hi
    have h := phase_after_lane p sZ C (d / 2) c bZ (by omega) hCZ i v hC _
      (lane_of_raw p i v _ hi)
    simp only [Fault.run]
    exact ⟨i, fun rawX rawZ => selectBoth_stitched p rawX rawZ {i} v _ h⟩
  | inr fZ =>
    let η := idealSpectator B d 0 bX
    have hh : fZ.headroom ≤ 1 := by
      cases fZ with
      | middle m => cases m <;> simp [PhaseFault.headroom, HalfFault.headroom]
      | fourier dir => cases dir <;> simp [PhaseFault.headroom]
      | finalWait => simp [PhaseFault.headroom]
    have hrad : hammingNorm (0 : W) + fZ.headroom ≤ d / 2 := by rw [norm_zero p]; omega
    have hdit : ditRun p sX B d bX v = dataSpectator v η := by
      simpa only [dataWeyl_zero] using ditRun_weyl p sX B d 0 0 bX
        ((norm_zero p).le.trans (Nat.zero_le d)) hBX v hB
    have hkeep : keepEarlierPorts (ditRun p sX B d bX v) = attachEarlier v η := by
      rw [hdit]
      simpa only [dataWeyl_zero] using (keepEarlierPorts_dataWeyl (0 : W) (0 : W) v η)
    obtain ⟨i, hi⟩ := fZ.recovered sZ α hα (by omega) (by omega) (by omega)
      c 0 bZ hrad (attachEarlier v η) (attachEarlier_rotated_support p C c v η hC)
    have h := lane_attach p i v η (lane_of_raw p i _ _ hi)
    have hw : Fault.run p (.inr fZ : Fault p sX sZ α d) hα h₀ bX bZ v ∈
        stitchedWeylSpan {i} v := by
      change fZ.run c 0 bZ (keepEarlierPorts (ditRun p sX B d bX v)) ∈ stitchedWeylSpan {i} v
      rw [hkeep]
      exact h
    exact ⟨i, fun rawX rawZ => selectBoth_stitched p rawX rawZ {i} v _ hw⟩

/-- A replacement of a final wait acts *after* the compiled clean
phase half. The supported initialization used by the faulty and
arbitrary-input paths produces the same physical bank. -/
theorem finalWait_eq (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hm : Fintype.card I = 3 * d + 1) (bX bZ : W)
    (ψ : R × ZMod p → ℂ) (site : PrivateReports.Site I p) (F : Matrix Out Out ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (waitGate site).ports) :
    let v := polynomialJointKet α h₀ d ψ
    Fault.run p (.inr (.finalWait site F hF) : Fault p sX sZ α d) hα h₀ bX bZ v =
      outputAction F (run p sX sZ α hα h₀ d bX bZ v) := by
  intro v
  let c := polynomialFourierWeights p α hα h₀
  let B := reedSolomon α (d + 1)
  let C := reedSolomon α (2 * d + 1)
  let w := keepEarlierPorts (ditRun p sX B d bX v)
  have hB : ∀ y, v y ≠ 0 → y.2 ∈ B := polynomialJointKet_support α h₀ d ψ
  have hC : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C := by
    simpa only [c, v, C, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α hα h₀ (d := d) (by omega) ψ
  have hBX := radius_le_minDist p α hα (k := d + 1) (q := d) (by omega) (by omega)
  have hCZ := radius_le_minDist p α hα (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  have hw : w = attachEarlier v (idealSpectator B d 0 bX) := by
    have he : ditRun p sX B d bX v = dataSpectator v (idealSpectator B d 0 bX) := by
      simpa only [dataWeyl_zero] using ditRun_weyl p sX B d 0 0 bX
        ((norm_zero p).le.trans (Nat.zero_le d)) hBX v hB
    change keepEarlierPorts (ditRun p sX B d bX v) = _
    rw [he]
    simpa only [dataWeyl_zero] using (keepEarlierPorts_dataWeyl (0 : W) (0 : W) v _)
  let U := (weightedFourierCircuit p c).op
  let wC : (R × Env) × C → ℂ := fun y => wordAction U w (y.1, y.2.val)
  have hrot : ∀ y, wordAction U w y ≠ 0 → y.2 ∈ C := by
    rw [hw]
    exact attachEarlier_rotated_support p C c v _ hC
  have hclean := ditRun_weyl p sZ C (d / 2) 0 0 bZ
    ((norm_zero p).le.trans (Nat.zero_le _)) hCZ (wordAction U w) hrot
  simp only [dataWeyl_zero] at hclean
  have hsmall : ((2 * hammingNorm (0 : W) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set W) := by
    rw [norm_zero p]
    exact (show ((1 : ℕ) : ℕ∞) ≤ ((2 * (d / 2) + 1 : ℕ) : ℕ∞) by exact_mod_cast (by omega)).trans
      hCZ
  have he : weightedFourierPhaseShift p c 0 = 0 := by
    funext i
    simp [weightedFourierPhaseShift]
  change outputAction F (onData (weightedFourierCircuit p c).adjoint.op
    (runTail C sZ.visits (weightedFourierPhaseShift p c 0) bZ wC
      (eval (tailGates C (d / 2) sZ.order)))) =
        outputAction F (onData (weightedFourierCircuit p c).adjoint.op
          (ditRun p sZ C (d / 2) bZ (wordAction U w)))
  rw [he, hclean, runTail_ideal C (d / 2) sZ.visits sZ.visits_nodup sZ.all_visits
    sZ.order sZ.order_nodup sZ.all_lanes 0 bZ ((norm_zero p).le.trans (Nat.zero_le _))
    hsmall wC, show extendCode C wC = wordAction U w from extendCode_restrict C _ hrot]

/-- A unit shift replacing the final identity at one data wire. -/
noncomputable def finalShift (i : I) : Fault p sX sZ α d :=
  .inr (.finalWait (i, .inr 0)
    (ManyBody.placeAt (i, .inr 0)
      (Matrix.of fun a b : ZMod p => if a = b + 1 then 1 else 0))
    (ManyBody.placeAt_mem_supportedOperators _ _))

/-- A final data wait can translate the output directly. There is no
subsequent physical correction in the attachment, and the raw banks
are untouched by this replacement. -/
theorem finalShift_apply (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hm : Fintype.card I = 3 * d + 1) (bX bZ : W)
    (ψ : R × ZMod p → ℂ) (i : I) (y : (R × Env) × Out) :
    let v := polynomialJointKet α h₀ d ψ
    (finalShift p (sX := sX) (sZ := sZ) (α := α) (d := d) i).run p hα h₀ bX bZ v y =
      run p sX sZ α hα h₀ d bX bZ v
        (y.1, Function.update y.2 (i, .inr 0) (y.2 (i, .inr 0) - 1)) := by
  intro v
  let site : PrivateReports.Site I p := (i, .inr 0)
  let K : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun a b => if a = b + 1 then 1 else 0
  have hF : ManyBody.placeAt site K ∈
      ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
        (waitGate site).ports := ManyBody.placeAt_mem_supportedOperators _ _
  change (Fault.run p (.inr (.finalWait site (ManyBody.placeAt site K) hF) :
    Fault p sX sZ α d) hα h₀ bX bZ v) y = _
  rw [finalWait_eq p hα h₀ hm bX bZ ψ site _ hF]
  change (ManyBody.placeAt site K *ᵥ (fun z => run p sX sZ α hα h₀ d bX bZ v (y.1, z)))
    y.2 = _
  rw [ManyBody.placeAt_mulVec_apply]
  simp only [K, Matrix.of_apply, ← sub_eq_iff_eq_add, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, site]

end

end FTQCLean.AharonovBenOr.CompiledRecoveryAttachment

end

/-!
## Stored control corruption in polynomial recovery

Changing one already independent raw copy before use is a lane fault;
it is charged to that copy's *consumer lane*, not to its raw-word
coordinate. This is a fixed-basis classical fault inserted before
feedback, not a relabeling of a quantum instrument after all uses.

The actual compiled recovery has private lanes. A single shared
broadcast guard is a distinct, unsafe implementation.
-/

namespace FTQCLean.AharonovBenOr.RecoveryStoredReports

open FeedbackGate

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Raw" => I → W
local notation "Basis" => CoordinateRecovery.Basis I p

/-- State at the input of the existing terminal schedule after writing
one reject bit per lane. The data, reserve, and correction stay unchanged. -/
def withGuards (x : Basis) (g : I → Bool) : Basis
  | (i, .reject) => if g i then 1 else 0
  | (i, t) => x (i, t)

omit [Fintype I] in
/-- The actual terminal gate list uses only its own stored guard; it
does not read a shared global flag. Scratch must start clean. -/
theorem recoverySchedule_withGuards (order : List I) (hn : order.Nodup)
    (j : I) (hj : j ∈ order) (x : Basis) (g : I → Bool) (hw : x (j, .work) = 0) :
    schedulePerm (CoordinateRecovery.recoverySchedule order) (withGuards x g) (j, .data) =
      if g j then x (j, .replacement) else x (j, .data) + x (j, .correction) := by
  let y := withGuards x g
  rw [CoordinateRecovery.recoverySchedule_apply order hn j hj]
  change schedulePerm (CoordinateRecovery.laneSchedule j) y (j, .data) = _
  have hwork : y (j, .work) = 0 := hw
  cases h : g j with
  | false =>
    have hz : y (j, .reject) = 0 := by simp [y, withGuards, h]
    rw [CoordinateRecovery.laneSchedule_accept j y hz hwork]
    simp [y, withGuards]
  | true =>
    have ho : y (j, .reject) = 1 := by simp [y, withGuards, h]
    rw [CoordinateRecovery.laneSchedule_reject j y ho hwork]
    simp [y, withGuards]

/-- Every stored word can be arbitrary: the compiled result at lane
`j` depends on `raw j`, even when there is no common correct coset. -/
theorem compiled_lane_output (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x reserve : W) (raw : Raw) (j : I) :
    schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, reserve), raw))
      (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      if q < hammingNorm (correctionLeader C (raw j)) then reserve j
        else x j - correctionLeader C (raw j) j := by
  let input := RepeatedExtraction.wordBasis.symm (x, raw)
  let coord := RepeatedExtraction.coordinateInputs C q input reserve
  let g : I → Bool := fun i => decide (q < hammingNorm (correctionLeader C (raw i)))
  have ht := congrFun (PrivateReports.reportAndUse_terminal C q order hn hall input reserve)
    (j, CoordinateRecovery.Port.data)
  change schedulePerm (PrivateReports.reportAndUse C q order)
    (PrivateReports.prepared ((x, reserve), raw))
    (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      schedulePerm (CoordinateRecovery.recoverySchedule order) coord (j, .data) at ht
  rw [ht]
  have hc : withGuards coord g = coord := by
    funext ⟨i, t⟩
    cases t <;> try rfl
    by_cases h : q < hammingNorm (correctionLeader C (raw i)) <;>
      simp [withGuards, coord, RepeatedExtraction.coordinateInputs, g, input,
        RepeatedExtraction.wordBasis, h]
  rw [← hc]
  have hw : coord (j, .work) = 0 := rfl
  rw [recoverySchedule_withGuards order hn j (hall j) coord g hw]
  by_cases h : q < hammingNorm (correctionLeader C (raw j)) <;>
    simp [g, h, coord, RepeatedExtraction.coordinateInputs, input,
      RepeatedExtraction.wordBasis, sub_eq_add_neg]

/-- The same data and reserve with one overwritten stored raw word can
only change the consumed lane, even if the overwrite flips rejection. -/
theorem compiled_overwrite_eq_off_lane (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (x reserve : W) (raw raw' : Raw) (bad : I) (hraw : ∀ j ≠ bad, raw' j = raw j) :
    ∀ j ≠ bad,
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve), raw'))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve), raw))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) := by
  intro j hj
  rw [compiled_lane_output C q order hn hall, compiled_lane_output C q order hn hall, hraw j hj]

/-- The corresponding statement for exactly one corrupted stored raw *dit*.
The two indices are deliberately distinct in this model. -/
theorem compiled_rawDit_eq_off_lane (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (x reserve : W) (raw : Raw) (bad column : I) (a : ZMod p) :
    ∀ j ≠ bad,
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve),
          Function.update raw bad (Function.update (raw bad) column a)))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve), raw))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) := by
  apply compiled_overwrite_eq_off_lane C q order hn hall x reserve _ _ bad
  intro j hj
  exact Function.update_of_ne hj _ _

omit [DecidableEq I] in
/-- Voting takes place on decoded leaders, not on raw words (which may
differ by any codeword). Under two consistent surviving copies even an
arbitrary corrupted third copy cannot alter the chosen leader. -/
theorem vote_leader_of_two (C : LinearCode (ZMod p) I) (a b c e : W)
    (h : (a - e ∈ C ∧ b - e ∈ C) ∨ (a - e ∈ C ∧ c - e ∈ C) ∨
      (b - e ∈ C ∧ c - e ∈ C)) :
    FTQCLean.Classical.StoredControl.vote (correctionLeader C a) (correctionLeader C b)
      (correctionLeader C c) = correctionLeader C e := by
  apply FTQCLean.Classical.StoredControl.vote_of_two
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · exact Or.inl ⟨RecoveryCosetReserve.leader_eq_of_sub_mem C ha,
      RecoveryCosetReserve.leader_eq_of_sub_mem C hb⟩
  · exact Or.inr (Or.inl ⟨RecoveryCosetReserve.leader_eq_of_sub_mem C ha,
      RecoveryCosetReserve.leader_eq_of_sub_mem C hc⟩)
  · exact Or.inr (Or.inr ⟨RecoveryCosetReserve.leader_eq_of_sub_mem C hb,
      RecoveryCosetReserve.leader_eq_of_sub_mem C hc⟩)

omit [Fintype I] in
/-- A guard overwritten before it is broadcast is a common-mode
fault. At every lane whose data and reserve differ, this change
modifies the output, even with no quantum fault in the terminal gates. -/
theorem shared_guard_broadcast (order : List I) (hn : order.Nodup)
    (hall : ∀ i, i ∈ order) (x : Basis)
    (hw : ∀ j, x (j, .work) = 0) (hfix : ∀ j, x (j, .correction) = 0) :
    (fun j => schedulePerm (CoordinateRecovery.recoverySchedule order)
        (withGuards x (fun _ => false)) (j, .data)) = (fun j => x (j, .data)) ∧
    (fun j => schedulePerm (CoordinateRecovery.recoverySchedule order)
        (withGuards x (fun _ => true)) (j, .data)) = (fun j => x (j, .replacement)) := by
  constructor <;> funext j <;> rw [recoverySchedule_withGuards order hn j (hall j) x _ (hw j)]
  · simp [hfix]
  · rfl

omit [Fintype I] in
/-- Flipping one private stored guard is confined to its actual consumer,
not all lanes with the same original true outcome. -/
theorem storedGuard_eq_off_lane (order : List I) (hn : order.Nodup)
    (hall : ∀ i, i ∈ order) (x : Basis) (g : I → Bool)
    (hw : ∀ j, x (j, .work) = 0) (bad : I) (v : Bool) :
    ∀ j ≠ bad,
      schedulePerm (CoordinateRecovery.recoverySchedule order)
        (withGuards x (Function.update g bad v)) (j, .data) =
      schedulePerm (CoordinateRecovery.recoverySchedule order)
        (withGuards x g) (j, .data) := by
  intro j hj
  rw [recoverySchedule_withGuards order hn j (hall j) x _ (hw j),
    recoverySchedule_withGuards order hn j (hall j) x _ (hw j), Function.update_of_ne hj]

/-- Updating the stored raw word at one digit is exactly an update
of the named physical raw port immediately before the private use.
All other initialized ports, including scratch and guard, are unchanged. -/
theorem prepared_rawDit_update (x reserve : W) (raw : Raw) (bad column : I) (a : ZMod p) :
    PrivateReports.prepared ((x, reserve),
        Function.update raw bad (Function.update (raw bad) column a)) =
      Function.update (PrivateReports.prepared ((x, reserve), raw))
        (PrivateReports.rawSite bad column) a := by
  funext s
  by_cases hs : s = PrivateReports.rawSite (p := p) bad column
  · rw [hs, Function.update_self]
    change Function.update raw bad (Function.update (raw bad) column a) bad column = a
    simp
  · rw [Function.update_of_ne hs]
    rcases s with ⟨i, t | t⟩
    · cases t with
      | raw r =>
        cases r with
        | none => rfl
        | some j =>
          change Function.update raw bad (Function.update (raw bad) column a) i j = raw i j
          by_cases hi : i = bad
          · subst i
            have hj : j ≠ column := fun he => hs (by subst j; rfl)
            rw [Function.update_self, Function.update_of_ne hj]
          · rw [Function.update_of_ne hi]
      | data _ => rfl
      | product _ => rfl
      | factor => rfl
      | coefficient => rfl
    · rfl

/-- A false stored symbol at the physical raw address can only
change one lane's terminal data. No post-use record relabeling is used. -/
theorem compiled_physicalRawDit_eq_off_lane (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (x reserve : W) (raw : Raw) (bad column : I) (a : ZMod p) :
    ∀ j ≠ bad,
      schedulePerm (PrivateReports.reportAndUse C q order)
        (Function.update (PrivateReports.prepared ((x, reserve), raw))
          (PrivateReports.rawSite bad column) a)
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve), raw))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) := by
  intro j hj
  rw [← prepared_rawDit_update]
  exact compiled_rawDit_eq_off_lane C q order hn hall x reserve raw bad column a j hj

end FTQCLean.AharonovBenOr.RecoveryStoredReports
