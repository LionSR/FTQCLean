/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CompiledRecoveryAttachment

/-!
# A single fault in supplied-resource compiled correction

The fault is in either of the two native halves. The other half
is the clean compiled circuit. In particular, the first half is
not replaced by an ideal syndrome oracle when the second half fails.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.CompiledRecoveryAttachment

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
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

end FTQCLean.AharonovBenOr.CompiledRecoveryAttachment
