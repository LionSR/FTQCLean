/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.StitchedRecoveryLocations
import FTQCLean.Circuit.AddressedIdle
import FTQCLean.Circuit.MatrixIsometry

/-!
# Internal physical waits in the private-report and terminal-use schedule

An idle is charged at the original tick, not at a relocated active gate.
The exact suffix conjugates a one-wire fault inside its original lane.
-/

open Matrix
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryInternalTailWait

open AddressedFaultSupport (Gate eval eval_append eval_unitary eval_conj_mem_forward
  forward_subset_of_closed)
open RecoveryFaultLocations RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault
open QuantumCircuit
open FTQCLean.CircuitGram

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "S" => PrivateReports.Site I p
local notation "X" => (fun _ : S => ZMod p)

/-- A named idle of the compiled fixed-live tail, including its original
hardware site and chronological active-gate occurrence. -/
noncomputable abbrev Slot (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) :=
  AddressedIdle.Slot (Finset.univ : Finset S) id (tailGates C q order)

/-- Chronological gates strictly after the selected tick. -/
noncomputable def suffix {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) : List (Gate X) :=
  (tailGates C q order).drop (j.tick.val + 1)

/-- Output representative of the original physical wait. It retains
each environment index as a separate Kraus operator. -/
noncomputable def transported {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (E : Matrix Out Out ℂ) : Matrix Out Out ℂ :=
  eval (suffix j) * E * (eval (suffix j))ᴴ

/-- All gates encountered in the suffix are either within the original
lane or disjoint from it, even when they act on the earlier raw bank. -/
theorem suffix_lane_closed {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (g : Gate X) (hg : g ∈ suffix j) :
    Disjoint (PrivateReports.laneSites (p := p) j.wire.1) g.ports ∨
      g.ports ⊆ PrivateReports.laneSites j.wire.1 := by
  have hm : g ∈ tailGates C q order := List.mem_of_mem_drop hg
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, _, hi⟩ := PrivateReports.reportAndUse_lane C q order hu
  by_cases h : i = j.wire.1
  · exact Or.inr (h ▸ hi)
  · apply Or.inl
    apply Finset.disjoint_left.mpr
    intro w hw hwi
    exact h (((PrivateReports.mem_laneSites i w).mp (hi hwi)).symm.trans
      ((PrivateReports.mem_laneSites j.wire.1 w).mp hw))

/-- The fault never reaches another coordinate's lane; the bound is on
the actual original wire, not on a lane chosen after selecting a report. -/
theorem transported_supported {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) {E : Matrix Out Out ℂ}
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) :
    transported j E ∈ ManyBody.supportedOperators X (PrivateReports.laneSites j.wire.1) := by
  have hi : {j.wire} ⊆ PrivateReports.laneSites j.wire.1 :=
    Finset.singleton_subset_iff.mpr ((PrivateReports.mem_laneSites j.wire.1 j.wire).mpr rfl)
  exact ManyBody.supportedOperators_mono
    (forward_subset_of_closed (suffix j) hi (suffix_lane_closed j))
    (eval_conj_mem_forward (suffix j) hE)

/-- The original interleaved clock amplitude equals the unmodified
compiled tail followed by the transported Kraus column. -/
theorem run_eq_transport {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (E : Matrix Out Out ℂ) :
    j.run E = transported j E * eval (tailGates C q order) := by
  let gs := tailGates C q order
  let before := gs.take (j.tick.val + 1)
  let after := suffix j
  have hsplit : before ++ after = gs := List.take_append_drop _ _
  have hu : (eval after)ᴴ * eval after = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (eval_unitary after)
  have he : j.run E = eval after * E * eval before := by
    simpa only [List.map_id, after, before, gs, suffix] using j.run_eq E
  rw [he]
  change eval after * E * eval before = transported j E * eval gs
  rw [← hsplit, eval_append]
  change eval after * E * eval before =
    eval after * E * (eval after)ᴴ * (eval after * eval before)
  symm
  calc
    _ = eval after * E * ((eval after)ᴴ * eval after) * eval before := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu, Matrix.mul_one]

/-- At fixed incoming error within the ordinary radius, every actual
raw branch has a one-site Weyl error on the original lane. The fault
may change the raw word, and no selected branch is normalized. -/
theorem recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (e b : W)
    (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (j : Slot C q s.order)
    (E : Matrix Out Out ℂ) (hE : E ∈ ManyBody.supportedOperators X {j.wire})
    (raw : Raw I p) :
    selectRaw raw (runTail C s.visits e b ψ (j.run E)) ∈
      laneWeylSpan j.wire.1 (extendCode C ψ) := by
  apply selectRaw_laneWeylSpan _ _ raw
  rw [run_eq_transport, runTail_mul, runTail_ideal C q s.visits s.visits_nodup s.all_visits
    s.order s.order_nodup s.all_lanes e b he hd ψ]
  exact outputAction_mem_laneWeylSpan j.wire.1 (transported j E) (transported_supported j hE) _ _

/-- The same original tick in the rotated middle stage has a
one-site residual after inverse Fourier, not a phase fault on every wire. -/
theorem phaseRecovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (z b : W)
    (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 →
      y.2 ∈ C)
    (j : Slot C q s.order)
    (E : Matrix Out Out ℂ) (hE : E ∈ ManyBody.supportedOperators X {j.wire})
    (raw : Raw I p) :
    let ψ' : R × C → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψ (y.1, y.2.val)
    selectRaw raw (onData (weightedFourierCircuit p c).adjoint.op
      (runTail C s.visits (weightedFourierPhaseShift p c z) b ψ' (j.run E))) ∈
      laneWeylSpan j.wire.1 ψ := by
  intro ψ'
  have he : hammingNorm (weightedFourierPhaseShift p c z) = hammingNorm z :=
    hammingNorm_weightedFourierPhaseShift c z
  have hd' : ((2 * hammingNorm (weightedFourierPhaseShift p c z) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set W) := by
    rwa [he]
  have h := recovered C q s (weightedFourierPhaseShift p c z) b
    (he.trans_le hz) hd' ψ' j E hE raw
  have hcode : extendCode C ψ' = wordAction (weightedFourierCircuit p c).op ψ :=
    extendCode_restrict C _ hψ
  rw [hcode] at h
  rw [selectRaw_onData]
  exact inverseFourier_laneWeylSpan c j.wire.1 ψ _ h

/-- Suffix transport is valid for a complete quantum channel, with
no splitting, merging, or classical relabeling of hidden Kraus indices. -/
noncomputable def transportedFamily {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (K : KrausFamily Out Out) : KrausFamily Out Out :=
  ⟨K.Index, fun i => transported j (K.op i)⟩

/-- Unitary conjugation of the exact physical wait alternatives
preserves the trace-preservation equation, without changing their support
claim or asserting a selected raw branch is a channel. -/
theorem transportedFamily_isTP {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (K : KrausFamily Out Out) (hK : K.IsTP) :
    (transportedFamily j K).IsTP := by
  let U := eval (suffix j)
  have hleft : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary (suffix j))
  have hright : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (eval_unitary (suffix j))
  rw [KrausFamily.isTP_iff_effect_eq_one]
  calc
    (transportedFamily j K).effect = U * K.effect * Uᴴ := by
      simp only [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      change (U * K.op i * Uᴴ)ᴴ * (U * K.op i * Uᴴ) = U * ((K.op i)ᴴ * K.op i) * Uᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc
        _ = U * (K.op i)ᴴ * (Uᴴ * U) * K.op i * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hleft, Matrix.mul_one, Matrix.mul_assoc U]
    _ = _ := by rw [KrausFamily.isTP_iff_effect_eq_one.mp hK, Matrix.mul_one, hright]

/-- Feed the complete supplied-target circuit on arbitrary data
amplitudes, not only an individually chosen Pauli term on a code ket. -/
theorem runInput_eq {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    (s : Schedule I) (b : W) (j : Slot C q s.order)
    (E : Matrix Out Out ℂ) (ψ : R × W → ℂ) :
    runInputWithTail C s.visits b (j.run E) ψ =
      outputAction (transported j E) (runInput C q s.visits s.order b ψ) := by
  rw [run_eq_transport, runInputWithTail_mul]
  rfl

/-- A radius-correctable incoming dit shift is removed and the incoming
phase remains, even with an internal idle fault. The new residual is
localized relative to that phased state, not relative to the original
logical data with its incoming phase erased. -/
theorem mixedWeyl_recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (e z b : W)
    (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C)
    (j : Slot C q s.order) (E : Matrix Out Out ℂ)
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) (raw : Raw I p) :
    selectRaw raw (runInputWithTail C s.visits b (j.run E) (dataWeyl e z ψ)) ∈
      laneWeylSpan j.wire.1 (dataWeyl 0 z ψ) := by
  apply selectRaw_laneWeylSpan _ _ raw
  rw [runInput_eq, runInput_dataWeyl C q s.visits s.visits_nodup s.all_visits
    s.order s.order_nodup s.all_lanes e z b he hd ψ hψ]
  exact outputAction_mem_laneWeylSpan j.wire.1 (transported j E) (transported_supported j hE) _ _

/-- Pair the genuinely internal noisy dit stage with a fixed fresh
ideal phase readout. One extra phase coordinate is reserved; the earlier
raw record and workspace remain in the output, not resampled. -/
theorem beforeIdealPhase {R : Type} (C D : LinearCode (ZMod p) I) (q qZ : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (e z b : W)
    (he : hammingNorm e ≤ q) (hz : hammingNorm z + 1 ≤ qZ)
    (heDist : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hzDist : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C)
    (hFourier : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ D)
    (j : Slot C q s.order) (E : Matrix Out Out ℂ)
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) (raw : Raw I p) (rawZ : W) :
    liftDataBranch (idealPhaseBranch c D rawZ)
      (selectRaw raw (runInputWithTail C s.visits b (j.run E) (dataWeyl e z ψ))) ∈
        laneWeylSpan j.wire.1 ψ :=
  idealPhase_laneWeylSpan c D qZ z rawZ j.wire.1 ψ hz hzDist hFourier _
    (mixedWeyl_recovered C q s e z b he heDist ψ hψ j E hE raw)

/-- Pair a fixed ideal dit readout with the physical internal wait of
the rotated middle stage. The first outcome's amplitude is retained;
the residual bound is for the actual second report and original lane. -/
theorem afterIdealDit {R : Type} (C D : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (e z b rawX : W)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hz : hammingNorm z ≤ q)
    (hzDist : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C)
    (hFourier : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ D)
    (j : Slot D q s.order) (E : Matrix Out Out ℂ)
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) (rawZ : Raw I p) :
    let ψX := syndromeTarget C.toAddSubgroup (rawX - e) • ψ
    let ψ' : R × D → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψX (y.1, y.2.val)
    idealDitBranch C rawX (dataWeyl e z ψ) = dataWeyl 0 z ψX ∧
      selectRaw rawZ (onData (weightedFourierCircuit p c).adjoint.op
        (runTail D s.visits (weightedFourierPhaseShift p c z) b ψ' (j.run E))) ∈
          laneWeylSpan j.wire.1 ψX := by
  intro ψX ψ'
  constructor
  · rw [idealDitBranch_dataWeyl C rawX e z ψ hψ he, ← phase_dataWeyl, ← phase_dataWeyl, map_smul]
  · apply phaseRecovered D q s c z b hz hzDist ψX _ j E hE rawZ
    intro y hy
    apply hFourier y
    intro h
    apply hy
    change wordAction (weightedFourierCircuit p c).op
      (syndromeTarget C.toAddSubgroup (rawX - e) • ψ) y = 0
    rw [map_smul, Pi.smul_apply, h, smul_zero]

end FTQCLean.AharonovBenOr.RecoveryInternalTailWait
