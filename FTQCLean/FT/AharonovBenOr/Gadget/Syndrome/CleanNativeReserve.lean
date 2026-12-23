/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanReserveOutput
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RecoveryCosetReserve

/-!
# Physical clean extraction and the two terminal data ports

This follows the actual addressed SUMs and the private report computation.
A clean raw branch supplies the common coset premise for the terminal shift
or swap. A nonzero amplitude, not a bound on the true fault weight, is used
to establish that premise.
-/

namespace FTQCLean.AharonovBenOr.CleanNativeReserve

open Matrix FeedbackGate AddressedFaultSupport
open scoped BigOperators Matrix Kronecker
open CleanRawSyndromeInstrument CleanReserveOutput

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

/-- Two physical words, before any garbage trace. -/
def terminalWords (y : PrivateReports.Basis I p) : W × W :=
  (fun j => y (PrivateReports.recoverySites (j, .data)),
    fun j => y (PrivateReports.recoverySites (j, .replacement)))

/-- Apply the inverse actual SUM circuit to a fixed raw tuple. The
reference may already include arbitrary private spectators. -/
theorem native_raw_amplitude {R : Type} {S : Type*} [Fintype R] [DecidableEq R] [AddCommGroup S]
    (check : W →+ S) (c : ℂ) (visits : List (I × I)) (hn : visits.Nodup)
    (hall : ∀ a, a ∈ visits) (ψ : W × R → ℂ) (r : R) (x : W) (raw : I → W) :
    (((1 : Matrix R R ℂ) ⊗ₖ eval (RepeatedExtraction.addressedExtraction visits)).mulVec
      (fun z =>
        let y := RepeatedExtraction.wordBasis z.2
        (∏ j : I, target check c (y.2 j)) * ψ (y.1, z.1)))
      (r, RepeatedExtraction.wordBasis.symm (x, raw)) =
      rawMultiplier check c raw x * ψ (x, r) :=
  RepeatedExtraction.extraction_raw_branch (R := R) visits hn hall
    (fun z => (∏ j : I, target check c (z.2.2 j)) * ψ (z.2.1, z.1)) r x raw

/-- At each private lane the scheduled terminal circuit performs the
same shift or exchange. On rejection the discarded block holds the old
data, rather than a reset copy of the reserve. -/
theorem native_common_wireAction (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order) (x b : W)
    (raw : I → W) (hraw : ∀ j, raw j - x ∈ C) :
    terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw))) =
      wireAction (decide (q < hammingNorm (correctionLeader C x)))
        (correctionLeader C x) (x, b) := by
  let input := RepeatedExtraction.wordBasis.symm (x, raw)
  let coord := RepeatedExtraction.coordinateInputs C q input b
  let l := correctionLeader C x
  have terminal := PrivateReports.reportAndUse_terminal C q order hn hall input b
  have lane (j : I) (a : CoordinateRecovery.Port) :
      schedulePerm (PrivateReports.reportAndUse C q order)
          (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, a)) =
        schedulePerm (CoordinateRecovery.laneSchedule j) coord (j, a) := by
    have h := congrFun terminal (j, a)
    change _ = schedulePerm (CoordinateRecovery.recoverySchedule order) coord (j, a) at h
    rw [CoordinateRecovery.recoverySchedule_apply order hn j (hall j)] at h
    exact h
  have heq (j : I) : correctionLeader C (raw j) = l :=
    RecoveryCosetReserve.leader_eq_of_sub_mem C (hraw j)
  have hw (j : I) : coord (j, .work) = 0 := rfl
  change _ = wireAction (decide (q < hammingNorm l)) l (x, b)
  by_cases h : q < hammingNorm l
  · have hr (j : I) : coord (j, .reject) = 1 := by
      change (if q < hammingNorm (correctionLeader C (raw j)) then 1 else 0) = 1
      rw [heq j, ite_eq_left h]
    rw [decide_eq_true h, wireAction_reject]
    apply Prod.ext
    · funext j
      change schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, .data)) = b j
      rw [lane, CoordinateRecovery.laneSchedule_reject j coord (hr j) (hw j),
        Function.update_of_ne (by simp : ((j, .data) : CoordinateRecovery.Site I) ≠
          (j, .replacement)),
        Function.update_self]
      rfl
    · funext j
      change schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, b), raw))
          (PrivateReports.recoverySites (j, .replacement)) = x j
      rw [lane, CoordinateRecovery.laneSchedule_reject j coord (hr j) (hw j), Function.update_self]
      rfl
  · have hr (j : I) : coord (j, .reject) = 0 := by
      change (if q < hammingNorm (correctionLeader C (raw j)) then 1 else 0) = 0
      rw [heq j, ite_eq_right h]
    rw [decide_eq_false h, wireAction_accept]
    apply Prod.ext
    · funext j
      change schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, b), raw))
          (PrivateReports.recoverySites (j, .data)) = (x - l) j
      rw [lane, CoordinateRecovery.laneSchedule_accept j coord (hr j) (hw j), Function.update_self]
      change x j + -correctionLeader C (raw j) j = x j - l j
      rw [heq j, sub_eq_add_neg]
    · funext j
      change schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, b), raw))
          (PrivateReports.recoverySites (j, .replacement)) = b j
      rw [lane, CoordinateRecovery.laneSchedule_accept j coord (hr j) (hw j),
        Function.update_of_ne (by simp : ((j, .replacement) : CoordinateRecovery.Site I) ≠
          (j, .data))]
      rfl

/-- On the nonzero support of a fixed clean raw branch, the same observed
report determines both terminal words, including under rejection. -/
theorem native_raw_wireAction {S : Type*} [AddCommGroup S] (check : W →+ S)
    (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (raw : I → W) (j : I) (x b : W)
    (hx : rawMultiplier check c raw x ≠ 0) :
    terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw))) =
      wireAction (decide (q < hammingNorm (correctionLeader C (raw j))))
        (correctionLeader C (raw j)) (x, b) := by
  have hraw (k : I) : raw k - x ∈ C :=
    (hker _).mp (common_coset_of_ne_zero check hx k)
  rw [RecoveryCosetReserve.leader_eq_of_sub_mem C (hraw j)]
  exact native_common_wireAction C q order hn hall x b raw hraw

/-- The actual kept basis word is coded on every nonzero clean branch.
This does not require the accepted word to equal the original logical input. -/
theorem native_raw_kept_mem {S : Type*} [AddCommGroup S] (check : W →+ S)
    (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (raw : I → W) (j : I) (x b : W)
    (hx : rawMultiplier check c raw x ≠ 0) (hb : b ∈ C) :
    (terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw)))).1 ∈ C := by
  rw [native_raw_wireAction check C hker q order hn hall c raw j x b hx]
  by_cases h : q < hammingNorm (correctionLeader C (raw j))
  · rwa [decide_eq_true h, wireAction_reject]
  · rw [decide_eq_false h, wireAction_accept]
    exact RecoveryCosetReserve.residual_mem C ((hker _).mp (common_coset_of_ne_zero check hx j))

end FTQCLean.AharonovBenOr.CleanNativeReserve
