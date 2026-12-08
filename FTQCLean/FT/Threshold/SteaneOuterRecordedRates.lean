/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterNativeEncoder
import FTQCLean.FT.Threshold.SteaneOuterColumnNoise
import FTQCLean.FT.Threshold.SteaneOuterOccupancy

/-! # Joint rates for the native recorded two-level preparation

Each history uses its original weight while the input-erasure records and
all destructive outcomes are summed. The retained flags distinguish lower
batch rejection from failure of the outer recovery certificate. -/

open Finset Matrix ConcatThreshold Steane713.Syndrome Steane713.Ancilla.Preparation.Nested

open Steane713.Syndrome.HadamardRect Steane713.Syndrome.Extraction

namespace Steane713.Ancilla.Preparation.Outer

def Flags.lower (f : Flags) := f.primary && f.verifier

theorem lower_flag (h : History) : (historyFlags h).lower = true ↔ LowerOK h := by
  simp only [Flags.lower,historyFlags,Bool.and_eq_true,accepted,List.all_eq_true,
    List.mem_finRange,true_implies,LowerOK]
  constructor
  · rintro ⟨x,y⟩ b
    cases b
    · exact x
    · exact y
  · exact fun all => ⟨all false,all true⟩

/-- A surviving lower-accepted transcript with at most one physical fault
passes the upper check. Virtual inner recovery removes its seven actual
syndrome representatives while retaining the native complex amplitude. -/
theorem accepted_native (h : History) (p : Paths h) (e : EncoderPaths h) (a : Axis)
    (c : CheckPath (h.check false) (h.check true)) (r : FinishPath a (h.last false))
    (m : Words) (d : Old × Old → ℂ) {Φ : Finset Address} (ins : Confined h Φ)
    (one : Φ.card ≤ 1) (live : lowerWeight h p * applyFrames (detectorFrame h) zero m ≠ 0)
    (ok : (flags (fun b => reports _ (p b)) m).lower = true) :
    let E := outputFrame h a
    (flags (fun b => reports _ (p b)) m).ok = true ∧
    frameMatrix (recovery fun j => syndromeOf (E j)) *ᵥ nativeFactory h p e a c r m d =
      (d (oldPair h p) * lowerWeight h p * applyFrames (detectorFrame h) zero m *
        ∏ j, Pauli.phaseChar (E j).phase) • target a := by
  have eq := actual_flags h p m live
  rw [eq] at ok ⊢
  obtain ⟨check,res⟩ := good_result h a ins (affected_one h ins one ((lower_flag h).mp ok))
  refine ⟨?_,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨ok,check⟩
  · rw [native_factory,mulVec_smul,recover_frames _ _ res,smul_smul]

noncomputable def outcome (h : History) (e : EncoderPaths h) (a : Axis)
    (c : CheckPath (h.check false) (h.check true)) (r : FinishPath a (h.last false))
    (d : Old × Old → ℂ) (f : Flags → ℝ) : ℝ :=
  ∑ x : Old × Old, ∑ s : LowerRecords, ∑ m,
    PauliHistory.mass (nativeFactory h ((recordEquiv h).symm (x,s)) e a c r m d) *
      f (flags (select s) m)

theorem outcome_eq (h : History) (e : EncoderPaths h) (a : Axis)
    (c : CheckPath (h.check false) (h.check true)) (r : FinishPath a (h.last false))
    (d : Old × Old → ℂ) (f : Flags → ℝ) :
    outcome h e a c r d f = PauliHistory.mass d * f (historyFlags h) :=
  native_distribution h e a c r d f

def Fails (h : History) (a : Axis) (f : Flags) : Prop := f.check ≠ true ∨
  ∃ j, (normal (outputFrame h a j)).val ≠ Pauli.scalar (outputFrame h a j).phase

open Classical in
theorem recorded_bounds {I : Type*} [Fintype I] (h : I → History) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (path : I → Finset Address) (ins : ∀ i, Confined (h i) (path i))
    {p : Address → ℝ} {q : ℝ} (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p)
    (le : ∀ u, p u ≤ q) (a : Axis) (e : ∀ i, EncoderPaths (h i))
    (c : ∀ i, CheckPath ((h i).check false) ((h i).check true))
    (r : ∀ i, FinishPath a ((h i).last false)) (d : Old × Old → ℂ) :
    (∑ i, w i * outcome (h i) (e i) a (c i) (r i) d
      (fun f => if f.lower = true then 0 else 1)) ≤ PauliHistory.mass d * (3374*q) ∧
    (∑ i, w i * outcome (h i) (e i) a (c i) (r i) d
      (fun f => if f.lower = true ∧ Fails (h i) a f then 1 else 0)) ≤
        PauliHistory.mass d * (9568125*q^2) ∧
    (∑ i, w i * outcome (h i) (e i) a (c i) (r i) d
      (fun f => if LowerClean (h i) ∧ Fails (h i) a f then 1 else 0)) ≤
        PauliHistory.mass d * (349461*q^2) := by
  have mass0 : 0 ≤ PauliHistory.mass d := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have scale (P : I → Prop) [DecidablePred P] (k : ℝ) (est : ∑ i with P i, w i ≤ k) :
      (∑ i, w i * (PauliHistory.mass d * (if P i then 1 else 0))) ≤ PauliHistory.mass d*k := by
    simpa [sum_filter,mul_sum,sum_mul,mul_ite,ite_mul,mul_comm (PauliHistory.mass d)] using
      mul_le_mul_of_nonneg_left est mass0
  obtain ⟨low,bad⟩ := failure_bounds h a path w hw ins law le
  have clean := clean_lower_bound h a path w hw ins law le
  simp only [outcome_eq,lower_flag]
  change _ ∧ (∑ i, w i * (PauliHistory.mass d * (if LowerOK (h i) ∧ OuterBad (h i) a
    then 1 else 0))) ≤ _ ∧ (∑ i, w i * (PauliHistory.mass d * (if LowerClean (h i) ∧
      OuterBad (h i) a then 1 else 0))) ≤ _
  exact ⟨by simpa only [ite_not] using scale _ _ low,scale _ _ bad,scale _ _ clean⟩

end Steane713.Ancilla.Preparation.Outer
