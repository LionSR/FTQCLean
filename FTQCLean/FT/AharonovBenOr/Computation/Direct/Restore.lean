/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Programs

/-!
# The recovery without faults

Without faults the recovery with doubled syndromes corrects every error on one site of an encoded
word, up to a scalar that depends on the measured records.

A run without faults is the case of budget zero in the calculus of `Moves`: the exceptional set is
empty, and a source has to be known only up to a scalar.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X : Type} [Fintype I] [DecidableEq I]

local notation "κ" => ZMod p
local notation "Wd" => (I → ZMod p)
local notation "G₁" => polynomialAlphabet p
local notation "∅ₚ" => vacuum p

/-- A program known up to a scalar without faults is a source of budget zero. -/
theorem source_of_line [Fintype X] [DecidableEq X] {L : Layout (fieldPorts p) X}
    {P : Program G₁ ∅ₚ (L.many I)} {V : Matrix (I → X) Unit ℂ} (h : P.Line V) :
    Source P V 0 := by
  intro n A hn ha
  obtain rfl := Nat.eq_zero_of_le_zero hn
  obtain ⟨z, rfl⟩ := h A ha
  exact ⟨∅, by simp, Submodule.smul_mem _ _ (window_unit _ _)⟩

variable (C : LinearCode (ZMod p) I)

/-- The amplitudes of the data and of two records, after the data have been added to two uniform
words of the code. -/
theorem double_entry (U : Matrix Wd J ℂ) (r : I → κ × κ) (x : Wd) (j : J) :
    rows (couple (sumTwo p) (besideFresh U
        (zipped (uniformColumn C) (uniformColumn C)))) r x j =
      U x j * (syndromeTarget C.toAddSubgroup ((fun i => (r i).1) - x) *
        syndromeTarget C.toAddSubgroup ((fun i => (r i).2) - x)) := by
  rw [rows, Matrix.submatrix_apply, couple, perm_pull]
  rfl

variable {C} {U : Matrix (I → ZMod p) J ℂ} {e : I → ZMod p}

/-- Each pair of records that can occur has the syndrome of the error twice, and the decision
removes the error. -/
theorem double_effective (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (I → ZMod p)))
    (hu : SupportedRows C U) (he : hammingNorm e ≤ 1) :
    Effective (doubleDecision C) 0 (couple (sumTwo p) (besideFresh (translated e U)
      (zipped (uniformColumn C) (uniformColumn C)))) U := by
  classical
  intro s hs r
  obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  set a : Wd := fun i => (r i).1 with ha
  set b : Wd := fun i => (r i).2 with hb
  have hs {x : Wd} (hx : x - e ∈ C) {t : Wd} : t - x ∈ C.toAddSubgroup ↔ t - e ∈ C := by
    rw [show t - e = (t - x) + (x - e) by abel]
    exact (C.add_mem_iff_left hx).symm
  by_cases h : a - e ∈ C ∧ b - e ∈ C
  · refine .inr ⟨reliable_empty _ _, ?_⟩
    have hl : correctionLeader C a = e := by
      simpa using correction_agrees (a := 1) (b := 0) hd (s := ∅) le_rfl he h.1
        (show Agrees ∅ a a from fun _ _ => rfl)
    have hc : a - b ∈ C := by simpa using C.sub_mem h.1 h.2
    suffices decided (doubleDecision C) r * rows (couple (sumTwo p) (besideFresh (translated e U)
        (zipped (uniformColumn C) (uniformColumn C)))) r =
        (syndromeAmplitude C.toAddSubgroup * syndromeAmplitude C.toAddSubgroup) • U by
      rw [this]
      exact Submodule.smul_mem _ _ (window_unit _ _)
    ext x j
    have hx : (fun i => (doubleDecision C i r).symm (x i)) = x + e := by
      funext i
      rw [doubleDecision, ite_eq_left hc, ← ha, hl]
      exact (Equiv.addRight _).symm_apply_eq.mpr (add_neg_cancel_right _ _).symm
    rw [decided, perm_pull, hx, double_entry, translated, Matrix.of_apply, add_sub_cancel_right,
      Matrix.smul_apply, smul_eq_mul, mul_comm]
    by_cases hm : x ∈ C
    · have hm' : x + e - e ∈ C := by simpa using hm
      rw [syndromeTarget, syndromeTarget, ite_eq_left ((hs hm').mpr h.1),
        ite_eq_left ((hs hm').mpr h.2)]
    rw [hu _ hm, mul_zero, mul_zero]
  left
  ext x j
  rw [double_entry, translated, Matrix.of_apply]
  by_cases hx : x - e ∈ C
  · rw [syndromeTarget, syndromeTarget]
    rcases not_and_or.mp h with h | h
    · rw [ite_eq_right (mt (hs hx).mp h), zero_mul, mul_zero]
      rfl
    · rw [ite_eq_right (c := b - x ∈ C.toAddSubgroup) (mt (hs hx).mp h), mul_zero, mul_zero]
      rfl
  rw [hu _ hx, zero_mul]
  rfl

variable [Nonempty I] {P : Program (polynomialAlphabet p) (vacuum p) ((duo p).many I)}

/-- `double_restores` in the form that composes with other programs. -/
theorem double_moves (hP : P.Line (zipped (uniformColumn C) (uniformColumn C)))
    (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (I → ZMod p)))
    (hu : SupportedRows C U) (he : hammingNorm e ≤ 1) :
    Moves (doublePass C P) 0 (translated e U) U :=
  interact_moves (cell p) (duo p) (doubleDecision C) (source_of_line hP) (sumTwo p)
    (double_effective hd hu he)

/-- Without faults a pass removes a shift of weight at most one from words of the code, if the
distance of the code is at least three. -/
theorem double_restores (hP : P.Line (zipped (uniformColumn C) (uniformColumn C)))
    (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (I → ZMod p)))
    {U : Matrix (I → ZMod p) J ℂ} (hu : SupportedRows C U) {e : I → ZMod p}
    (he : hammingNorm e ≤ 1) {A} (ha : (doublePass C P).act 0 A) :
    ∃ z : ℂ, A * translated e U = z • U :=
  Moves.line (double_moves hP hd hu he) ha

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (f : PolynomialFrame I p)

local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)
local notation "Rot" => weightedFourierCircuit p f.weights

/-- Without faults the recovery removes a shift and a phase error of weight at most one. -/
theorem refresh_moves (hd : 2 ≤ f.degree) (hl : f.lowSource.Line (uniformColumn Low))
    (hh : f.highSource.Line (uniformColumn High)) {e z : I → ZMod p}
    (he : hammingNorm e ≤ 1) (hz : hammingNorm z ≤ 1) :
    Moves f.refresh 0 (f.disturbed e z) f.encodeWord := by
  obtain ⟨dl, dh⟩ := NativeFlaggedSUM.FeedbackPlan.polynomial_twoSUM_distances
    f.points f.inj f.degree f.length
  have h₂ : Moves (spin f.weights) 0 (syndromePhaseError p z * f.encodeWord)
      (translated (weightedFourierPhaseShift p f.weights z) ((Rot).op * f.encodeWord)) := by
    rw [← f.phase_translated]
    exact spin_moves _ _
  have h₄ : Moves (spin fun i => -f.weights i) 0 ((Rot).op * f.encodeWord) f.encodeWord := by
    have h : (Rot).opᴴ * (Rot).op = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p f.weights).op_mem_unitaryGroup
    have eq : (Rot).opᴴ * ((Rot).op * f.encodeWord) = f.encodeWord := by
      rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    conv_rhs => rw [← eq]
    exact unspin_moves _ _
  rw [disturbed_translated]
  exact Moves.seq (Moves.seq (Moves.seq
    (double_moves (pair_line rfl hl hl) (dl ▸ by exact_mod_cast (by omega))
      (f.supported_dit z) he) h₂)
    (double_moves (pair_line rfl hh hh) (dh ▸ by exact_mod_cast (by omega)) f.supported_phase
      ((hammingNorm_weightedFourierPhaseShift _ _).trans_le hz))) h₄

/-- Without faults the recovery takes a block with errors on at most one site to the encoded word,
up to a scalar. -/
theorem refresh_restores (hd : 2 ≤ f.degree) (hl : f.lowSource.Line (uniformColumn Low))
    (hh : f.highSource.Line (uniformColumn High)) {A} (ha : f.refresh.act 0 A) {R}
    (hr : R ∈ f.sector 1) : ∃ z : ℂ, A * R = z • f.encodeWord := by
  refine Submodule.span_induction (p := fun T _ => ∃ z : ℂ, A * T = z • f.encodeWord)
    ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨s, e, z, hs, he, hz, rfl⟩
    exact Moves.line (f.refresh_moves hd hl hh ((card_le_card he).trans hs)
      ((card_le_card hz).trans hs)) ha
  · exact ⟨0, by rw [Matrix.mul_zero, zero_smul]⟩
  · rintro U V _ _ ⟨a, hu⟩ ⟨b, hv⟩
    exact ⟨a + b, by rw [Matrix.mul_add, hu, hv, add_smul]⟩
  · rintro c U _ ⟨a, hu⟩
    exact ⟨c * a, by rw [Matrix.mul_smul, hu, smul_smul]⟩

/-- Without faults the recovery preserves the encoded word, up to a scalar. -/
theorem refresh_fixes (hd : 2 ≤ f.degree) (hl : f.lowSource.Line (uniformColumn Low))
    (hh : f.highSource.Line (uniformColumn High)) {A} (ha : f.refresh.act 0 A) :
    ∃ z : ℂ, A * f.encodeWord = z • f.encodeWord :=
  f.refresh_restores hd hl hh ha (f.encoder_mem 1)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
