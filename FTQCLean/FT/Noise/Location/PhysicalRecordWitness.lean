/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.HermitianRecordChronology
import FTQCLean.FT.Noise.Location.FlaggedWaitDeviation
import FTQCLean.FT.Noise.Location.KrausRecordDeviation

/-!
# Physical columns in the signed witness estimate

One chronological location can have a different register size and raw
outcome type than the next one. This adapter does not prove that the
chosen witnesses suffice for correctness of a particular circuit.
-/

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.HermitianRecordChronology

open RecordChronology SignedExpansion

variable {n : ℕ} {Record : ℕ → Type} {d : ℕ → ℕ}
  [∀ k, Fintype (Record k)] [∀ k, DecidableEq (Record k)]
  {Raw : Fin n → Type} [∀ i, Fintype (Raw i)]

/-- Physical Kraus operators at each chronological location, selected
by that location's actual input record. -/
abbrev PhysicalSchedule (Raw : Fin n → Type) (Record : ℕ → Type) (d : ℕ → ℕ) :=
  ∀ i : Fin n, Record i.val → Raw i → Matrix (Fin (d (i.val + 1))) (Fin (d i.val)) ℂ

/-- The state at one cut keeps its physical register, which can include
an untouched reference, and its entire available classical record. -/
abbrev RecordedState (Record : ℕ → Type) (d : ℕ → ℕ) (k : ℕ) :=
  Record k → Hermitian (d k)

/-- All record blocks at this cut contribute to the trace norm sum. -/
noncomputable def cutGauge (Record : ℕ → Type) [∀ k, Fintype (Record k)]
    (d : ℕ → ℕ) (k : ℕ) : Gauge (RecordedState Record d k) :=
  Gauge.record (fun _ => traceGauge (d k))

variable (route : ∀ i : Fin n, Record i.val → Raw i → Record (i.val + 1))

/-- The physical evaluation map at a scheduled occurrence. -/
noncomputable def scheduledStep (K : PhysicalSchedule Raw Record d) (i : Fin n) :
    Slot (RecordedState Record d) i :=
  routedStep (K i) (route i)

/-- Whole matched label column budget, imposed before any grouping in
the output record. Its input is an arbitrary Hermitian operator. -/
def RawBudget (A B : PhysicalSchedule Raw Record d) (ε : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (h : Record i.val) (X : Hermitian (d i.val)),
    ∑ o, (traceGauge (d (i.val + 1))).size (sandwich (A i h o) X - sandwich (B i h o) X) ≤
      ε i * (traceGauge (d i.val)).size X

omit [∀ k, Fintype (Record k)] [∀ k, DecidableEq (Record k)] in
/-- Complete matched families can instead discharge the column budget
by a physical Kraus-difference Gram estimate. This is an amplitude
bound, distinct from the direct probability bound for flagged waits. -/
theorem rawBudget_of_gram (A B : PhysicalSchedule Raw Record d) (δ : Fin n → ℝ)
    (hδ : ∀ i, 0 ≤ δ i)
    (hA : ∀ i h, ∑ o, (A i h o)ᴴ * A i h o = 1)
    (hB : ∀ i h, ∑ o, (B i h o)ᴴ * B i h o = 1)
    (hGram : ∀ i h, ∑ o, (A i h o - B i h o)ᴴ * (A i h o - B i h o) ≤
      ((δ i ^ 2 : ℝ) : ℂ) • 1) :
    RawBudget A B (fun i => 2 * δ i) := by
  intro i h X
  exact KrausRecordTraceNorm.sum_outcome_traceNorm_deviation_le (A i h) (B i h)
    (hA i h) (hB i h) (hδ i) (hGram i h) X.val
    (isSelfAdjoint_iff.mp (selfAdjoint.isSelfAdjoint (x := X)))

/-- For a fixed decoder, convert witness-free correctness and physical
column budgets to a signed trace-norm error estimate on decoded outputs.
The same input and decoder are used for each hybrid. -/
theorem signed_routed_decoded_le {Out : Type} [AddCommGroup Out] [Module ℝ Out]
    (gOut : Gauge Out) (x : RecordedState Record d 0)
    (decode : RecordedState Record d n →ₗ[ℝ] Out)
    (actual ideal : PhysicalSchedule Raw Record d) (ε : Fin n → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (hA : ∀ i h, ∑ o, (actual i h o)ᴴ * actual i h o = 1)
    (hDev : RawBudget actual ideal ε)
    (ws : List (Finset (Fin n))) (h0 : ∅ ∉ ws)
    (hgood : ∀ F ∈ witnessFree ws, decode (eval (RecordedState Record d) n x
        (F.piecewise (scheduledStep route actual) (scheduledStep route ideal))) =
      decode (eval (RecordedState Record d) n x (scheduledStep route ideal)))
    (hDecode : ∀ y, gOut.size (decode y) ≤ (cutGauge Record d n).size y) :
    gOut.size (decode (eval (RecordedState Record d) n x (scheduledStep route actual)) -
        decode (eval (RecordedState Record d) n x (scheduledStep route ideal))) ≤
      (∑ S : Finset (Fin n), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i) *
        (cutGauge Record d 0).size x := by
  exact decoded_le (cutGauge Record d) gOut x decode _ _ ε hε
    (fun i y => routedStep_le (actual i) (route i) (hA i) y)
    (fun i y => routedStep_sub_le (actual i) (ideal i) (route i) (ε i) (hDev i) y)
    ws h0 hgood hDecode

section Wait

open FlaggedWaitDeviation

variable {m : ℕ} {O : Type} [Fintype O]

/-- At a flagged wait, the absence of a jump is the actual square-root
no-jump operation, not a second or independently sampled occurrence. -/
noncomputable def waitActual (L : O → Matrix (Fin m) (Fin m) ℂ) :
    Option O → Matrix (Fin m) (Fin m) ℂ
  | none => mainWait L
  | some o => L o

/-- The ideal same-label comparator has no jump. -/
def waitIdeal : Option O → Matrix (Fin m) (Fin m) ℂ
  | none => 1
  | some _ => 0

/-- The physical family is complete at the occurrence, whether the
jump record is kept or later hidden by a routing map. -/
theorem waitActual_complete (L : O → Matrix (Fin m) (Fin m) ℂ)
    (hL : ∑ o, (L o)ᴴ * L o ≤ 1) :
    ∑ o, (waitActual L o)ᴴ * waitActual L o = 1 := by
  rw [Fintype.sum_option]
  change (mainWait L)ᴴ * mainWait L + (∑ o, (L o)ᴴ * L o) = _
  have hK := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - ∑ o, (L o)ᴴ * L o))
  rw [show (mainWait L)ᴴ = mainWait L from hK.isHermitian.eq]
  rw [mainWait, CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hL), sub_add_cancel]

/-- Option labels line up with the ideal no-jump slot and carry the
sharp linear probability budget, rather than a square-root bound. -/
theorem waitRawBudget_le (L : O → Matrix (Fin m) (Fin m) ℂ)
    {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hL : ∑ o, (L o)ᴴ * L o ≤ p • 1)
    (X : Hermitian m) :
    ∑ o, (traceGauge m).size (sandwich (waitActual L o) X -
      sandwich (waitIdeal o) X) ≤ 2 * p * (traceGauge m).size X := by
  rw [Fintype.sum_option]
  change traceNorm
      (mainWait L * X.val * (mainWait L)ᴴ - 1 * X.val * (1 : Matrix _ _ ℂ)ᴴ) +
    (∑ o, traceNorm (L o * X.val * (L o)ᴴ - 0 * X.val * (0 : Matrix _ _ ℂ)ᴴ)) ≤ _
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, sub_zero]
  have hneg (Y : Matrix (Fin m) (Fin m) ℂ) : traceNorm (-Y) = traceNorm Y := by
    rw [← neg_one_smul ℂ Y, traceNorm_smul]
    simp
  rw [← neg_sub X.val, hneg]
  exact mainWait_hermitian_bound L h₀ h₁ hL X.val
    (isSelfAdjoint_iff.mp (selfAdjoint.isSelfAdjoint (x := X)))

variable {R : Type} [Finite R] [DecidableEq R] {u : ℕ}

open KrausRecordTraceNorm

omit [Finite R] in
private theorem referenced_zero (e : Fin u ≃ R × Fin m) :
    referenced e e (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
  ext i j
  simp [referenced_apply]

private theorem traceNorm_sub_comm (X Y : Matrix (Fin u) (Fin u) ℂ) :
    traceNorm (X - Y) = traceNorm (Y - X) := by
  rw [← neg_sub Y X, ← neg_one_smul ℂ, traceNorm_smul]
  simp

/-- Check the jump budget on the small physical subsystem. The raw
outcomes of the same actuator, including no jump, can then be used on
the actual register with arbitrary spectators and external reference. -/
theorem referencedWaitRawBudget_le (e : Fin u ≃ R × Fin m)
    (L : O → Matrix (Fin m) (Fin m) ℂ)
    {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hL : ∑ o, (L o)ᴴ * L o ≤ p • 1)
    (X : Hermitian u) :
    ∑ o, (traceGauge u).size (sandwich (referenced e e (waitActual L o)) X -
      sandwich (referenced e e (waitIdeal o)) X) ≤ 2 * p * (traceGauge u).size X := by
  rw [Fintype.sum_option]
  change traceNorm (referenced e e (mainWait L) * X.val * (referenced e e (mainWait L))ᴴ -
      referenced e e 1 * X.val * (referenced e e 1)ᴴ) +
    (∑ o, traceNorm (referenced e e (L o) * X.val * (referenced e e (L o))ᴴ -
      referenced e e 0 * X.val * (referenced e e 0)ᴴ)) ≤ _
  simp only [referenced_one, referenced_zero, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, sub_zero]
  rw [traceNorm_sub_comm _ X.val]
  exact referenced_wait_hermitian_bound e L h₀ h₁ hL X.val
    (isSelfAdjoint_iff.mp (selfAdjoint.isSelfAdjoint (x := X)))

end Wait

end FTQCLean.HermitianRecordChronology
