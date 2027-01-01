/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.PhysicalRecordWitness

/-!
# Matched physical gates with flagged weak noise

First apply the same ideal isometry on both sides, then apply a single
physical square-root instrument on its output ports on the actual side.
The raw alphabet includes a reserved no-jump label. The budget applies
before record routing and with arbitrary untouched reference systems.
-/

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder MatrixOrder Kronecker

namespace FTQCLean.HermitianRecordChronology

open KrausRecordTraceNorm

variable {a b : ℕ} {O : Type} [Fintype O]

/-- The jump record is at this occurrence, not at a separately sampled wait. -/
noncomputable def gateActual (U : Matrix (Fin b) (Fin a) ℂ)
    (L : O → Matrix (Fin b) (Fin b) ℂ) (o : Option O) :
    Matrix (Fin b) (Fin a) ℂ :=
  waitActual L o * U

/-- Match the ideal gate to the no-jump label without adding a second operation. -/
def gateIdeal (U : Matrix (Fin b) (Fin a) ℂ) (o : Option O) :
    Matrix (Fin b) (Fin a) ℂ :=
  waitIdeal o * U

private theorem postcompose_complete {J : Type} [Fintype J]
    (K : J → Matrix (Fin b) (Fin b) ℂ) (U : Matrix (Fin b) (Fin a) ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1) (hU : Uᴴ * U = 1) :
    ∑ j, (K j * U)ᴴ * (K j * U) = 1 := by
  calc
    _ = Uᴴ * (∑ j, (K j)ᴴ * K j) * U := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply sum_congr rfl
      intro j _
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hK, Matrix.mul_one, hU]

theorem gateActual_complete (U : Matrix (Fin b) (Fin a) ℂ)
    (L : O → Matrix (Fin b) (Fin b) ℂ) (hU : Uᴴ * U = 1)
    (hL : ∑ o, (L o)ᴴ * L o ≤ 1) :
    ∑ o, (gateActual U L o)ᴴ * gateActual U L o = 1 :=
  postcompose_complete (waitActual L) U (waitActual_complete L hL) hU

theorem gateIdeal_complete (U : Matrix (Fin b) (Fin a) ℂ) (hU : Uᴴ * U = 1) :
    ∑ o : Option O, (gateIdeal U o)ᴴ * gateIdeal U o = 1 :=
  postcompose_complete waitIdeal U (by
    rw [Fintype.sum_option]
    simp [waitIdeal]) hU

private theorem sandwich_mul_eq {m n l : ℕ} (A : Matrix (Fin l) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (X : Hermitian n) :
    sandwich (A * B) X = sandwich A (sandwich B X) := by
  apply Subtype.ext
  change (A * B) * X.val * (A * B)ᴴ = A * (B * X.val * Bᴴ) * Aᴴ
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem isometry_sandwich_le (U : Matrix (Fin b) (Fin a) ℂ)
    (hU : Uᴴ * U = 1) (X : Hermitian a) :
    (traceGauge b).size (sandwich U X) ≤ (traceGauge a).size X := by
  simpa using (complete_column_le (fun _ : Unit => U) (by simpa using hU) X)

section Reference

variable {R : Type} [Finite R] [DecidableEq R] {u v : ℕ}

private theorem refer_postcompose (i : Fin u ≃ R × Fin a) (j : Fin v ≃ R × Fin b)
    (K : Matrix (Fin b) (Fin b) ℂ) (U : Matrix (Fin b) (Fin a) ℂ) :
    referenced i j (K * U) = referenced j j K * referenced i j U := by
  let _ : Fintype R := Fintype.ofFinite R
  rw [referenced, referenced, referenced, submatrix_mul_equiv _ _ _ j _,
    ← mul_kronecker_mul, Matrix.mul_one]

/-- For a fixed addressed ideal isometry, the full signed column costs
at most twice the small-system jump-effect cap. A history may alter the
placement, the gate, or the noise family, but the actual and ideal
versions at that history share the same ideal operation. -/
theorem referencedGateRawBudget_le (i : Fin u ≃ R × Fin a) (j : Fin v ≃ R × Fin b)
    (U : Matrix (Fin b) (Fin a) ℂ) (L : O → Matrix (Fin b) (Fin b) ℂ)
    (hU : Uᴴ * U = 1) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hL : ∑ o, (L o)ᴴ * L o ≤ p • 1) (X : Hermitian u) :
    ∑ o, (traceGauge v).size (sandwich (referenced i j (gateActual U L o)) X -
      sandwich (referenced i j (gateIdeal U o)) X) ≤ 2 * p * (traceGauge u).size X := by
  simp only [gateActual, gateIdeal, refer_postcompose, sandwich_mul_eq]
  have hU' : (referenced i j U)ᴴ * referenced i j U = 1 := by
    simpa using referenced_complete (fun _ : Unit => U) (by simpa using hU) i j
  exact (referencedWaitRawBudget_le j L h₀ h₁ hL _).trans
    (mul_le_mul_of_nonneg_left (isometry_sandwich_le _ hU' X)
      (mul_nonneg (by norm_num) h₀))

end Reference

section Schedule

variable {n : ℕ} {Record : ℕ → Type} {d : ℕ → ℕ}
  {Ports : ℕ → ℕ} {Ref : Fin n → Type} {Jump : Fin n → Type}
  [∀ k, Fintype (Jump k)] [∀ k, Finite (Ref k)] [∀ k, DecidableEq (Ref k)]

/-- Both placements refer to the same untouched spectator at a slot;
the spectator and the active port dimensions may vary between slots. -/
structure FlaggedGateSchedule where
  input : ∀ k : Fin n, Record k.val → Fin (d k.val) ≃ Ref k × Fin (Ports k.val)
  output : ∀ k : Fin n, Record k.val → Fin (d (k.val + 1)) ≃ Ref k × Fin (Ports (k.val + 1))
  ideal : ∀ k : Fin n, Record k.val → Matrix (Fin (Ports (k.val + 1))) (Fin (Ports k.val)) ℂ
  jump : ∀ k : Fin n, Record k.val → Jump k →
    Matrix (Fin (Ports (k.val + 1))) (Fin (Ports (k.val + 1))) ℂ
  probability : Fin n → ℝ
  isometry : ∀ k h, (ideal k h)ᴴ * ideal k h = 1
  nonneg : ∀ k, 0 ≤ probability k
  le_one : ∀ k, probability k ≤ 1
  budget : ∀ k h, ∑ o, (jump k h o)ᴴ * jump k h o ≤ probability k • 1

namespace FlaggedGateSchedule

variable (S : FlaggedGateSchedule (Record := Record) (d := d)
  (Ports := Ports) (Ref := Ref) (Jump := Jump))

/-- Use the physical placements, retaining jump labels before routing. -/
noncomputable def actual : PhysicalSchedule (fun k => Option (Jump k)) Record d :=
  fun k h o => referenced (S.input k h) (S.output k h) (gateActual (S.ideal k h) (S.jump k h) o)

/-- The same isometry, with zeros on jump labels, at every raw input history. -/
def comparator : PhysicalSchedule (fun k => Option (Jump k)) Record d :=
  fun k h o => referenced (S.input k h) (S.output k h) (gateIdeal (S.ideal k h) o)

theorem actual_complete (k : Fin n) (h : Record k.val) :
    ∑ o, (S.actual k h o)ᴴ * S.actual k h o = 1 := by
  have hs : ∑ o, (S.jump k h o)ᴴ * S.jump k h o ≤ 1 :=
    (S.budget k h).trans (by
      simpa using smul_le_smul_of_nonneg_right (S.le_one k) (zero_le_one : (0 : Matrix _ _ ℂ) ≤ 1))
  exact referenced_complete _ (gateActual_complete (S.ideal k h) _ (S.isometry k h) hs)
    (S.input k h) (S.output k h)

theorem comparator_complete (k : Fin n) (h : Record k.val) :
    ∑ o, (S.comparator k h o)ᴴ * S.comparator k h o = 1 :=
  referenced_complete _ (gateIdeal_complete (O := Jump k) _ (S.isometry k h))
    (S.input k h) (S.output k h)

/-- This is one budget per physical slot, not one per history or output label. -/
theorem rawBudget : RawBudget S.actual S.comparator (fun k => 2 * S.probability k) := by
  intro k h X
  exact referencedGateRawBudget_le (S.input k h) (S.output k h) (S.ideal k h)
    (S.jump k h) (S.isometry k h) (S.nonneg k) (S.le_one k) (S.budget k h) X

section Decode

open SignedExpansion RecordChronology

variable [∀ k, Fintype (Record k)] [∀ k, DecidableEq (Record k)]
  {Out : Type} [AddCommGroup Out] [Module ℝ Out]

/-- Combine the local budgets with a proof of good-hybrid equality.
The witnesses still have to be proved sufficient for the chosen
encoded circuit. A local noise cap does not supply that proof. -/
theorem decoded_le
    (route : ∀ k : Fin n, Record k.val → Option (Jump k) → Record (k.val + 1))
    (gOut : Gauge Out) (x : RecordedState Record d 0)
    (decode : RecordedState Record d n →ₗ[ℝ] Out)
    (ws : List (Finset (Fin n))) (h0 : ∅ ∉ ws)
    (hgood : ∀ F ∈ witnessFree ws, decode (eval (RecordedState Record d) n x
        (F.piecewise (scheduledStep route S.actual) (scheduledStep route S.comparator))) =
      decode (eval (RecordedState Record d) n x (scheduledStep route S.comparator)))
    (hDecode : ∀ y, gOut.size (decode y) ≤ (cutGauge Record d n).size y) :
    gOut.size (decode (eval (RecordedState Record d) n x (scheduledStep route S.actual)) -
        decode (eval (RecordedState Record d) n x (scheduledStep route S.comparator))) ≤
      (∑ T : Finset (Fin n), (witnessCoefficients ws T).natAbs *
        ∏ k ∈ T, (2 * S.probability k)) * (cutGauge Record d 0).size x :=
  signed_routed_decoded_le route gOut x decode S.actual S.comparator
    (fun k => 2 * S.probability k) (fun k => mul_nonneg (by norm_num) (S.nonneg k))
    S.actual_complete S.rawBudget ws h0 hgood hDecode

end Decode

end FlaggedGateSchedule

end Schedule

end FTQCLean.HermitianRecordChronology
