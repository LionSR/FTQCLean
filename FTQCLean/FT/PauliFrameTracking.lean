/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.Codes.Quantum.Small

/-!
# The Pauli frame: tracking Pauli corrections classically

Gottesman, Section 12.5.2: instead of applying the Pauli correction found by an EC gadget, it
suffices to record it classically (the *Pauli frame*), to update it through Clifford gates and to
reinterpret measurement outcomes. This file proves that this gives the same outcome
distribution, and the same state up to the known final frame, as physical correction, for every
adaptive stabilizer circuit (`StabCircuit`, Gottesman, Theorem 6.7), in Hilbert space.

## The model

An adaptive stabilizer circuit `C` acts on the branch with the outcome list `bs` by the Kraus
operator `StabCircuit.branchOp C bs` (gates and projections `Π_b(P) = (1 + (-1)^b P) / 2`). The
input is the uncorrected state `E ψ` (Pauli frame `E`). With *physical correction* one applies
`E†` and runs `C`. With *frame tracking* one runs `track C E`: the same gates, the frame updated
through each gate (`E ↦ g E g†`), and each outcome `b` of a measurement of `P` reinterpreted as
`b + flip E P` (flipped when the current frame anticommutes with `P`) before it selects the rest
of the circuit. `reinterp`, `finalFrame` and `physical` compute the reinterpreted outcomes, the
final frame, and the physical outcomes read as a given list.

## Main statements

* `StabCircuit.measProj_mul_toMatrix`: `Π_b(P) E = E Π_{b + flip E P}(P)`.
* `StabCircuit.branchOp_track_mul`, `StabCircuit.branchOp_track_mulVec`: **the Pauli frame
  theorem**: `K^{track}_{bs} E = F K_{reinterp bs}` with `F` the final frame.
* `StabCircuit.prob_track`, `StabCircuit.reinterp_injective`, `StabCircuit.reinterp_physical`:
  equal outcome probabilities; reinterpretation is a bijection of outcome lists.
* `StabCircuit.track_eq_correction`: frame tracking against physical correction.
* `FiveQubit513.frameIYYIX_toSymp_add_logicalX_mem_hat`,
  `FiveQubit513.flip_frameIYYIX_logicalZ`, `FiveQubit513.measProj_logicalZ_mul_frameIYYIX`:
  the five-qubit example, the frame `IYYIX` is a logical bit flip and a logical `Z̄` measurement
  reads `0` as `1` and `1` as `0`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.5.2; Theorem 6.7 and eq. (6.61) for the circuit model.
-/

open Matrix

namespace StabCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Pauli

/-! ### Pauli operators before a measurement -/

/-- The flip of the outcome of a measurement of `P` caused by the Pauli frame `E`: `1` when `E`
anticommutes with `P`. -/
def flip (E P : Pauli ι) : F2 := Symp.form E.toSymp P.toSymp

omit [DecidableEq ι] in
theorem flip_eq_zero_or_one (E P : Pauli ι) : flip E P = 0 ∨ flip E P = 1 :=
  F2.eq_zero_or_eq_one _

/-- **A Pauli frame before a measurement flips its outcome when it anticommutes with the
measured operator**: `Π_b(P) E = E Π_{b + flip E P}(P)` (Gottesman, Section 12.5.2: "interpret
measurement outcome of `0` as `1` and `1` as `0`"). -/
theorem measProj_mul_toMatrix (P E : Pauli ι) (b : F2) :
    measProj P b * toMatrix E = toMatrix E * measProj P (b + flip E P) := by
  have key : toMatrix (signed b P) * toMatrix E =
      toMatrix E * toMatrix (signed (b + flip E P) P) := by
    rcases flip_eq_zero_or_one E P with h | h
    · rw [h, add_zero]
      refine (Pauli.toMatrix_mul_eq_iff).2 ?_
      rw [toSymp_signed, Symp.form_comm]
      exact h
    · rw [h, signed_add_one, toMatrix_neg, Matrix.mul_neg]
      refine (Pauli.toMatrix_mul_eq_neg_iff).2 ?_
      rw [toSymp_signed, Symp.form_comm]
      exact h
  simp only [measProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, key]

/-! ### Tracking the Pauli frame -/

/-- **The circuit run with a tracked Pauli frame `E`** (Gottesman, Section 12.5.2). No correction
is applied: the gates are applied as they are, the frame is updated through each Clifford gate
(`E ↦ g E g†`), and each measurement outcome is reinterpreted (flipped when the current frame
anticommutes with the measured operator) before it is used to choose the rest of the circuit. -/
def track : StabCircuit ι → Pauli ι → StabCircuit ι
  | done, _ => done
  | gate g next, E => gate g (track next (g.apply E))
  | measure P next, E => measure P fun b => track (next (b + flip E P)) E

/-- The reinterpreted outcomes of a run with the tracked frame `E` and physical outcomes `bs`. -/
def reinterp : StabCircuit ι → Pauli ι → List F2 → List F2
  | done, _, bs => bs
  | gate g next, E, bs => reinterp next (g.apply E) bs
  | measure _ _, _, [] => []
  | measure P next, E, b :: bs => (b + flip E P) :: reinterp (next (b + flip E P)) E bs

/-- The Pauli frame at the end of a run with the tracked frame `E` and physical outcomes `bs`. -/
def finalFrame : StabCircuit ι → Pauli ι → List F2 → Pauli ι
  | done, E, _ => E
  | gate g next, E, bs => finalFrame next (g.apply E) bs
  | measure _ _, E, [] => E
  | measure P next, E, b :: bs => finalFrame (next (b + flip E P)) E bs

/-- The physical outcomes that are reinterpreted as `bs`. -/
def physical : StabCircuit ι → Pauli ι → List F2 → List F2
  | done, _, bs => bs
  | gate g next, E, bs => physical next (g.apply E) bs
  | measure _ _, _, [] => []
  | measure P next, E, b :: bs => (b + flip E P) :: physical (next b) E bs

theorem reinterp_physical (C : StabCircuit ι) (E : Pauli ι) (bs : List F2) :
    reinterp C E (physical C E bs) = bs := by
  induction C generalizing E bs with
  | done => rfl
  | gate g next ih => exact ih _ bs
  | measure P next ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have h2 : b + flip E P + flip E P = b := by
        generalize flip E P = f
        revert b f
        decide
      simp only [physical, reinterp, h2, ih]

theorem reinterp_injective (C : StabCircuit ι) (E : Pauli ι) :
    Function.Injective (reinterp C E) := by
  induction C generalizing E with
  | done => exact fun _ _ h => h
  | gate g next ih => exact ih _
  | measure P next ih =>
    intro bs bs' h
    cases bs with
    | nil =>
      cases bs' with
      | nil => rfl
      | cons b' bs' => exact absurd h (by simp [reinterp])
    | cons b bs =>
      cases bs' with
      | nil => exact absurd h (by simp [reinterp])
      | cons b' bs' =>
        simp only [reinterp, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have hb : b = b' := add_right_cancel h1
        subst hb
        rw [ih _ E h2]

/-- **The Pauli frame theorem, operator form** (Gottesman, Section 12.5.2). Running the circuit
on the uncorrected state `E ψ` with the frame tracked classically, the Kraus operator of the
physical outcomes `bs` is the Kraus operator of the reinterpreted outcomes on the corrected state,
followed by the final Pauli frame: `K^{track}_{bs} E = F K_{bs'}`. -/
theorem branchOp_track_mul (C : StabCircuit ι) (E : Pauli ι) (bs : List F2) :
    branchOp (track C E) bs * toMatrix E =
      toMatrix (finalFrame C E bs) * branchOp C (reinterp C E bs) := by
  induction C generalizing E bs with
  | done =>
    cases bs with
    | nil => simp [track, branchOp, finalFrame, reinterp]
    | cons b bs => simp [track, branchOp, finalFrame, reinterp]
  | gate g next ih =>
    change branchOp (track next (g.apply E)) bs * g.toMatrix * toMatrix E =
      toMatrix (finalFrame next (g.apply E) bs) *
        (branchOp next (reinterp next (g.apply E) bs) * g.toMatrix)
    rw [Matrix.mul_assoc, CliffordGate.toMatrix_mul_toMatrix, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc]
  | measure P next ih =>
    cases bs with
    | nil => simp [track, branchOp, finalFrame, reinterp]
    | cons b bs =>
      change branchOp (track (next (b + flip E P)) E) bs * measProj P b * toMatrix E =
        toMatrix (finalFrame (next (b + flip E P)) E bs) *
          (branchOp (next (b + flip E P)) (reinterp (next (b + flip E P)) E bs) *
            measProj P (b + flip E P))
      rw [Matrix.mul_assoc, measProj_mul_toMatrix, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- **The Pauli frame theorem, state form.** With the frame tracked classically, the state after
the run on the uncorrected input `E ψ` with physical outcomes `bs` is the state after the run on
the corrected input `ψ` with the reinterpreted outcomes, up to the known final Pauli frame. -/
theorem branchOp_track_mulVec (C : StabCircuit ι) (E : Pauli ι) (bs : List F2)
    (ψ : (ι → F2) → ℂ) :
    branchOp (track C E) bs *ᵥ (toMatrix E *ᵥ ψ) =
      toMatrix (finalFrame C E bs) *ᵥ (branchOp C (reinterp C E bs) *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec, branchOp_track_mul, ← Matrix.mulVec_mulVec]

/-- A unitary matrix preserves the squared norm `⟨v, v⟩`. -/
theorem star_mulVec_dotProduct_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (v : n → ℂ) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').1 hU, Matrix.vecMul_one]

/-- **The Pauli frame theorem, outcome statistics.** The probability of the physical outcomes
`bs` on the uncorrected input `E ψ` with the frame tracked classically equals the probability of
the reinterpreted outcomes on the corrected input `ψ` (the input after a physical correction
`E†`). Since `reinterp C E` is a bijection of outcome lists (`reinterp_injective`,
`reinterp_physical`), the distribution of the reinterpreted outcomes is the distribution of the
outcomes with physical correction. -/
theorem prob_track (C : StabCircuit ι) (E : Pauli ι) (bs : List F2) (ψ : (ι → F2) → ℂ) :
    star (branchOp (track C E) bs *ᵥ (toMatrix E *ᵥ ψ)) ⬝ᵥ
        (branchOp (track C E) bs *ᵥ (toMatrix E *ᵥ ψ)) =
      star (branchOp C (reinterp C E bs) *ᵥ ψ) ⬝ᵥ (branchOp C (reinterp C E bs) *ᵥ ψ) := by
  rw [branchOp_track_mulVec, star_mulVec_dotProduct_mulVec (toMatrix_mem_unitaryGroup _)]

/-- **The Pauli frame theorem against physical correction.** Physically correcting the frame `E`
(applying `E†` to the uncorrected state `E ψ`) and then running the circuit gives, for the
outcomes `bs'`, the same probability as running the frame-tracked circuit and reading the
physical outcomes `physical C E bs'` as `bs'`; and the states agree up to the final frame. -/
theorem track_eq_correction (C : StabCircuit ι) (E : Pauli ι) (bs' : List F2)
    (ψ : (ι → F2) → ℂ) :
    branchOp (track C E) (physical C E bs') *ᵥ (toMatrix E *ᵥ ψ) =
      toMatrix (finalFrame C E (physical C E bs')) *ᵥ
        (branchOp C bs' *ᵥ (toMatrix E⁻¹ *ᵥ (toMatrix E *ᵥ ψ))) := by
  rw [branchOp_track_mulVec, reinterp_physical, Matrix.mulVec_mulVec ψ (toMatrix E⁻¹), ← map_mul,
    inv_mul_cancel, map_one, Matrix.one_mulVec]

end StabCircuit

/-! ### The five-qubit example: the frame `IYYIX` is a logical bit flip -/

namespace FiveQubit513

open Pauli

/-- The Pauli frame `I ⊗ Y ⊗ Y ⊗ I ⊗ X` on the five-qubit code (Gottesman, Section 12.5.2). -/
def frameIYYIX : Pauli (Fin 5) := Pauli.Y 1 * Pauli.Y 2 * Pauli.X 4

/-- `IYYIX` is a logical operator of the five-qubit code. -/
theorem frameIYYIX_mem_normalizer : frameIYYIX ∈ cyclic.normalizer := by
  rw [StabCode.mem_normalizer_iff_toSymp, cyclic_isBasis.isGeneratedBy.hat_eq, Symp.mem_dual]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    revert i
    decide
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul _ _ _ h => simp [h]

/-- **The frame `IYYIX` is a logical bit flip**: it is the logical `X̄ = ZIIZX` times the
stabilizer `XZZXI · XIXZZ · ZXIXZ`. -/
theorem frameIYYIX_toSymp_add_logicalX_mem_hat :
    frameIYYIX.toSymp + cyclicLogicalX.toSymp ∈ cyclic.hat := by
  rw [cyclic_isBasis.isGeneratedBy.hat_eq]
  have h : frameIYYIX.toSymp + cyclicLogicalX.toSymp =
      (cyclicGenerators 0).toSymp + (cyclicGenerators 2).toSymp +
        (cyclicGenerators 3).toSymp := by
    decide
  rw [h]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.subset_span ⟨_, rfl⟩

/-- The frame `IYYIX` anticommutes with the logical `Z̄ = ZZZZZ`: a measurement of `Z̄` reads
`0` as `1` and `1` as `0` (Gottesman, Section 12.5.2). -/
theorem flip_frameIYYIX_logicalZ : StabCircuit.flip frameIYYIX cyclicLogicalZ = 1 := by
  decide

/-- **The five-qubit example of Section 12.5.2.** On a block of the five-qubit code carrying the
Pauli frame `IYYIX`, the measurement of the logical `Z̄` with outcome `b` acts as the measurement
of `Z̄` on the corrected block with outcome `b + 1`, followed by the frame. -/
theorem measProj_logicalZ_mul_frameIYYIX (b : F2) :
    measProj cyclicLogicalZ b * toMatrix frameIYYIX =
      toMatrix frameIYYIX * measProj cyclicLogicalZ (b + 1) := by
  rw [StabCircuit.measProj_mul_toMatrix, flip_frameIYYIX_logicalZ]

end FiveQubit513
