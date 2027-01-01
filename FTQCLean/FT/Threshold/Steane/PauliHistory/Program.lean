/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Stage

/-!
# Complete transcript laws on entangled encoded inputs

A physical program has a separate raw sample for each executed stage. Measuring
the data and tracing a finite reference sums squared joint amplitudes only after
the fixed transcript has been evaluated. The logical program needs no raw samples.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.CNOT

namespace Steane713.Syndrome.PauliHistory

def Tape : List Stage → Type
  | [] => Unit
  | u :: us => u.Raw × Tape us

instance tapeFintype : (us : List Stage) → Fintype (Tape us)
  | [] => inferInstanceAs (Fintype Unit)
  | u :: us => @instFintypeProd u.Raw (Tape us) inferInstance (tapeFintype us)

noncomputable def runLogic : List Logical → EndPair
  | [] => LinearMap.id
  | g :: gs => (runLogic gs).comp g.run

noncomputable def runTape : (p : List Stage) → Tape p → EndPair
  | [], _ => LinearMap.id
  | u :: us, (r,t) => (runTape us t).comp (u.branch r)

noncomputable def tapeAmp : (p : List Stage) → Tape p → ℂ
  | [], _ => 1
  | u :: us, (r,t) => u.amp r * tapeAmp us t

theorem tape_mass (p : List Stage) : ∑ t, Complex.normSq (tapeAmp p t) = 1 := by
  induction p with
  | nil => change (∑ _ : Unit, Complex.normSq 1) = 1; simp
  | cons u us ih => exact product_mass _ _ u.amp_mass ih

theorem tape_transfer (p : List Stage) (r : Tape p) {d : State} (hd : d ∈ Encoded) :
    runTape p r d = tapeAmp p r • runLogic (p.filterMap Stage.logical) d := by
  induction p generalizing d with
  | nil => exact (one_smul _ _).symm
  | cons u us ih =>
    obtain ⟨t,ts⟩ := r
    change runTape us ts (u.branch t d) = _
    rw [u.transfer t hd, map_smul]
    cases h : u.logical with
    | none => simpa [h, runLogic, tapeAmp, smul_smul] using
        congrArg (u.amp t • ·) (ih ts hd)
    | some g => simpa [h, runLogic, tapeAmp, smul_smul] using
        congrArg (u.amp t • ·) (ih ts (g.preserves hd))

variable {Ref Out : Type*} [Fintype Ref] [DecidableEq Out]

/-- A normalized encoded input may be entangled across the banks and with Ref. -/
structure Input (Ref : Type*) [Fintype Ref] where
  ket : Ref → State
  encoded : ∀ t, ket t ∈ Encoded
  normalized : ∑ t, vecNormSq (ket t) = 1

/-- Classical postprocessing of the two physical Z records on the final encoded blocks. -/
noncomputable def readout (decode : Registers → Out) (d : Ref → State) (o : Out) : ℝ :=
  ∑ t, ∑ x : Registers, if decode x = o then Complex.normSq (d t x) else 0

theorem readout_total [Fintype Out] (decode : Registers → Out) (v : Ref → State) :
    ∑ o, readout decode v o = ∑ t, vecNormSq (v t) := by
  unfold readout
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  simp [vecNormSq]

noncomputable def logicalOut (decode : Registers → Out) (d : Input Ref) (gs : List Logical) :
    Out → ℝ := readout decode fun t => runLogic gs (d.ket t)

noncomputable def physicalOut (decode : Registers → Out) (d : Input Ref) (p : List Stage)
    (o : Out) : ℝ := ∑ r : Tape p, readout decode (fun t => runTape p r (d.ket t)) o

/-- Joint mass of the exact raw transcript and decoded outcome, after tracing the reference. -/
theorem fixed_readout (decode : Registers → Out) (d : Input Ref) (p : List Stage)
    (r : Tape p) (o : Out) : readout decode (fun t => runTape p r (d.ket t)) o =
      Complex.normSq (tapeAmp p r) * logicalOut decode d (p.filterMap Stage.logical) o := by
  simp only [readout, logicalOut, tape_transfer p r (d.encoded _), Pi.smul_apply, smul_eq_mul,
    Complex.normSq_mul, mul_sum, mul_ite, mul_zero]

/-- Equality after marginalizing every verifier, discarded candidate and syndrome record. -/
theorem output_eq (decode : Registers → Out) (d : Input Ref) (p : List Stage) :
    physicalOut decode d p = logicalOut decode d (p.filterMap Stage.logical) := by
  funext o
  simp only [physicalOut, fixed_readout, ← sum_mul, tape_mass, one_mul]

theorem logical_prob [Fintype Out] (decode : Registers → Out) (d : Input Ref) (gs : List Logical) :
    IsProbDist (logicalOut decode d gs) where
  nonneg o := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    ite_nonneg (Complex.normSq_nonneg _) le_rfl
  sum_eq_one := by
    have unit (v : State) : vecNormSq (runLogic gs v) = vecNormSq v := by
      induction gs generalizing v with
      | nil => rfl
      | cons g rest ih => exact (ih (g.run v)).trans (g.mass_eq v)
    unfold logicalOut
    rw [readout_total]
    simpa only [unit] using d.normalized

end Steane713.Syndrome.PauliHistory
