/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneWaitInstrument
import FTQCLean.FT.Threshold.SteaneWaitGate

/-!
# Hardware equations for time-ordered data waits

Late tensor products act on the resident data after the selected CNOT and before
the joint record is contracted. With no waits one recovers the detector-only
instrument. At the first factory clock the equation recovers the physical
decoder-boundary calculation on every incoming syndrome.
-/

open Matrix Finset QuantumCircuit Steane713.Ancilla Steane713.Syndrome.Layout
open Steane713.Syndrome.Layout.ThreeRound Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.WaitHistory

theorem clock_matrix (w : Waits) (cs : List Clock) (d : Ket) :
    clockRun w cs d = Pauli.toMatrix (accumulate w cs 1) *ᵥ d := by
  simpa only [act, map_one, one_mulVec] using clock_run w cs 1 d

/-- Apply all time-ordered data waits to each fixed setting of the two candidate registers. -/
noncomputable def residentWait (w : Waits) (cs : List Clock) (d : ThreeKet) : ThreeKet :=
  fun x B => clockRun w cs (fun y => d y B) x

theorem observe_wait (w : Waits) (cs : List Clock) (a : Axis) (b : Bool) (m junk : Word)
    (u : ThreeKet) : observe a b m junk (residentWait w cs u) =
      clockRun w cs (observe a b m junk u) := by
  rw [observe, observe, clock_matrix, mulVec_sum]
  apply sum_congr rfl
  intro y _
  rw [mulVec_smul]
  apply congrArg (bra a m y • ·)
  funext x
  exact congrFun (clock_matrix ..) x

theorem resident_half (h : Half) (a : Axis) (r : HalfRaw) (d : Ket) :
    let log := halfRecord r
    let candidate (b : Bool) := detectorFactory (h.detector b) (log.verifier b)
    let data := clockRun h.waits (early log.port) d
    let joint := liftPair log.port (gate a) (place log.port
      (cells (tensorBlock data (basis a (candidate log.port)))) (candidate (!log.port)))
    h.branch a r d = observe a log.port log.raw log.discarded
      (residentWait h.waits (late log.port) joint) := by
  dsimp only
  rw [observe_wait, half_hardware]
  rfl

theorem cx_hardware (labels : Bool → Label) (k : (cxLayer (labels false) (labels true)).Index) :
    Gate.cnot.physical labels =
      (CNOT.reindex ((cxLayer (labels false) (labels true)).kraus KrausGate.ev k)).mulVecLin :=
  (cxLayer_kraus ..).symm

theorem h_hardware (b : Bool) (labels : Bool → Label) (k : (hLayer (labels b)).Index) :
    (Gate.hadamard b).physical labels = CNOT.bankMap b ((hLayer (labels b)).kraus
      KrausGate.ev k).mulVecLin := by
  rw [hLayer_kraus]
  apply CNOT.product_ext
  intro x y
  cases b <;> simp only [Gate.physical, Gate.errors, Gate.ideal, Gate.active, applyPair,
    LinearMap.comp_apply, CNOT.bankMap, CNOT.blocks_product, CNOT.error_product, LinearMap.id_apply,
    Bool.false_eq_true, ite_false, ite_true] <;> simp [act]

def silent (f : ECLabel) : EC := fun p a => .ofHalf ⟨f p a,0⟩

theorem no_clocks (cs : List Clock) (P : Pauli Wire) : accumulate 0 cs P = P := by
  induction cs generalizing P with
  | nil => rfl
  | cons k ks ih =>
    simpa only [accumulate, List.foldl_cons, Pi.zero_apply, show pauli 0 = 1 from rfl, one_mul]
      using ih P

theorem quiet_half (f : Detector) (a : Axis) (r : HalfRaw) :
    (Half.mk f 0).branch a r = half f a r := by
  ext d : 1
  simp [Half.branch, no_clocks]

theorem detector_only (f : ECLabel) (r : ECRaw) : (silent f).branch r = ec f r := by
  simp only [EC.branch, Round.branch, silent, Check.run, Check.ofHalf, quiet_half, ec, roundMap]

def pulse (q : Clock) (v : Label) : Waits := fun k => if k = q then v else 0

theorem accumulate_pulse (q : Clock) (v : Label) (cs : List Clock) (P : Pauli Wire) :
    accumulate (pulse q v) cs P = (pauli v) ^ cs.count q * P := by
  induction cs generalizing P with
  | nil => simp [accumulate]
  | cons k ks ih =>
    change accumulate _ ks (pauli (pulse q v k) * P) = _
    rw [ih]
    by_cases eq : k = q <;>
      simp [pulse, eq, show pauli 0 = 1 from rfl, pow_succ, mul_assoc]

theorem first_counts : ∀ b : Bool,
    (early b).count (.factory 0) = 1 ∧ (late b).count (.factory 0) = 0 := by decide

def entrance (f : ECLabel) (v : Label) : EC
  | .first, .bit => .ofHalf ⟨f .first .bit, pulse (.factory 0) v⟩
  | p, a => .ofHalf ⟨f p a,0⟩

theorem entrance_operator (f : ECLabel) (v : Label) (r : ECRaw) (d : Ket) :
    (entrance f v).branch r d = ec f r (act (pauli v) d) := by
  have first (t : HalfRaw) (x : Ket) :
      ((entrance f v .first .bit).run .bit t) x =
        half (f .first .bit) .bit t (act (pauli v) x) := by
    simp only [entrance, Check.run, Check.ofHalf, Half.branch, accumulate_pulse,
      (first_counts _).1, (first_counts _).2,
      pow_zero, pow_one, mul_one, map_one, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      one_mulVec, act]
  simp only [EC.branch, Round.branch, ec, roundMap, LinearMap.comp_apply, first]
  simp only [entrance, Check.run, Check.ofHalf, quiet_half]

theorem entrance_sector (f : ECLabel) (v : Label) (r : ECRaw) (s : Sector) (x : code.codeSpace) :
    (entrance f v).branch r (act (representative s) x.val) =
      ecAmp f (syndromeOf (pauli v * representative s)) r •
        act (DecoderBoundary.disturbance (pauli v) s) x.val := by
  rw [entrance_operator, entrance_pauli]

theorem entrance_site (j : Wire) (M : Matrix F2 F2 ℂ) (v : Label)
    (site : (onWire j M).val = Pauli.toMatrix (pauli v)) (r : ECRaw) (d : Ket) :
    (entrance 0 v).branch r d = (transcript r).branch (DecoderBoundary.firstWait j M) d := by
  rw [entrance_operator, ec_ideal, DecoderBoundary.wait_branch, site]

end Steane713.Syndrome.WaitHistory
