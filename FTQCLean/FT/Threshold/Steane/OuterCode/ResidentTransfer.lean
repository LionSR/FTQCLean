/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.ResidentEC
import FTQCLean.FT.Threshold.Steane.OuterCode.ResidentHold

/-! # Fixed-bank consumption of a two-level zero or plus preparation

The 49 surviving factory wires become the data wires of seven simultaneous
inner ECs. The complete schedule runs on accepted and rejected records alike.
The release flag selects a classical output port after the physical transfer. -/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer.Resident

structure History (n : ℕ) where
  factory : Outer.History
  wait : Holds n
  ec : Banks

structure GatePaths (E C F W : Type) where
  encoder : E
  check : C
  finish : F
  wait : W

abbrev Gates {n : ℕ} (h : History n) (a : Axis) := GatePaths (EncoderPaths h.factory)
  (CheckPath (h.factory.check false) (h.factory.check true)) (FinishPath a (h.factory.last false))
  (HoldPaths h.wait)

/-- The deterministic native gate indices exist for every history. The
nontrivial indices, including factory reads and EC outcomes, stay in the record. -/
noncomputable def gates {n} (h : History n) (a : Axis) : Gates h a where
  encoder b k := (pairClock (h.factory.encoder b k (outerPair k).1)
    (h.factory.encoder b k (outerPair k).2)).index
  check j := (pairClock (h.factory.check false j) (h.factory.check true j)).index
  finish j := finishIndex a (h.factory.last false j)
  wait k j := finishIndex .bit (h.wait k j)

structure Raw (P V R : Type) where
  lower : P
  verifier : V
  ec : R

abbrev Record {n : ℕ} (h : History n) := Raw (Paths h.factory) Words Readings

noncomputable def Record.report {n} {h : History n} (r : Record h) :=
  flags (fun b => reports _ (r.lower b)) r.verifier

def incoming {n} (h : History n) (a : Axis) := held h.wait (outputFrame h.factory a)

noncomputable def factoryWeight {n} {h : History n} (r : Record h) (d : Old × Old → ℂ) :=
  d (oldPair h.factory r.lower) * lowerWeight h.factory r.lower *
    applyFrames (detectorFrame h.factory) zero r.verifier

noncomputable def consume {n} (h : History n) (a : Axis) (g : Gates h a) (r : Record h)
    (d : Old × Old → ℂ) : Vector :=
  rows h.ec r.ec *ᵥ waitRun h.wait g.wait (nativeFactory h.factory r.lower g.encoder a
    g.check g.finish r.verifier d)

theorem transfer {n} (h : History n) (a : Axis) (g : Gates h a) (r : Record h)
    (d : Old × Old → ℂ) :
    consume h a g r d = (factoryWeight r d * rowWeight h.ec (incoming h a) r.ec) •
      applyFrames (outgoing h.ec (incoming h a)) (target a) := by
  rw [consume,native_factory,wait_transfer,mulVec_smul,target_transfer,smul_smul]
  rfl

/-- Both ports retain their raw records. Summing the two tagged branches
recovers the executing state on this fixed record. -/
noncomputable def port {n} (h : History n) (a : Axis) (g : Gates h a) (r : Record h)
    (release : Bool) (d : Old × Old → ℂ) : Vector :=
  if r.report.ok = release then consume h a g r d else 0

theorem ports_complete {n} (h : History n) (a : Axis) (g : Gates h a) (r : Record h)
    (d : Old × Old → ℂ) : port h a g r true d + port h a g r false d = consume h a g r d := by
  cases atPort : r.report.ok <;> simp [port,atPort]

theorem ec_marginal {n} (h : History n) (a : Axis) (g : Gates h a) (p : Paths h.factory)
    (m : Words) (d : Old × Old → ℂ) :
    (∑ t : Readings, vecNormSq (consume h a g ⟨p,m,t⟩ d)) =
      vecNormSq (nativeFactory h.factory p g.encoder a g.check g.finish m d) := by
  have scaling (c : ℂ) (v : Vector) : vecNormSq (c • v) = Complex.normSq c * vecNormSq v := by
    simp only [vecNormSq,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,mul_sum]
  simp only [transfer,native_factory,scaling,frame_mass,target_mass,mul_one,
    factoryWeight,Complex.normSq_mul,← mul_sum,rows_mass]

theorem recorded_law {n} (h : History n) (a : Axis) (g : Gates h a)
    (d : Old × Old → ℂ) (f : Flags → ℝ) :
    (∑ x : Old × Old, ∑ s : LowerRecords, ∑ m, ∑ t : Readings,
      vecNormSq (consume h a g ⟨(recordEquiv h.factory).symm (x,s),m,t⟩ d) *
        f (flags (select s) m)) = vecNormSq d * f (historyFlags h.factory) := by
  simp only [← sum_mul,ec_marginal]
  exact native_distribution h.factory g.encoder a g.check g.finish d f

end Steane713.Ancilla.Preparation.Outer.Resident
