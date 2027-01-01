/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.ResidentTransfer

/-! # Two fixed-duration preparation slots with a resident survivor

The first raw report chooses between 31 layers of signed idles and a fresh
factory execution. On retry the old candidate occupies the candidate input
of the next physical resets. The other 147 reset inputs are supplied on
demand in a basis configuration. Both paths finish with the same seven ECs.
An exhausted branch still carries its data ket and both factory records. -/

open Finset Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.Preparation.Nested

set_option maxRecDepth 4096

namespace Steane713.Ancilla.Preparation.Outer.Retry

structure History where
  first : Outer.History
  second : Outer.History
  park : Resident.Holds 31
  ec : Resident.Banks

def primary (h : History) : Resident.History 31 := ⟨h.first,h.park,h.ec⟩
def backup (h : History) : Resident.History 0 := ⟨h.second,fun k => k.elim0,h.ec⟩

abbrev OldPair := Old × Old
abbrev Raw := OldPair × LowerRecords × Words
def Raw.flag (r : Raw) := flags (select r.2.1) r.2.2

noncomputable def raw {n} (h : Resident.History n) (r : Raw) (ec : Resident.Readings) :
    Resident.Record h := ⟨(recordEquiv h.factory).symm (r.1,r.2.1),r.2.2,ec⟩

def survivor (x : OldPair) : Words := fun j i => (x.1 j i).1
def resetInput (s : OldPair) (y : Words) : OldPair := (fun j i => (y j i,(s.1 j i).2),s.2)

theorem survivor_reset (s : OldPair) (y : Words) : survivor (resetInput s y) = y := rfl

/-- Tensor the survivor with the supplied scratch configuration on the other
reset pins. The subsequent factory records the overwritten value on all pins. -/
noncomputable def reload (s : OldPair) (v : Vector) (x : OldPair) : ℂ :=
  if resetInput s (survivor x) = x then v (survivor x) else 0

theorem reload_mass (s : OldPair) (v : Vector) : vecNormSq (reload s v) = vecNormSq v := by
  classical
  have term (x : OldPair) : Complex.normSq (reload s v x) =
      ∑ y : Words, if resetInput s y = x then Complex.normSq (v y) else 0 := by
    rw [sum_eq_single (survivor x)]
    · by_cases hit : resetInput s (survivor x) = x <;> simp [reload,hit]
    · intro y _ ne
      apply ite_eq_right
      intro eq
      exact ne ((survivor_reset s y).symm.trans (congrArg survivor eq))
    · simp
  unfold vecNormSq
  simp_rw [term]
  rw [sum_comm]
  simp

noncomputable def firstKet (h : History) (a : Axis) (r : Raw) (d : OldPair → ℂ) : Vector :=
  let g := Resident.gates (primary h) a
  nativeFactory h.first ((recordEquiv h.first).symm (r.1,r.2.1)) g.encoder a
    g.check g.finish r.2.2 d

inductive Port | first | second | exhausted deriving DecidableEq

def decision (first second : Flags) : Port :=
  if first.ok then .first else if second.ok then .second else .exhausted

def selected (h : History) := decision (historyFlags h.first) (historyFlags h.second)

inductive Record
  | held (first : Raw) (ec : Resident.Readings)
  | retried (first second : Raw) (ec : Resident.Readings)

def Record.port : Record → Port
  | .held _ _ => .first
  | .retried _ r _ => if r.flag.ok then .second else .exhausted

/-- A report inconsistent with the hardware path has zero amplitude. The
retry path feeds the actual rejected wavefunction into the second reset. -/
noncomputable def run (h : History) (a : Axis) (s : OldPair) (d : OldPair → ℂ) : Record → Vector
  | .held r t => if r.flag.ok then
      Resident.consume (primary h) a (Resident.gates _ a) (raw _ r t) d else 0
  | .retried r b t => if r.flag.ok then 0 else
      Resident.consume (backup h) a (Resident.gates _ a) (raw _ b t) (reload s (firstKet h a r d))

def leaving {n} (h : Resident.History n) (a : Axis) :=
  Resident.outgoing h.ec (Resident.incoming h a)

def residual (h : History) (a : Axis) : Port → Frames
  | .first => leaving (primary h) a
  | _ => leaving (backup h) a

private noncomputable def amplitude {n} (h : Resident.History n) (a : Axis) (r : Raw)
    (t : Resident.Readings) (d : OldPair → ℂ) :=
  Resident.factoryWeight (raw h r t) d * Resident.rowWeight h.ec (Resident.incoming h a) t

private theorem consume_eq {n} (h : Resident.History n) (a : Axis) (r : Raw)
    (t : Resident.Readings) (d : OldPair → ℂ) :
    Resident.consume h a (Resident.gates h a) (raw h r t) d =
      amplitude h a r t d • applyFrames (leaving h a) (target a) :=
  Resident.transfer h a (Resident.gates h a) (raw h r t) d

noncomputable def coefficient (h : History) (a : Axis) (s : OldPair) (d : OldPair → ℂ) :
    Record → ℂ
  | .held r t => if r.flag.ok then amplitude (primary h) a r t d else 0
  | .retried r b t => if r.flag.ok then 0 else
      amplitude (backup h) a b t (reload s (firstKet h a r d))

theorem transfer (h : History) (a : Axis) (s : OldPair) (d : OldPair → ℂ) (r : Record) :
    run h a s d r = coefficient h a s d r • applyFrames (residual h a r.port) (target a) := by
  cases r with
  | held r t =>
    by_cases ok : r.flag.ok = true
    · rw [run,coefficient,ite_eq_left ok,ite_eq_left ok]
      exact consume_eq _ _ _ _ _
    · rw [run,coefficient,ite_eq_right ok,ite_eq_right ok,zero_smul]
  | retried r b t =>
    by_cases ok : r.flag.ok = true
    · rw [run,coefficient,ite_eq_left ok,ite_eq_left ok,zero_smul]
    · rw [run,coefficient,ite_eq_right ok,ite_eq_right ok,Record.port]
      split <;> exact consume_eq _ _ _ _ _

noncomputable def sumRaw (f : Raw → ℝ) := ∑ x : OldPair, ∑ b : LowerRecords, ∑ m : Words, f (x,b,m)

theorem factory_law (h : History) (a : Axis) (d : OldPair → ℂ) (f : Flags → ℝ) :
    sumRaw (fun r => vecNormSq (firstKet h a r d) * f r.flag)
        = vecNormSq d * f (historyFlags h.first) :=
  native_distribution h.first (Resident.gates (primary h) a).encoder a
    (Resident.gates (primary h) a).check (Resident.gates (primary h) a).finish d f

theorem consumer_law {n} (h : Resident.History n) (a : Axis) (d : OldPair → ℂ) (f : Flags → ℝ) :
    sumRaw (fun r => ∑ t, vecNormSq (Resident.consume h a (Resident.gates _ a) (raw _ r t) d) *
      f r.flag) = vecNormSq d * f (historyFlags h.factory) :=
  Resident.recorded_law h a (Resident.gates h a) d f

/-- Sum over the tagged transcript space. Only retry transcripts have a
second group of overwritten-input and verifier records. -/
noncomputable def recorded (h : History) (a : Axis) (s : OldPair) (d : OldPair → ℂ)
    (f : Port → ℝ) : ℝ :=
  sumRaw (fun r => ∑ t, vecNormSq (run h a s d (.held r t)) * f (.held r t : Record).port) +
  sumRaw (fun r => sumRaw (fun b => ∑ t, vecNormSq (run h a s d (.retried r b t)) *
    f (.retried r b t : Record).port))

theorem recorded_law (h : History) (a : Axis) (s : OldPair) (d : OldPair → ℂ) (f : Port → ℝ) :
    recorded h a s d f = vecNormSq d * f (selected h) := by
  have empty : vecNormSq (0 : Vector) = 0 := by simp [vecNormSq]
  let next (g : Flags) := f (if g.ok then .second else .exhausted)
  have hold (r : Raw) (t : Resident.Readings) : vecNormSq (run h a s d (.held r t)) *
      f (.held r t : Record).port = vecNormSq (Resident.consume (primary h) a (Resident.gates _ a)
        (raw _ r t) d) * (if r.flag.ok then f .first else 0) := by
    cases eq : r.flag.ok <;> simp [run,eq,Record.port,empty]
  have again (r : Raw) : sumRaw (fun b => ∑ t, vecNormSq (run h a s d (.retried r b t)) *
      f (.retried r b t : Record).port) =
      vecNormSq (firstKet h a r d) * (if r.flag.ok then 0 else next (historyFlags h.second)) := by
    cases eq : r.flag.ok
    · simpa only [run,eq,Bool.false_eq_true,ite_false,Record.port,next,reload_mass,backup] using
        consumer_law (backup h) a (reload s (firstKet h a r d)) next
    · simp [run,eq,empty,sumRaw]
  unfold recorded
  simp only [hold,again]
  rw [consumer_law (primary h) a d (fun g => if g.ok then f .first else 0),
    factory_law h a d (fun g => if g.ok then 0 else next (historyFlags h.second))]
  cases eq : (historyFlags h.first).ok <;> simp [primary,selected,decision,eq,next]

end Steane713.Ancilla.Preparation.Outer.Retry
