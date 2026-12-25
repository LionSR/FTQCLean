/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePauliReduction

/-!
# Physical Pauli waits on the resident data lane

Every half-round has nineteen data waits during preparation, one at conversion,
one at the unused coupling slot, and one during ancilla readout. The disabled
coupling precedes the enabled coupling exactly when the backup bank is selected.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.Layout
open Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

inductive Clock
  | factory (k : Fin 19)
  | convert | disabled | read
  deriving DecidableEq, Fintype

def Clock.site (w : Clock) (j : Wire) : Layout.Site := match w with
  | .factory k => .factoryWait k j
  | .convert => .convert .data j
  | .disabled => .disabledWait .data j
  | .read => .read .data j

theorem Clock.address_injective : Function.Injective (fun p : Clock × Wire => p.1.site p.2) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ eq
  cases k <;> cases l <;> simp_all [Clock.site]

theorem wait_count : Fintype.card (ThreeRound.Position × Axis × Clock × Wire) = 924 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  decide

def early (backup : Bool) : List Clock :=
  (List.finRange 19).map Clock.factory ++ [.convert] ++ (if backup then [.disabled] else [])

def late (backup : Bool) : List Clock := (if backup then [] else [.disabled]) ++ [.read]

theorem clocks_once : ∀ (b : Bool) (k : Clock), ((early b ++ late b).count k) = 1 := by decide

theorem chronology : ∀ (b : Bool) (j : Wire),
    (∀ k ∈ early b, (k.site j).clock b < (Layout.Site.enabled j).clock b) ∧
      (∀ k ∈ late b, (Layout.Site.enabled j).clock b < (k.site j).clock b) := by decide

abbrev Waits := Clock → Label

/-- Multiplication on the left follows physical time, including Pauli phases. -/
def accumulate (w : Waits) (cs : List Clock) (P : Pauli Wire) : Pauli Wire :=
  cs.foldl (fun cur k => pauli (w k) * cur) P

noncomputable def clockRun (w : Waits) (cs : List Clock) (d : Ket) : Ket :=
  cs.foldl (fun x k => (piKronecker fun i => localMatrix ((w k).1 i) ((w k).2 i)) *ᵥ x) d

theorem clock_run (w : Waits) (cs : List Clock) (P : Pauli Wire) (d : Ket) :
    clockRun w cs (act P d) = act (accumulate w cs P) d := by
  induction cs generalizing P with
  | nil => rfl
  | cons k cs ih =>
    simpa only [clockRun, accumulate, List.foldl_cons, columns_matrix, act_mul, act] using
      ih (pauli (w k) * P)

structure Half where
  detector : Detector
  waits : Waits

def Half.backup (h : Half) : Bool := !accepts (h.detector false).1

private theorem verifier_coset (v : Label) (m : Word) (nz : verifier v m ≠ 0) : m - v.1 ∈ S := by
  by_contra out
  apply nz
  change ∑ y : Word, Pauli.toMatrix (pauli v) m y * zeroKet y = 0
  apply sum_eq_zero
  intro y _
  by_cases eq : m = y + v.1
  · have eq' : m - v.1 = y := sub_eq_iff_eq_add.mpr eq
    rw [← eq', zeroKet_apply, ite_eq_right out, mul_zero]
  · simp [Pauli.toMatrix_apply, pauli, xz, eq]

theorem port_of_primary (h : Half) (r : HalfRaw) (nz : verifier (h.detector false) r.1 ≠ 0) :
    (halfRecord r).port = h.backup := by
  have mem := verifier_coset (h.detector false) r.1 nz
  have iff : r.1 ∈ S ↔ (h.detector false).1 ∈ S := by
    constructor
    · intro hm
      simpa using S.sub_mem hm mem
    · intro hv
      simpa using S.add_mem mem hv
  change (!accepts r.1) = !accepts (h.detector false).1
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simpa only [accepts_iff] using iff

theorem port_eq (h : Half) (r : HalfRaw) (nz : factor h.detector r ≠ 0) :
    (halfRecord r).port = h.backup :=
  port_of_primary h r (left_ne_zero_of_mul (left_ne_zero_of_mul nz))

def Half.seen (h : Half) (P : Pauli Wire) := accumulate h.waits (early h.backup) P

def Half.out (h : Half) (P : Pauli Wire) := accumulate h.waits (late h.backup) (h.seen P)

def Half.report (h : Half) (a : Axis) (P : Pauli Wire) : Report :=
  Syndrome.report (component a (h.seen P).x (h.seen P).z)

noncomputable def Half.amp (h : Half) (a : Axis) (P : Pauli Wire) (r : HalfRaw) : ℂ :=
  halfAmp h.detector (h.report a P) r

/-- Operator of the raw branch. The actual record selects the coupling order. -/
noncomputable def Half.branch (h : Half) (a : Axis) (r : HalfRaw) : CNOT.EndBlock :=
  ((Pauli.toMatrix (accumulate h.waits (late (halfRecord r).port) 1)).mulVecLin).comp
    ((half h.detector a r).comp
      ((Pauli.toMatrix (accumulate h.waits (early (halfRecord r).port) 1)).mulVecLin))

theorem accumulate_mul (w : Waits) (cs : List Clock) (Q P : Pauli Wire) :
    accumulate w cs (Q * P) = accumulate w cs Q * P := by
  induction cs generalizing Q with
  | nil => rfl
  | cons c cs ih => simpa only [accumulate, List.foldl_cons, mul_assoc] using ih (pauli (w c) * Q)

theorem accumulate_one (w : Waits) (cs : List Clock) (P : Pauli Wire) :
    accumulate w cs 1 * P = accumulate w cs P := by rw [← accumulate_mul, one_mul]

theorem half_hardware (h : Half) (a : Axis) (r : HalfRaw) (d : Ket) :
    h.branch a r d = clockRun h.waits (late (halfRecord r).port)
      (physicalHalf h.detector a r (clockRun h.waits (early (halfRecord r).port) d)) := by
  have run (cs : List Clock) (v : Ket) : clockRun h.waits cs v = act (accumulate h.waits cs 1) v :=
    by simpa only [act, map_one, one_mulVec] using clock_run h.waits cs 1 v
  rw [run, run, half_physical]
  rfl

theorem half_pauli (f : Detector) (a : Axis) (r : HalfRaw) (P : Pauli Wire) {d : Ket}
    (hd : d ∈ code.codeSpace) : half f a r (act P d) =
      halfAmp f (Syndrome.report (component a P.x P.z)) r • act P d := by
  rw [act_normal P, map_smul, smul_comm]
  exact congrArg (_ • ·) (half_shift f a r (P.x,P.z) hd)

theorem half_transfer (h : Half) (a : Axis) (r : HalfRaw) (P : Pauli Wire) {d : Ket}
    (hd : d ∈ code.codeSpace) :
    h.branch a r (act P d) = h.amp a P r • act (h.out P) d := by
  by_cases nz : factor h.detector r = 0
  · simp [Half.branch, half, nz, Half.amp, halfAmp]
  · simp only [Half.branch, LinearMap.comp_apply, Matrix.mulVecLin_apply, port_eq h r nz]
    change act _ (half _ _ _ (act _ (act P d))) = _
    rw [← act_mul, accumulate_one, half_pauli _ _ _ _ hd]
    change Pauli.toMatrix _ *ᵥ (_ • _) = _
    rw [mulVec_smul]
    apply congrArg (h.amp a P r • ·)
    change act _ (act (h.seen P) d) = _
    rw [← act_mul, accumulate_one]
    rfl

end Steane713.Syndrome.WaitHistory
