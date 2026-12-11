/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneFactoryEncoderHistory

/-! # Normalize physical candidate–verifier faults through the seven check CNOTs -/

open Matrix Finset QuantumCircuit Steane713.Ancilla.QIC Steane713.Syndrome
open Steane713.Syndrome.CNOT Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)

namespace Steane713.Ancilla.FactoryHistory

abbrev JointPauli := Pauli (Bool × Wire)

noncomputable def checkMatrix (i : Wire) := Clifford.cnot (false,i) (true,i)

def checkFrame (i : Wire) := PauliAut.cnot (false,i) (true,i) (by simp)

theorem check_cells (i : Wire) (u : State) : couple {i} (cells u) = cells (checkMatrix i *ᵥ u) := by
  funext p
  change u _ = (Clifford.cnot (false,i) (true,i) *ᵥ u) _
  rw [GateTeleportation.cnot_mulVec_apply (by simp)]
  apply congrArg u
  funext ⟨b,j⟩
  by_cases eq : j = i <;> cases b <;>
    simp [flipAt, eq, cx, Function.update_of_ne]

theorem check_transport (i : Wire) (P : JointPauli) (u : State) :
    checkMatrix i *ᵥ acted P u = acted (checkFrame i P) (checkMatrix i *ᵥ u) := by
  simp only [checkMatrix, acted, mulVec_mulVec,
    Clifford.cnot_mul_toMatrix (false,i) (true,i) (by simp),
    checkFrame]

def afterChecks (h : History) (ls : List Wire) (P : JointPauli) :=
  ls.foldl (fun q i => joined h (.check i) * checkFrame i q) P

noncomputable def idealChecks (ls : List Wire) (u : State) :=
  ls.foldl (fun v i => checkMatrix i *ᵥ v) u

noncomputable def checkClocks (h : History) : List Wire → List Clock
  | [] => []
  | i :: ls => checkClock i :: h.insert (.check i) :: checkClocks h ls

private theorem idealChecks_cons (i : Wire) (ls : List Wire) (u : State) :
    idealChecks (i :: ls) u = idealChecks ls (checkMatrix i *ᵥ u) := by
  rw [idealChecks, idealChecks, List.foldl_cons]

private theorem afterChecks_cons (h : History) (i : Wire) (ls : List Wire) (P : JointPauli) :
    afterChecks h (i :: ls) P = afterChecks h ls (joined h (.check i) * checkFrame i P) := by
  rw [afterChecks, afterChecks, List.foldl_cons]

private theorem checkClocks_cons (h : History) (i : Wire) (ls : List Wire) :
    checkClocks h (i :: ls) = checkClock i :: h.insert (.check i) :: checkClocks h ls := rfl

theorem clean_checks (ls : List Wire) (u : State) :
    Runs (ls.map checkClock) (cells u) (cells (idealChecks ls u)) := by
  induction ls generalizing u with
  | nil => exact Runs.nil _
  | cons i ls ih =>
    rw [List.map_cons, idealChecks_cons]
    exact Runs.cons (fun k => (checkClock_run i _ k).trans (check_cells i _)) (ih _)

theorem noisy_checks (h : History) (ls : List Wire) (P : JointPauli) (u : State) :
    Runs (checkClocks h ls) (cells (acted P u))
      (cells (acted (afterChecks h ls P) (idealChecks ls u))) := by
  induction ls generalizing P u with
  | nil => exact Runs.nil _
  | cons i ls ih =>
    rw [checkClocks_cons, afterChecks_cons, idealChecks_cons]
    apply Runs.cons (fun k => (checkClock_run i _ k).trans (check_cells i _))
    rw [check_transport]
    apply Runs.cons (insert_cells h (.check i) _)
    rw [show ∀ (A B : JointPauli) (v : State), acted A (acted B v) = acted (A*B) v from
      fun A B v => by simp [acted, mulVec_mulVec]]
    exact ih (joined h (.check i) * checkFrame i P) (checkMatrix i *ᵥ u)

def ordered := List.finRange 7

theorem clean_output : idealChecks ordered (tensorBlock zeroKet zeroKet) =
    tensorBlock zeroKet zeroKet := by
  let u := tensorBlock zeroKet zeroKet
  have native := checks_run univ (product zeroKet zeroKet)
  simp only [checks, Fin.sort_univ] at native
  have eq : cells (idealChecks ordered u) = cells u :=
    ((clean_checks ordered u (scheduleIndex _)).symm.trans ((native (scheduleIndex _)).trans
      couple_ideal))
  exact (repack_cells _).symm.trans ((congrArg repack eq).trans (repack_cells _))

def finalFrame (h : History) : JointPauli :=
  joined h .read * afterChecks h ordered (Gadget.twoBlockPauli (encoderFrame h false,
    encoderFrame h true))

noncomputable def body (h : History) := encoderClocks h ++ checkClocks h ordered ++ [h.insert .read]

def timeline := [.prep, .hadamard] ++ (List.finRange 9).map Tick.encoder ++
  ordered.map Tick.check ++ [.read]

theorem timeline_exact : timeline.map Tick.number = List.range 19 ∧
    ∀ t : Tick, timeline.count t = 1 := by decide +kernel

/-- The extra nineteen QICLean factors implement the insertion *at* each tick;
the physical address type and its charge set still use the nineteen-tick layout. -/
theorem body_length (h : History) : (body h).length + 2 = 19 + timeline.length := by rfl

theorem body_run (h : History) :
    Runs (body h) (product vacuum vacuum) (cells (acted (finalFrame h)
      (tensorBlock zeroKet zeroKet))) := by
  let E := Gadget.twoBlockPauli (encoderFrame h false, encoderFrame h true)
  let u := tensorBlock zeroKet zeroKet
  have enc : Runs (encoderClocks h) (product vacuum vacuum) (cells (acted E u)) := by
    change Runs _ _ (cells ((errorOp _ _) (tensorBlock _ _)))
    rw [error_product, cells_product]
    exact encoder_normal h
  apply (enc.append (noisy_checks h ordered E u)).append
  change Runs [h.insert .read] (cells (acted _ (idealChecks ordered (tensorBlock _ _)))) _
  rw [clean_output]
  apply Runs.cons (insert_cells h .read _)
  simpa only [finalFrame, E, u, acted, map_mul, mulVec_mulVec] using
    Runs.nil (cells (acted (finalFrame h) u))

end Steane713.Ancilla.FactoryHistory
