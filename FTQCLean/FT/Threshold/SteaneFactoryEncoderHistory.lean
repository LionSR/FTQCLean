/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneFactoryHistory

/-! # Normalize the physical noisy zero encoders on both resident banks -/

open Matrix Finset QuantumCircuit Steane713.Ancilla.QIC Steane713.Syndrome
open Steane713.Syndrome.PauliHistory

namespace Steane713.Ancilla.FactoryHistory

def hFrame (P : Pauli Wire) := PauliAut.hadamard 3 (PauliAut.hadamard 5 (PauliAut.hadamard 6 P))

private theorem pivots_matrix : hadamards =
    Clifford.hadamard (3 : Wire) * (Clifford.hadamard 5 * Clifford.hadamard 6) := by
  unfold hadamards Clifford.hadamard
  simp only [Qubit.onSite_eq_piKronecker]
  rw [piKronecker_mul, piKronecker_mul]
  congr 1
  funext j
  fin_cases j <;> simp [pivots, Function.update_of_ne]

theorem h_transport (P : Pauli Wire) (u : Ket) :
    hadamards *ᵥ act P u = act (hFrame P) (hadamards *ᵥ u) := by
  have step (j : Wire) (P : Pauli Wire) (u : Ket) :
      Clifford.hadamard j *ᵥ act P u = act (PauliAut.hadamard j P) (Clifford.hadamard j *ᵥ u) := by
    simp only [act, mulVec_mulVec, Clifford.hadamard_mul_toMatrix]
  simp only [pivots_matrix, ← mulVec_mulVec, step, hFrame]

def cxFrame (n : Fin 9) := PauliAut.cnot (pair n).1 (pair n).2 (distinct n)

noncomputable def cxMatrix (n : Fin 9) := Clifford.cnot (pair n).1 (pair n).2

theorem cx_transport (n : Fin 9) (P : Pauli Wire) (u : Ket) :
    cxMatrix n *ᵥ act P u = act (cxFrame n P) (cxMatrix n *ᵥ u) := by
  simp only [cxMatrix, act, mulVec_mulVec, cxFrame, Clifford.cnot_mul_toMatrix _ _ (distinct n)]

def afterCX (h : History) (b : Bool) (ns : List (Fin 9)) (P : Pauli Wire) :=
  ns.foldl (fun q n => h.frame (.encoder n) b * cxFrame n q) P

noncomputable def idealCX (ns : List (Fin 9)) (u : Ket) :=
  ns.foldl (fun v n => cxMatrix n *ᵥ v) u

noncomputable def cxClocks (h : History) (ns : List (Fin 9)) :=
  ns.flatMap fun n => [CXclock (pair n),h.insert (.encoder n)]

theorem cx_clocks (h : History) (ns : List (Fin 9)) (P Q : Pauli Wire) (u v : Ket) :
    Runs (cxClocks h ns) (product (act P u) (act Q v))
      (product (act (afterCX h false ns P) (idealCX ns u))
        (act (afterCX h true ns Q) (idealCX ns v))) := by
  induction ns generalizing P Q u v with
  | nil => exact Runs.nil _
  | cons n ns ih =>
    apply Runs.cons
    · intro i
      have step := regional_run (pins (pair n)) (localCNOT (pair n)) (localCNOT (pair n))
        (act P u) (act Q v) i
      rw [place_localCNOT _ (distinct n)] at step
      change _ = product (cxMatrix n *ᵥ act P u) (cxMatrix n *ᵥ act Q v)
      exact step
    apply Runs.cons
    · intro i
      exact insert_product h (.encoder n) _ _ i
    simp only [cx_transport, ← act_mul]
    exact ih _ _ _ _

def encoderFrame (h : History) (b : Bool) := afterCX h b (List.finRange 9)
  (h.frame .hadamard b * hFrame (h.frame .prep b))

noncomputable def encoderClocks (h : History) :=
  h.insert .prep :: Hclock :: h.insert .hadamard :: cxClocks h (List.finRange 9)

theorem encoder_normal (h : History) :
    Runs (encoderClocks h) (product vacuum vacuum)
      (product (act (encoderFrame h false) zeroKet) (act (encoderFrame h true) zeroKet)) := by
  have output : idealCX (List.finRange 9) (hadamards *ᵥ vacuum) = zeroKet := by
    have eq : (List.finRange 9).map pair = encoderGates := rfl
    rw [← encoder_ideal, ← physical_cnots _ cnots_distinct, ← eq, List.foldl_map]
    simp only [vacuum, mulVec_single_one, idealCX, cxMatrix]
  apply Runs.cons (insert_product h .prep vacuum vacuum)
  apply Runs.cons (Hclock_run _ _)
  apply Runs.cons (insert_product h .hadamard _ _)
  simp only [h_transport, ← act_mul]
  simpa only [output, encoderFrame] using cx_clocks h (List.finRange 9)
    (h.frame .hadamard false * hFrame (h.frame .prep false))
    (h.frame .hadamard true * hFrame (h.frame .prep true))
    (hadamards *ᵥ vacuum) (hadamards *ᵥ vacuum)

end Steane713.Ancilla.FactoryHistory
