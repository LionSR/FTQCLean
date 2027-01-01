/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRouted
import FTQCLean.FT.ExRec.Hilbert.Memory.PauliFrame
import FTQCLean.Semantics.CircuitBridge

/-!
# Pauli frames of the circuit with classical control of selected attempts

The locations of a CSS circuit are preparations, controlled-NOTs, measurements and waits, and the
switches of a circuit with selected attempts add an exchange of two qubits. All of them are Pauli
covariant: a Pauli operator after one of their Kraus operators is a Pauli operator before the
Kraus operator of some outcome (Gottesman, Section 6.4: a Clifford gate conjugates Pauli
operators to Pauli operators, and a Pauli operator before a measurement of `Z` or `X` at most
flips its outcome). So every Pauli branch of the circuit with classical control
`CSSTower.SelectCircuit.routedCM` is a Pauli frame times the ideal operator of the circuit, with
the routing chosen by the reported outcomes
(`CSSTower.SelectCircuit.pauliBranch_eq_frame_routedCM`).

## Main statements

* `CSSTower.swap_mul_toMatrix`, `CSSTower.baseKraus_mul_toMatrix`: the exchange of two qubits and
  the Kraus operators of the locations of a CSS circuit are Pauli covariant.
* `CSSTower.SelectCircuit.pauliCovariant_routedCM`: **the circuit with classical control is Pauli
  covariant.**
* `CSSTower.SelectCircuit.pauliBranch_eq_frame_routedCM`: **every Pauli branch of the circuit with
  classical control is a Pauli frame times an ideal operator.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 6.4 and 14.3.3, Definitions 10.1, 14.1; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset Matrix

namespace CSSTower

open HilbertStrip HilbertStrip.CMCircuit HilbertMB.Kit

section Kraus

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The exchange of two qubits is Pauli covariant.** -/
theorem swap_mul_toMatrix (a b : Q) (P : Pauli Q) :
    ∃ P' : Pauli Q,
      Clifford.swap a b * Pauli.toMatrix P = Pauli.toMatrix P' * Clifford.swap a b := by
  by_cases h : a = b
  · subst h
    exact ⟨P, by rw [swap_self, Matrix.one_mul, Matrix.mul_one]⟩
  · rw [Clifford.swap_eq a b h]
    refine ⟨PauliAut.cnot a b h (PauliAut.cnot b a (Ne.symm h) (PauliAut.cnot a b h P)), ?_⟩
    rw [Matrix.mul_assoc, Clifford.cnot_mul_toMatrix a b h, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Clifford.cnot a b), Clifford.cnot_mul_toMatrix b a (Ne.symm h),
      ← Matrix.mul_assoc, Clifford.cnot_mul_toMatrix a b h]
    simp only [Matrix.mul_assoc]

/-- A bit in `F2` is the image of a Boolean. -/
theorem exists_ofBool_eq (b : F2) : ∃ o : Bool, F2.ofBool o = b := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- **A measurement projection is Pauli covariant**, with the outcome shifted. -/
theorem measProj_mul_toMatrix_bool (R : Pauli Q) (m : Bool) (P : Pauli Q) :
    ∃ m' : Bool, Pauli.measProj R (F2.ofBool m) * Pauli.toMatrix P =
      Pauli.toMatrix P * Pauli.measProj R (F2.ofBool m') := by
  obtain ⟨m', hm'⟩ := exists_ofBool_eq (F2.ofBool m + Symp.form P.toSymp R.toSymp)
  exact ⟨m', by rw [FTQCLean.Semantics.measProj_mul_toMatrix, hm']⟩

/-- **A preparation by a measurement and a correction is Pauli covariant**, with the outcome
shifted. -/
theorem corr_measProj_mul_toMatrix (R : Pauli Q) (c : Bool → Pauli Q) (m : Bool) (P : Pauli Q) :
    ∃ (P' : Pauli Q) (m' : Bool),
      Pauli.toMatrix (c m) * Pauli.measProj R (F2.ofBool m) * Pauli.toMatrix P =
        Pauli.toMatrix P' * (Pauli.toMatrix (c m') * Pauli.measProj R (F2.ofBool m')) := by
  obtain ⟨m', hm'⟩ := measProj_mul_toMatrix_bool R m P
  refine ⟨c m * P * (c m')⁻¹, m', ?_⟩
  rw [Matrix.mul_assoc, hm', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, ← map_mul,
    inv_mul_cancel_right]

/-- **The Kraus operators of the locations of a CSS circuit are Pauli covariant**: a Pauli
operator after the Kraus operator of an outcome is a Pauli operator before the Kraus operator of
some outcome. -/
theorem baseKraus_mul_toMatrix (β : Bool) (op : Op Q) (o : (shOf β false op).O) (P : Pauli Q) :
    ∃ (P' : Pauli Q) (o' : (shOf β false op).O),
      baseKraus β op ((shOf β false op).bit o) * Pauli.toMatrix P =
        Pauli.toMatrix P' * baseKraus β op ((shOf β false op).bit o') := by
  cases op with
  | prep q =>
    change Bool at o
    change ∃ (P' : Pauli Q) (o' : Bool), baseKraus β (.prep q) o * Pauli.toMatrix P =
      Pauli.toMatrix P' * baseKraus β (.prep q) o'
    cases β
    · simp only [baseKraus, Bool.false_eq_true, ite_false]
      exact corr_measProj_mul_toMatrix (Pauli.Z q) (fun m => ⟨toF (Pi.single q m), 0, 0⟩) o P
    · simp only [baseKraus, ite_true]
      exact corr_measProj_mul_toMatrix (Pauli.X q) (fun m => ⟨0, toF (Pi.single q m), 0⟩) o P
  | cnot a c h =>
    refine ⟨?_, o, ?_⟩
    · exact if β then PauliAut.cnot c a (Ne.symm h) P else PauliAut.cnot a c h P
    · change baseKraus β (.cnot a c h) false * _ = _ * baseKraus β (.cnot a c h) false
      cases β
      · simp only [baseKraus, Bool.false_eq_true, ite_false]
        exact Clifford.cnot_mul_toMatrix a c h P
      · simp only [baseKraus, ite_true]
        exact Clifford.cnot_mul_toMatrix c a (Ne.symm h) P
  | meas q =>
    change Bool at o
    change ∃ (P' : Pauli Q) (o' : Bool), baseKraus β (.meas q) o * Pauli.toMatrix P =
      Pauli.toMatrix P' * baseKraus β (.meas q) o'
    cases β
    · simp only [baseKraus, Bool.false_eq_true, ite_false]
      obtain ⟨m', hm'⟩ := measProj_mul_toMatrix_bool (Pauli.Z q) o P
      exact ⟨P, m', hm'⟩
    · simp only [baseKraus, ite_true]
      obtain ⟨m', hm'⟩ := measProj_mul_toMatrix_bool (Pauli.X q) o P
      exact ⟨P, m', hm'⟩
  | wait q =>
    refine ⟨P, o, ?_⟩
    change baseKraus β (.wait q) false * _ = _ * baseKraus β (.wait q) false
    simp only [baseKraus, Bool.false_eq_true, ite_false, Matrix.one_mul, Matrix.mul_one]

end Kraus

namespace SelectCircuit

variable {Out : Type} (D : SelectCircuit Out)

/-- **The exchange of a switch is Pauli covariant.** -/
theorem switchOp_mul_toMatrix (c : Choice D.Q D.L) (j : D.L) (P : Pauli D.Q) :
    ∃ P' : Pauli D.Q, D.switchOp c j * Pauli.toMatrix P = Pauli.toMatrix P' * D.switchOp c j := by
  unfold switchOp
  split
  · exact swap_mul_toMatrix _ _ P
  · exact ⟨P, by rw [Matrix.one_mul, Matrix.mul_one]⟩

/-- **The circuit with classical control of a circuit with selected attempts is Pauli
covariant** (Gottesman, Section 6.4). -/
theorem pauliCovariant_routedCM (h2 : 2 ≤ D.prog.length) : (D.routedCM h2).PauliCovariant := by
  intro j m P o
  obtain ⟨P₁, h₁⟩ := D.switchOp_mul_toMatrix (D.choicesOn m) (D.locAt h2 j).1 P
  obtain ⟨P₂, o', h₂⟩ := baseKraus_mul_toMatrix (D.basis (D.locAt h2 j).1) (D.locAt h2 j).2 o P₁
  refine ⟨P₂, o', ?_⟩
  change baseKraus _ _ _ * D.switchOp _ _ * _ = _ * (baseKraus _ _ _ * D.switchOp _ _)
  rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]

/-- **Every Pauli branch of the circuit with classical control is a Pauli frame times an ideal
operator** (Gottesman, Sections 6.4 and 14.3.3): a branch through `l` reporting `o`, with Pauli
operators of the qubits of the faulty locations (at a switch, of the slot qubit and the chosen
qubit), is a Pauli operator after the ideal operator of `l` whose routing follows `o` and whose
instruments give some outcomes `q`. -/
theorem pauliBranch_eq_frame_routedCM (h2 : 2 ≤ D.prog.length)
    {F : Finset (Fin (D.prog.length - 2 + 2))} (l : List (Fin (D.prog.length - 2 + 2)))
    (m : D.L → Bool) (o : (D.routedCM h2).OPath l) {t : Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (ht : t ∈ (D.routedCM h2).branchSet F
      (fun x m => PauliLift.pauliMats (D.routedBlk h2 x m)) l m o) :
    ∃ (P : Pauli D.Q) (q : (D.routedCM h2).OPath l),
      t = Pauli.toMatrix P * (D.routedCM h2).gatePath l m o q :=
  pauliBranch_eq_frame (D.pauliCovariant_routedCM h2) l m o ht

end SelectCircuit

end CSSTower
