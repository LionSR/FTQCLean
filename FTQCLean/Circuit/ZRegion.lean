/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.ZBack

/-!
# Detecting regions of `Z`-type parities in circuits with Hadamard gates

A detector of a syndrome-extraction circuit is a parity of outcomes. Pulled back to an earlier time,
it is a Pauli operator, its *detecting region*; a fault flips the detector exactly when it
anticommutes with the region at its time (Delfosse–Paetznick `2304.05943v2`, Proposition 1).

`Circuit/ZBack.lean` computes regions in circuits of `CNOT` gates. Real circuits also contain
Hadamard gates, on the ancillas of the `X`-checks. If the region of a `Z`-type parity vanishes on
every qubit at the time a Hadamard gate acts on it, the region is `Z`-type at all times. This file
proves the pull-back rule for such parities.

A parity is given by `u : ι → F2`: it contains the outcome of `Z` on the qubit `q` if `u q = 1`.

## Main definitions

* `FlatCircuit.parityMask u c`: the outcomes in the parity.
* `FlatCircuit.zRegion u c`: the detecting region at the start of `c`.
* `FlatCircuit.ZClosed u c`: the region vanishes under every Hadamard gate, and all measurements
  are of `Z` type.

## Main statements

* `FlatCircuit.parityMask_dotProduct_pauliFlipVec`: a fault `E` before step `s` flips the parity
  iff `E.x ⬝ᵥ zRegion u (c.drop s) = 1`.
-/

open Matrix

namespace FlatCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The outcomes in the parity given by `u`: a measurement of `Z^v` is included if
`u ⬝ᵥ v = 1`. -/
def parityMask (u : ι → F2) (c : FlatCircuit ι) : Fin c.numMeas → F2 :=
  fun m => u ⬝ᵥ (c.measPauli m).z

/-- The detecting region, at the start of the circuit, of the parity given by `u`. -/
def zRegion (u : ι → F2) : FlatCircuit ι → (ι → F2)
  | [] => 0
  | .gate g :: c => (CircuitInstr.gate g).zInstr (zRegion u c)
  | .mpp P :: c => zRegion u c + (u ⬝ᵥ P.z) • P.z

/-- The region of the parity `u` vanishes on the qubit of every Hadamard gate, the other gates are
`CNOT` and Pauli gates, and every measurement is of `Z` type. -/
def ZClosed (u : ι → F2) : FlatCircuit ι → Prop
  | [] => True
  | .gate (.H q) :: c => zRegion u c q = 0 ∧ ZClosed u c
  | .gate g :: c => (CircuitInstr.gate g).IsZInstr ∧ ZClosed u c
  | .mpp P :: c => P.x = 0 ∧ ZClosed u c

omit [Fintype ι] in
@[simp] theorem zInstr_H (q : ι) (v : ι → F2) :
    (CircuitInstr.gate (.H q)).zInstr v = v := rfl

/-- One step of the pull-back: for a fault `E` before an instruction, the image of `E` after it
anticommutes with `Z^v` iff `E` anticommutes with the pull-back of `Z^v`. -/
theorem _root_.CircuitInstr.x_toPauliAut_dotProduct {instr : CircuitInstr ι}
    {v : ι → F2} (h : instr.IsZInstr ∨ ∃ q, instr = .gate (.H q) ∧ v q = 0) (E : Pauli ι) :
    (instr.toPauliAut E).x ⬝ᵥ v = E.x ⬝ᵥ instr.zInstr v := by
  rcases h with h | ⟨q, rfl, hq⟩
  · have h1 := PauliAut.form_toSymp_apply (instr.toPauliAut)⁻¹ (instr.toPauliAut E)
      (Pauli.ofZ v : Pauli ι)
    rw [PauliAut.inv_apply_apply, CircuitInstr.toSymp_toPauliAut_inv_ofZ h v, form_toSymp_ofZ,
      form_toSymp_ofZ] at h1
    exact h1.symm
  · rw [zInstr_H]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = q
    · subst hi; simp [hq]
    · congr 1
      change (Pauli.hadamardFun q E).x i = E.x i
      simp [Pauli.hadamardFun, hi]

theorem cliffordBetween_cons_zero (instr : CircuitInstr ι) (c : FlatCircuit ι) (t : ℕ) :
    cliffordBetween (instr :: c) 0 (t + 1) = cliffordBetween c 0 t * instr.toPauliAut := by
  simp [cliffordPrefix]

theorem cliffordBetween_cons_succ (instr : CircuitInstr ι) (c : FlatCircuit ι) (s t : ℕ) :
    cliffordBetween (instr :: c) (s + 1) (t + 1) = cliffordBetween c s t := by
  simp [cliffordBetween, cliffordPrefix, mul_assoc]

/-- The flip of a later measurement by a fault in front of the first instruction. -/
theorem flip_cons_zero (instr : CircuitInstr ι) (c : FlatCircuit ι) (E Q : Pauli ι) (t : ℕ) :
    (if 0 ≤ t + 1 then Symp.form (cliffordBetween (instr :: c) 0 (t + 1) E).toSymp Q.toSymp
      else 0) =
    if 0 ≤ t then Symp.form (cliffordBetween c 0 t (instr.toPauliAut E)).toSymp Q.toSymp
      else 0 := by
  rw [cliffordBetween_cons_zero, PauliAut.mul_apply]
  simp only [Nat.zero_le, ite_true]

/-- The flip of a later measurement by a fault behind the first instruction. -/
theorem flip_cons_succ (instr : CircuitInstr ι) (c : FlatCircuit ι) (E Q : Pauli ι) (s t : ℕ) :
    (if s + 1 ≤ t + 1 then
      Symp.form (cliffordBetween (instr :: c) (s + 1) (t + 1) E).toSymp Q.toSymp else 0) =
    if s ≤ t then Symp.form (cliffordBetween c s t E).toSymp Q.toSymp else 0 := by
  rw [cliffordBetween_cons_succ]
  simp only [Nat.add_le_add_iff_right]

theorem pauliFlipVec_cons_gate_zero (g : CliffordGate ι) (c : FlatCircuit ι) (E : Pauli ι)
    (m : Fin c.numMeas) :
    pauliFlipVec (.gate g :: c) 0 E m = pauliFlipVec c 0 (g.toPauliAut E) m :=
  flip_cons_zero (.gate g) c E (c.measPauli m) (c.measStep m).val

theorem pauliFlipVec_cons_gate_succ (g : CliffordGate ι) (c : FlatCircuit ι)
    (s : Fin (c.length + 1)) (E : Pauli ι) (m : Fin c.numMeas) :
    pauliFlipVec (.gate g :: c) s.succ E m = pauliFlipVec c s E m :=
  flip_cons_succ (.gate g) c E (c.measPauli m) s.val (c.measStep m).val

theorem pauliFlipVec_cons_mpp_zero_succ (P : Pauli ι) (c : FlatCircuit ι) (E : Pauli ι)
    (m : Fin c.numMeas) :
    pauliFlipVec (.mpp P :: c) 0 E m.succ = pauliFlipVec c 0 E m :=
  flip_cons_zero (.mpp P) c E (c.measPauli m) (c.measStep m).val

theorem pauliFlipVec_cons_mpp_succ_succ (P : Pauli ι) (c : FlatCircuit ι)
    (s : Fin (c.length + 1)) (E : Pauli ι) (m : Fin c.numMeas) :
    pauliFlipVec (.mpp P :: c) s.succ E m.succ = pauliFlipVec c s E m :=
  flip_cons_succ (.mpp P) c E (c.measPauli m) s.val (c.measStep m).val

/-- **A fault flips a `Z`-type parity iff it anticommutes with the detecting region** at the time of
the fault. -/
theorem parityMask_dotProduct_pauliFlipVec (u : ι → F2) (c : FlatCircuit ι) (hc : ZClosed u c)
    (s : Fin (c.length + 1)) (E : Pauli ι) :
    parityMask u c ⬝ᵥ c.pauliFlipVec s E = E.x ⬝ᵥ zRegion u (c.drop s) := by
  induction c generalizing E with
  | nil =>
    have h : E.x ⬝ᵥ zRegion u (([] : FlatCircuit ι).drop s) = 0 := by simp [zRegion]
    rw [h]
    exact Fin.sum_univ_zero _
  | cons instr c ih =>
    rcases instr with g | P
    · have hc' : ZClosed u c := by cases g <;> exact hc.2
      have hg : (CircuitInstr.gate g).IsZInstr ∨
          ∃ q, CircuitInstr.gate g = .gate (.H q) ∧ zRegion u c q = 0 := by
        cases g with
        | H q => exact Or.inr ⟨q, rfl, hc.1⟩
        | S q => exact hc.1.elim
        | CNOT a b hab => exact Or.inl hc.1
        | CZ a b hab => exact hc.1.elim
        | pauli Q => exact Or.inl hc.1
      refine Fin.cases ?_ (fun s => ?_) s
      · refine (Finset.sum_congr rfl fun m _ => congrArg _
          (pauliFlipVec_cons_gate_zero g c E m)).trans ?_
        exact (ih hc' 0 _).trans (CircuitInstr.x_toPauliAut_dotProduct hg E)
      · refine (Finset.sum_congr rfl fun m _ => congrArg _
          (pauliFlipVec_cons_gate_succ g c s E m)).trans ?_
        exact ih hc' s E
    · refine Fin.cases ?_ (fun s => ?_) s
      · have h0 : pauliFlipVec (.mpp P :: c) 0 E (0 : Fin (numMeas c + 1)) = E.x ⬝ᵥ P.z := by
          have hP : P.toSymp = (Pauli.ofZ P.z : Pauli ι).toSymp := by
            funext i
            rcases i with i | i
            · exact congrFun hc.1 i
            · rfl
          simp only [pauliFlipVec, measStep_cons_mpp_zero, measPauli_cons_mpp_zero]
          simp [hP, form_toSymp_ofZ]
        change ∑ m : Fin (numMeas c + 1), _ = _
        rw [Fin.sum_univ_succ, h0]
        simp only [pauliFlipVec_cons_mpp_zero_succ]
        have := ih hc.2 0 E
        change ∑ m, parityMask u c m * _ = _ at this
        change u ⬝ᵥ P.z * (E.x ⬝ᵥ P.z) + ∑ m, parityMask u c m * _ = E.x ⬝ᵥ (_ + _)
        rw [this, dotProduct_add, dotProduct_smul, smul_eq_mul, add_comm]
        rfl
      · have h0 : pauliFlipVec (.mpp P :: c) s.succ E (0 : Fin (numMeas c + 1)) = 0 := by
          simp [pauliFlipVec]
        change ∑ m : Fin (numMeas c + 1), _ = _
        rw [Fin.sum_univ_succ, h0, mul_zero, zero_add]
        simp only [pauliFlipVec_cons_mpp_succ_succ]
        exact ih hc.2 s E

end FlatCircuit
