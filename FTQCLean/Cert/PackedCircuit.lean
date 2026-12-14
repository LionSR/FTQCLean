/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.Checker

/-!
# Packed stabilizer circuits and their Detector Error Models

A packed circuit is a list of instructions on qubits `0, …, n - 1`: Hadamard gates, controlled-NOT
gates and Pauli product measurements, with every Pauli operator a pair of bitmasks. It denotes the
flat circuit `circuit n l` of `FTQCLean.Circuit.Dem`. A packed fault model lists the fault
mechanisms as quadruples (step, `x` mask, `z` mask, readout-flip mask).

The forward propagation of a packed Pauli fault through a packed circuit (`flips`) computes the
measurement-flip vector of the fault exactly: `pauliFlipVec_circuit` identifies it with
`FlatCircuit.pauliFlipVec`. So the packed check and observable matrices `demH`, `demL`, defined by
this computation, are the Detector Error Model of the circuit (`bridge`), and
`faultMinWt_eq_of_certs` reduces the exact fault distance of a concrete circuit to the kernel
checkers `checkDistLower` and `checkUpperBound` of `FTQCLean.Cert.Checker`.

## Main definitions

* `Instr`, `circuit`: packed instructions and the flat circuit they denote.
* `faultModel`, `detectorData`: the fault model and the detectors of packed data.
* `flips`: forward propagation of a packed fault to its measurement-flip mask.
* `demH`, `demL`: the packed Detector Error Model.

## Main statements

* `pauliFlipVec_circuit`: `flips` computes `FlatCircuit.pauliFlipVec`.
* `bridge`: the packed matrices are the Detector Error Model, as a `DistBridge`.
* `faultMinWt_eq_of_certs`, `le_faultMinWt_of_checkDistLower`, `faultMinWt_le_of_checkUpperBound`:
  fault distances of packed circuits from the kernel checkers.
-/

open Matrix

namespace FTQCLean.Cert.Packed

/-! ### Cons lemmas for `FlatCircuit.pauliFlipVec` -/

section Cons

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cliffordPrefix_cons_succ (i : CircuitInstr ι) (c : FlatCircuit ι) (k : ℕ) :
    FlatCircuit.cliffordPrefix (i :: c) (k + 1) = c.cliffordPrefix k * i.toPauliAut := by
  simp [FlatCircuit.cliffordPrefix, List.take_succ_cons]

theorem cliffordBetween_cons_succ (i : CircuitInstr ι) (c : FlatCircuit ι) (t k : ℕ) :
    FlatCircuit.cliffordBetween (i :: c) (t + 1) (k + 1) = c.cliffordBetween t k := by
  simp only [FlatCircuit.cliffordBetween, cliffordPrefix_cons_succ, mul_inv_rev]
  group

theorem cliffordBetween_cons_zero (i : CircuitInstr ι) (c : FlatCircuit ι) (k : ℕ) :
    FlatCircuit.cliffordBetween (i :: c) 0 (k + 1) = c.cliffordBetween 0 k * i.toPauliAut := by
  simp [cliffordPrefix_cons_succ]

theorem pauliFlipVec_gate_succ (g : CliffordGate ι) (c : FlatCircuit ι) (t : ℕ)
    (ht : t + 1 < c.length + 2) (E : Pauli ι) (m : Fin c.numMeas) :
    FlatCircuit.pauliFlipVec (.gate g :: c) ⟨t + 1, ht⟩ E m =
      c.pauliFlipVec ⟨t, by simpa using ht⟩ E m := by
  simp only [FlatCircuit.pauliFlipVec, FlatCircuit.measStep_cons_gate, Fin.val_succ,
    FlatCircuit.measPauli_cons_gate, Nat.add_le_add_iff_right, cliffordBetween_cons_succ]

theorem pauliFlipVec_gate_zero (g : CliffordGate ι) (c : FlatCircuit ι)
    (E : Pauli ι) (m : Fin c.numMeas) :
    FlatCircuit.pauliFlipVec (.gate g :: c) 0 E m =
      c.pauliFlipVec 0 (g.toPauliAut E) m := by
  simp only [FlatCircuit.pauliFlipVec, FlatCircuit.measStep_cons_gate, Fin.val_succ,
    FlatCircuit.measPauli_cons_gate, Fin.val_zero, zero_le, if_true, cliffordBetween_cons_zero,
    PauliAut.mul_apply, CircuitInstr.toPauliAut_gate]

theorem pauliFlipVec_mpp_succ_zero (P : Pauli ι) (c : FlatCircuit ι) (t : ℕ)
    (ht : t + 1 < c.length + 2) (E : Pauli ι) :
    FlatCircuit.pauliFlipVec (.mpp P :: c) ⟨t + 1, ht⟩ E 0 = 0 := by
  simp [FlatCircuit.pauliFlipVec]

theorem pauliFlipVec_mpp_succ_succ (P : Pauli ι) (c : FlatCircuit ι) (t : ℕ)
    (ht : t + 1 < c.length + 2) (E : Pauli ι) (m : Fin c.numMeas) :
    FlatCircuit.pauliFlipVec (.mpp P :: c) ⟨t + 1, ht⟩ E m.succ =
      c.pauliFlipVec ⟨t, by simpa using ht⟩ E m := by
  simp only [FlatCircuit.pauliFlipVec, FlatCircuit.measStep_cons_mpp_succ, Fin.val_succ,
    FlatCircuit.measPauli_cons_mpp_succ, Nat.add_le_add_iff_right, cliffordBetween_cons_succ]

theorem pauliFlipVec_mpp_zero_zero (P : Pauli ι) (c : FlatCircuit ι) (E : Pauli ι) :
    FlatCircuit.pauliFlipVec (.mpp P :: c) 0 E 0 = Symp.form E.toSymp P.toSymp := by
  simp [FlatCircuit.pauliFlipVec]

theorem pauliFlipVec_mpp_zero_succ (P : Pauli ι) (c : FlatCircuit ι) (E : Pauli ι)
    (m : Fin c.numMeas) :
    FlatCircuit.pauliFlipVec (.mpp P :: c) 0 E m.succ = c.pauliFlipVec 0 E m := by
  simp only [FlatCircuit.pauliFlipVec, FlatCircuit.measStep_cons_mpp_succ, Fin.val_succ,
    FlatCircuit.measPauli_cons_mpp_succ, Fin.val_zero, zero_le, if_true,
    cliffordBetween_cons_zero, PauliAut.mul_apply, CircuitInstr.toPauliAut_mpp,
    PauliAut.one_apply]

end Cons

/-! ### Packed Paulis and instructions -/

/-- The Pauli operator on `n` qubits with `x` and `z` bitmasks `x`, `z` and trivial phase. -/
def pauliOf (n x z : ℕ) : Pauli (Fin n) :=
  Pauli.ofSymp (Symp.mk (vecOfMask n x) (vecOfMask n z))

@[simp] theorem pauliOf_x (n x z : ℕ) : (pauliOf n x z).x = vecOfMask n x := rfl

@[simp] theorem pauliOf_z (n x z : ℕ) : (pauliOf n x z).z = vecOfMask n z := rfl

/-- A packed instruction on qubits `0, …, n - 1`. -/
inductive Instr where
  /-- The Hadamard gate on qubit `j`. -/
  | h (j : ℕ) : Instr
  /-- The controlled-NOT with control `c` and target `t`. -/
  | cx (c t : ℕ) : Instr
  /-- The measurement of the Pauli operator with bitmasks `x`, `z`. -/
  | meas (x z : ℕ) : Instr
  deriving DecidableEq

/-- The Hadamard gate on qubit `j`, or the identity if `n ≤ j`. -/
def hGate (n j : ℕ) : CliffordGate (Fin n) :=
  if hj : j < n then .H ⟨j, hj⟩ else .pauli 1

/-- The controlled-NOT `c → t`, or the identity unless `c`, `t` are distinct qubits. -/
def cxGate (n c t : ℕ) : CliffordGate (Fin n) :=
  if h : c < n ∧ t < n ∧ c ≠ t then .CNOT ⟨c, h.1⟩ ⟨t, h.2.1⟩ (Fin.ne_of_val_ne h.2.2)
  else .pauli 1

/-- The circuit instruction denoted by a packed instruction. -/
def Instr.toCircuitInstr (n : ℕ) : Instr → CircuitInstr (Fin n)
  | .h j => .gate (hGate n j)
  | .cx c t => .gate (cxGate n c t)
  | .meas x z => .mpp (pauliOf n x z)

/-- The flat circuit denoted by a list of packed instructions. -/
def circuit (n : ℕ) (l : List Instr) : FlatCircuit (Fin n) :=
  l.map (Instr.toCircuitInstr n)

@[simp] theorem length_circuit (n : ℕ) (l : List Instr) : (circuit n l).length = l.length :=
  List.length_map _

/-! ### Packed propagation -/

/-- Bitmask `x` with bit `j` toggled. -/
def flipBit (x j : ℕ) : ℕ :=
  x ^^^ (1 <<< j)

theorem bitAt_flipBit (x j k : ℕ) : bitAt (flipBit x j) k = bitAt x k + if j = k then 1 else 0 :=
  by rw [flipBit, bitAt_xor, bitAt_shiftLeft_one]

/-- The action of a packed instruction on a packed Pauli operator `(x, z)`. -/
def Instr.step (n : ℕ) : Instr → ℕ × ℕ → ℕ × ℕ
  | .h j, s =>
    if j < n ∧ s.1.testBit j ≠ s.2.testBit j then (flipBit s.1 j, flipBit s.2 j) else s
  | .cx c t, s =>
    if c < n ∧ t < n ∧ c ≠ t then
      (if s.1.testBit c then flipBit s.1 t else s.1, if s.2.testBit t then flipBit s.2 c else s.2)
    else s
  | .meas _ _, s => s

/-- A packed Pauli operator `s` represents `P` (up to phase). -/
def Rep (n : ℕ) (s : ℕ × ℕ) (P : Pauli (Fin n)) : Prop :=
  P.x = vecOfMask n s.1 ∧ P.z = vecOfMask n s.2

theorem rep_pauliOf (n x z : ℕ) : Rep n (x, z) (pauliOf n x z) := ⟨rfl, rfl⟩

private theorem bitAt_eq_of_testBit_eq {x y j : ℕ} (h : x.testBit j = y.testBit j) :
    bitAt x j = bitAt y j := by
  simp [bitAt, h]

private theorem bitAt_eq_add_one_of_testBit_ne {x y j : ℕ} (h : x.testBit j ≠ y.testBit j) :
    bitAt y j = bitAt x j + 1 := by
  cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp_all [bitAt] <;> decide

theorem rep_step {n : ℕ} (i : Instr) {s : ℕ × ℕ} {P : Pauli (Fin n)} (h : Rep n s P) :
    Rep n (i.step n s) ((i.toCircuitInstr n).toPauliAut P) := by
  obtain ⟨hx, hz⟩ := h
  cases i with
  | h j =>
    by_cases hj : j < n
    · simp only [Instr.toCircuitInstr, hGate, hj, dite_true, CircuitInstr.toPauliAut_gate,
        CliffordGate.toPauliAut_apply, CliffordGate.apply, Instr.step, true_and]
      by_cases hne : s.1.testBit j ≠ s.2.testBit j
      · rw [if_pos hne]
        refine ⟨funext fun k => ?_, funext fun k => ?_⟩ <;>
          simp only [hadamardFun, hx, hz, vecOfMask, Function.update_apply, bitAt_flipBit] <;>
          by_cases hk : k = ⟨j, hj⟩
        · subst hk
          simp [bitAt_eq_add_one_of_testBit_ne hne]
        · have : j ≠ k.val := fun e => hk (Fin.ext e.symm)
          simp [hk, this]
        · subst hk
          rw [bitAt_eq_add_one_of_testBit_ne hne]
          simp [add_assoc, CharTwo.add_self_eq_zero]
        · have : j ≠ k.val := fun e => hk (Fin.ext e.symm)
          simp [hk, this]
      · rw [if_neg hne]
        have he := bitAt_eq_of_testBit_eq (not_not.1 hne)
        refine ⟨funext fun k => ?_, funext fun k => ?_⟩ <;>
          simp only [hadamardFun, hx, hz, vecOfMask, Function.update_apply] <;>
          by_cases hk : k = ⟨j, hj⟩
        · subst hk; simp [he]
        · simp [hk]
        · subst hk; simp [he]
        · simp [hk]
    · simp [Instr.toCircuitInstr, hGate, hj, Instr.step, Rep, hx, hz,
        CliffordGate.toPauliAut_apply, CliffordGate.apply]
  | cx c t =>
    by_cases hv : c < n ∧ t < n ∧ c ≠ t
    · obtain ⟨hc, ht, hct⟩ := hv
      simp only [Instr.toCircuitInstr, cxGate, hc, ht, ne_eq, hct, not_false_eq_true, and_self,
        dite_true, CircuitInstr.toPauliAut_gate, CliffordGate.toPauliAut_apply,
        CliffordGate.apply, Instr.step, if_true]
      refine ⟨funext fun k => ?_, funext fun k => ?_⟩
      · simp only [cnotFun, hx, vecOfMask, Function.update_apply]
        by_cases hk : k = ⟨t, ht⟩
        · subst hk
          by_cases hb : s.1.testBit c
          · simp [hb, bitAt_flipBit, bitAt]
          · simp [hb, bitAt]
        · have : t ≠ k.val := fun e => hk (Fin.ext e.symm)
          by_cases hb : s.1.testBit c <;> simp [hk, hb, bitAt_flipBit, this]
      · simp only [cnotFun, hz, vecOfMask, Function.update_apply]
        by_cases hk : k = ⟨c, hc⟩
        · subst hk
          by_cases hb : s.2.testBit t
          · simp [hb, bitAt_flipBit, bitAt]
          · simp [hb, bitAt]
        · have : c ≠ k.val := fun e => hk (Fin.ext e.symm)
          by_cases hb : s.2.testBit t <;> simp [hk, hb, bitAt_flipBit, this]
    · simp only [Instr.toCircuitInstr, cxGate, hv, dite_false, CircuitInstr.toPauliAut_gate,
        CliffordGate.toPauliAut_apply, CliffordGate.apply, Instr.step, if_false]
      simp [Rep, hx, hz]
  | meas x z =>
    exact ⟨hx, hz⟩

/-- The symplectic form of two packed Pauli operators on `n` qubits. -/
def formNat (n : ℕ) (s s' : ℕ × ℕ) : Bool :=
  xor (dotNat n s.2 s'.1) (dotNat n s.1 s'.2)

theorem form_eq_formNat {n : ℕ} {s s' : ℕ × ℕ} {P Q : Pauli (Fin n)} (hP : Rep n s P)
    (hQ : Rep n s' Q) :
    Symp.form P.toSymp Q.toSymp = if formNat n s s' then 1 else 0 := by
  obtain ⟨hPx, hPz⟩ := hP
  obtain ⟨hQx, hQz⟩ := hQ
  have h1 : vecOfMask n s.2 ⬝ᵥ vecOfMask n s'.1 = if dotNat n s.2 s'.1 then 1 else 0 :=
    (dotNat_eq_dotProduct n s.2 s'.1).symm
  have h2 : vecOfMask n s.1 ⬝ᵥ vecOfMask n s'.2 = if dotNat n s.1 s'.2 then 1 else 0 :=
    (dotNat_eq_dotProduct n s.1 s'.2).symm
  simp only [GenPauli.toSymp, Symp.form_mk, hPx, hPz, hQx, hQz, formNat, h1, h2]
  cases dotNat n s.2 s'.1 <;> cases dotNat n s.1 s'.2 <;> decide

/-- The measurement-flip mask of the packed Pauli fault `s` injected before step `t` of `l`: bit
`m` is set when the `m`-th measurement is flipped. -/
def flips (n : ℕ) : List Instr → ℕ → ℕ × ℕ → ℕ
  | [], _, _ => 0
  | .meas x z :: l, 0, s => (if formNat n s (x, z) then 1 else 0) + 2 * flips n l 0 s
  | .meas _ _ :: l, t + 1, s => 2 * flips n l t s
  | .h j :: l, 0, s => flips n l 0 ((Instr.h j).step n s)
  | .cx c t :: l, 0, s => flips n l 0 ((Instr.cx c t).step n s)
  | .h _ :: l, t + 1, s => flips n l t s
  | .cx _ _ :: l, t + 1, s => flips n l t s

private theorem bitAt_two_mul_add (b : Bool) (y : ℕ) :
    bitAt ((if b then 1 else 0) + 2 * y) 0 = if b then 1 else 0 := by
  cases b <;> simp [bitAt, Nat.testBit_zero, Nat.mul_mod_right]

private theorem bitAt_two_mul_add_succ (b : Bool) (y k : ℕ) :
    bitAt ((if b then 1 else 0) + 2 * y) (k + 1) = bitAt y k := by
  have : ((if b then 1 else 0) + 2 * y) / 2 = y := by cases b <;> omega
  rw [← bitAt_div_two, this]

private theorem bitAt_two_mul (y : ℕ) : bitAt (2 * y) 0 = 0 := by
  simpa using bitAt_two_mul_add false y

private theorem bitAt_two_mul_succ (y k : ℕ) : bitAt (2 * y) (k + 1) = bitAt y k := by
  simpa using bitAt_two_mul_add_succ false y k

/-- **Packed propagation computes the flip vector**: for a packed fault `s` representing `P`,
`flips` is the measurement-flip vector `FlatCircuit.pauliFlipVec` of `P` at step `t`. -/
theorem pauliFlipVec_circuit (n : ℕ) (l : List Instr) (t : ℕ)
    (ht : t < (circuit n l).length + 1) (s : ℕ × ℕ) (P : Pauli (Fin n)) (hP : Rep n s P) :
    (circuit n l).pauliFlipVec ⟨t, ht⟩ P = vecOfMask _ (flips n l t s) := by
  induction l generalizing t s P with
  | nil =>
    funext m
    exact Fin.elim0 m
  | cons i l ih =>
    funext m
    cases t with
    | zero =>
      cases i with
      | h j =>
        change FlatCircuit.pauliFlipVec (.gate (hGate n j) :: circuit n l) 0 P m = _
        rw [pauliFlipVec_gate_zero]
        exact congrFun (ih 0 (by simp) _ _ (rep_step (.h j) hP)) m
      | cx c t' =>
        change FlatCircuit.pauliFlipVec (.gate (cxGate n c t') :: circuit n l) 0 P m = _
        rw [pauliFlipVec_gate_zero]
        exact congrFun (ih 0 (by simp) _ _ (rep_step (.cx c t') hP)) m
      | meas x z =>
        change FlatCircuit.pauliFlipVec (.mpp (pauliOf n x z) :: circuit n l) 0 P m = _
        refine Fin.cases ?_ (fun m' => ?_) m
        · rw [pauliFlipVec_mpp_zero_zero, form_eq_formNat hP (rep_pauliOf n x z)]
          exact (bitAt_two_mul_add _ _).symm
        · rw [pauliFlipVec_mpp_zero_succ, congrFun (ih 0 (by simp) s P hP) m']
          exact (bitAt_two_mul_add_succ _ _ _).symm
    | succ t =>
      have ht' : t < (circuit n l).length + 1 := by simpa using ht
      cases i with
      | h j =>
        change FlatCircuit.pauliFlipVec (.gate (hGate n j) :: circuit n l) ⟨t + 1, ht⟩ P m = _
        rw [pauliFlipVec_gate_succ]
        exact congrFun (ih t ht' s P hP) m
      | cx c t' =>
        change FlatCircuit.pauliFlipVec (.gate (cxGate n c t') :: circuit n l) ⟨t + 1, ht⟩ P m = _
        rw [pauliFlipVec_gate_succ]
        exact congrFun (ih t ht' s P hP) m
      | meas x z =>
        change FlatCircuit.pauliFlipVec (.mpp (pauliOf n x z) :: circuit n l) ⟨t + 1, ht⟩ P m = _
        refine Fin.cases ?_ (fun m' => ?_) m
        · rw [pauliFlipVec_mpp_succ_zero]
          exact (bitAt_two_mul _).symm
        · rw [pauliFlipVec_mpp_succ_succ, congrFun (ih t ht' s P hP) m']
          exact (bitAt_two_mul_succ _ _).symm

/-! ### Packed fault models, detectors and Detector Error Models -/

/-- A packed fault mechanism: step, `x` mask, `z` mask, readout-flip mask. -/
abbrev Mech := ℕ × ℕ × ℕ × ℕ

/-- The step of a packed mechanism, clamped to the circuit length. -/
def Mech.step (len : ℕ) (μ : Mech) : ℕ := min μ.1 len

/-- The fault model of a list of packed mechanisms. -/
def faultModel (n : ℕ) (l : List Instr) (ms : List Mech) : FaultModel (circuit n l) where
  Mech := Fin ms.length
  step μ := ⟨Mech.step l.length ms[μ], by simp [Mech.step]; omega⟩
  pauli μ := pauliOf n ms[μ].2.1 ms[μ].2.2.1
  roFlip μ := vecOfMask _ ms[μ].2.2.2

/-- The measurement-flip mask of a packed mechanism. -/
def mechFlips (n : ℕ) (l : List Instr) (μ : Mech) : ℕ :=
  flips n l (Mech.step l.length μ) (μ.2.1, μ.2.2.1) ^^^ μ.2.2.2

theorem flipVec_faultModel (n : ℕ) (l : List Instr) (ms : List Mech) (μ : Fin ms.length) :
    (faultModel n l ms).flipVec μ = vecOfMask _ (mechFlips n l ms[μ]) := by
  rw [FaultModel.flipVec]
  change (circuit n l).pauliFlipVec ⟨Mech.step l.length ms[μ], _⟩ _ + vecOfMask _ _ = _
  rw [pauliFlipVec_circuit n l _ _ _ _ (rep_pauliOf _ _ _)]
  funext m
  simp [mechFlips, vecOfMask, bitAt_xor]

/-- The detectors (`dets`) and observables (`obs`) of packed measurement-parity masks. -/
def detectorData (n : ℕ) (l : List Instr) (dets obs : List ℕ) :
    DetectorData (circuit n l) (Fin dets.length) (Fin obs.length) where
  det := Matrix.of fun d m => bitAt dets[d] m.val
  obs := Matrix.of fun o m => bitAt obs[o] m.val

/-- The bitmask with bit `i` equal to `f` of the `i`-th entry of `l`. -/
def packList (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: l => (if f a then 1 else 0) + 2 * packList f l

theorem bitAt_packList (f : ℕ → Bool) (l : List ℕ) (i : Fin l.length) :
    bitAt (packList f l) i.val = if f l[i] then 1 else 0 := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact bitAt_two_mul_add _ _
    · rw [packList, Fin.val_succ, bitAt_two_mul_add_succ, ih i']
      rfl

/-- The packed row of the Detector Error Model for the parity mask `w`. -/
def demRow (n : ℕ) (l : List Instr) (fl : List ℕ) (w : ℕ) : ℕ :=
  packList (fun f => dotNat (circuit n l).numMeas w f) fl

/-- The measurement-flip masks of all mechanisms. -/
def flipList (n : ℕ) (l : List Instr) (ms : List Mech) : List ℕ :=
  ms.map (mechFlips n l)

/-- The packed check matrix of the Detector Error Model. -/
def demH (n : ℕ) (l : List Instr) (ms : List Mech) (dets : List ℕ) :
    PMat dets.length ms.length :=
  ⟨dets.map (demRow n l (flipList n l ms)), List.length_map _⟩

/-- The packed observable matrix of the Detector Error Model. -/
def demL (n : ℕ) (l : List Instr) (ms : List Mech) (obs : List ℕ) :
    PMat obs.length ms.length :=
  ⟨obs.map (demRow n l (flipList n l ms)), List.length_map _⟩

theorem dem_entry (n : ℕ) (l : List Instr) (ms : List Mech) (ws : List ℕ) (w : Fin ws.length)
    (μ : Fin ms.length) :
    ((Matrix.of fun d (m : Fin (circuit n l).numMeas) => bitAt ws[d] m.val) *ᵥ
        (faultModel n l ms).flipVec μ) w =
      bitAt (PMat.row ⟨ws.map (demRow n l (flipList n l ms)), List.length_map _⟩ w) μ.val := by
  rw [flipVec_faultModel]
  have hrow : PMat.row (n := ms.length)
      ⟨ws.map (demRow n l (flipList n l ms)), List.length_map _⟩ w =
      demRow n l (flipList n l ms) ws[w] := by
    simp [PMat.row]
  rw [hrow, demRow]
  have hμ : μ.val < (flipList n l ms).length := by simp [flipList]
  rw [bitAt_packList _ _ ⟨μ.val, hμ⟩, ← dotNat_eq_dotProduct]
  simp [flipList, Matrix.mulVec, dotProduct, vecOfMask]

/-- **The packed matrices are the Detector Error Model** of the packed circuit, fault model and
detectors. -/
def bridge (n : ℕ) (l : List Instr) (ms : List Mech) (dets obs : List ℕ) :
    DistBridge (dem (circuit n l) (detectorData n l dets obs) (faultModel n l ms))
      dets.length obs.length ms.length where
  H := demH n l ms dets
  L := demL n l ms obs
  eCon := Equiv.refl _
  eObs := Equiv.refl _
  eVar := Equiv.refl _
  H_eq d μ := by
    rw [dem_H_apply]
    exact dem_entry n l ms dets d μ
  L_eq o μ := by
    rw [dem_L_apply]
    exact dem_entry n l ms obs o μ

/-- Exact fault distance of a packed circuit from the kernel checkers. -/
theorem faultMinWt_eq_of_certs (n : ℕ) (l : List Instr) (ms : List Mech) (dets obs : List ℕ)
    {v d : ℕ} (hLo : checkDistLower (demH n l ms dets) (demL n l ms obs) d = true)
    (hHi : checkUpperBound (demH n l ms dets) (demL n l ms obs) v d = true) :
    faultMinWt (circuit n l) (detectorData n l dets obs) (faultModel n l ms) = d :=
  (bridge n l ms dets obs).faultMinWt_eq_of_certs hLo hHi

/-- Lower bound on the fault distance of a packed circuit from `checkDistLower`. -/
theorem le_faultMinWt_of_checkDistLower (n : ℕ) (l : List Instr) (ms : List Mech)
    (dets obs : List ℕ) {d : ℕ}
    (h : checkDistLower (demH n l ms dets) (demL n l ms obs) d = true) :
    (d : ℕ∞) ≤ faultMinWt (circuit n l) (detectorData n l dets obs) (faultModel n l ms) :=
  (bridge n l ms dets obs).le_faultMinWt_of_checkDistLower h

/-- Upper bound on the fault distance of a packed circuit from `checkUpperBound`. -/
theorem faultMinWt_le_of_checkUpperBound (n : ℕ) (l : List Instr) (ms : List Mech)
    (dets obs : List ℕ) {v d : ℕ}
    (h : checkUpperBound (demH n l ms dets) (demL n l ms obs) v d = true) :
    faultMinWt (circuit n l) (detectorData n l dets obs) (faultModel n l ms) ≤ d :=
  (bridge n l ms dets obs).faultMinWt_le_of_checkUpperBound h

end FTQCLean.Cert.Packed
