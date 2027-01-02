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

For larger circuits the full matrices are too costly for the kernel. A minimum-weight logical
fault set never contains two mechanisms with the same column, so the lower bound can be checked on
the distinct columns alone (`le_faultMinWt_of_merge`), the map from mechanisms to distinct columns
being checked in blocks (`colMapOK`, `all_of_blocks`); the upper bound needs only the columns of one
logical fault set (`faultMinWt_le_of_witness`).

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
* `distGE_of_map`, `le_faultMinWt_of_merge`: lower bounds by merging identical columns.
* `exists_isLogical_of_list`, `faultMinWt_le_of_witness`: upper bounds from a logical fault set.
-/

open Matrix

namespace FTQCLean.Cert.Packed

/-! ### Cons lemmas for `FlatCircuit.pauliFlipVec` -/

section Cons

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cliffordPrefix_cons_succ (i : CircuitInstr ι) (c : FlatCircuit ι) (k : ℕ) :
    FlatCircuit.cliffordPrefix (i :: c) (k + 1) = c.cliffordPrefix k * i.toPauliAut := by
  simp [FlatCircuit.cliffordPrefix, List.take_succ_cons]

theorem pauliFlipVec_gate_succ (g : CliffordGate ι) (c : FlatCircuit ι) (t : ℕ)
    (ht : t + 1 < c.length + 2) (E : Pauli ι) (m : Fin c.numMeas) :
    FlatCircuit.pauliFlipVec (.gate g :: c) ⟨t + 1, ht⟩ E m =
      c.pauliFlipVec ⟨t, by simpa using ht⟩ E m := by
  simp only [FlatCircuit.pauliFlipVec, FlatCircuit.measStep_cons_gate, Fin.val_succ,
    FlatCircuit.measPauli_cons_gate, Nat.add_le_add_iff_right,
      FlatCircuit.cliffordBetween_cons_succ]

theorem pauliFlipVec_gate_zero (g : CliffordGate ι) (c : FlatCircuit ι) (ht : 0 < c.length + 2)
    (E : Pauli ι) (m : Fin c.numMeas) :
    FlatCircuit.pauliFlipVec (.gate g :: c) ⟨0, ht⟩ E m =
      c.pauliFlipVec ⟨0, by omega⟩ (g.toPauliAut E) m := by
  simp only [FlatCircuit.pauliFlipVec, FlatCircuit.measStep_cons_gate, Fin.val_succ,
    FlatCircuit.measPauli_cons_gate, zero_le, ↓reduceIte, FlatCircuit.cliffordBetween_cons_zero,
    PauliAut.mul_apply, CircuitInstr.toPauliAut_gate]

theorem pauliFlipVec_mpp_succ_zero (P : Pauli ι) (c : FlatCircuit ι) (t : ℕ)
    (ht : t + 1 < c.length + 2) (E : Pauli ι) :
    FlatCircuit.pauliFlipVec (.mpp P :: c) ⟨t + 1, ht⟩ E (0 : Fin (c.numMeas + 1)) = 0 := by
  simp [FlatCircuit.pauliFlipVec]

theorem pauliFlipVec_mpp_succ_succ (P : Pauli ι) (c : FlatCircuit ι) (t : ℕ)
    (ht : t + 1 < c.length + 2) (E : Pauli ι) (m : Fin c.numMeas) :
    FlatCircuit.pauliFlipVec (.mpp P :: c) ⟨t + 1, ht⟩ E m.succ =
      c.pauliFlipVec ⟨t, by simpa using ht⟩ E m := by
  simp only [FlatCircuit.pauliFlipVec, FlatCircuit.measStep_cons_mpp_succ, Fin.val_succ,
    FlatCircuit.measPauli_cons_mpp_succ, Nat.add_le_add_iff_right,
      FlatCircuit.cliffordBetween_cons_succ]

theorem pauliFlipVec_mpp_zero_zero (P : Pauli ι) (c : FlatCircuit ι) (ht : 0 < c.length + 2)
    (E : Pauli ι) :
    FlatCircuit.pauliFlipVec (.mpp P :: c) ⟨0, ht⟩ E (0 : Fin (c.numMeas + 1)) =
      Symp.form E.toSymp P.toSymp := by
  simp [FlatCircuit.pauliFlipVec]

theorem pauliFlipVec_mpp_zero_succ (P : Pauli ι) (c : FlatCircuit ι) (ht : 0 < c.length + 2)
    (E : Pauli ι) (m : Fin c.numMeas) :
    FlatCircuit.pauliFlipVec (.mpp P :: c) ⟨0, ht⟩ E m.succ = c.pauliFlipVec ⟨0, by omega⟩ E m := by
  simp only [FlatCircuit.pauliFlipVec, FlatCircuit.measStep_cons_mpp_succ, Fin.val_succ,
    FlatCircuit.measPauli_cons_mpp_succ, zero_le, ↓reduceIte,
    FlatCircuit.cliffordBetween_cons_zero, PauliAut.mul_apply, CircuitInstr.toPauliAut_mpp,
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

theorem bitAt_flipBit (x j k : ℕ) : F2.ofNatBit (flipBit x j) k = F2.ofNatBit x k + if j = k then 1
  else 0 :=
  by rw [flipBit, F2.ofNatBit_xor, bitAt_shiftLeft_one]

theorem testBit_flipBit (x j k : ℕ) :
    (flipBit x j).testBit k = (x.testBit k ^^ decide (j = k)) := by
  rw [flipBit, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]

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
    F2.ofNatBit x j = F2.ofNatBit y j := by
  simp [F2.ofNatBit, h]

private theorem bitAt_eq_add_one_of_testBit_ne {x y j : ℕ} (h : x.testBit j ≠ y.testBit j) :
    F2.ofNatBit y j = F2.ofNatBit x j + 1 := by
  unfold F2.ofNatBit
  cases hx : x.testBit j <;> cases hy : y.testBit j
  · exact absurd (hx.trans hy.symm) h
  · decide
  · decide
  · exact absurd (hx.trans hy.symm) h

theorem rep_step {n : ℕ} (i : Instr) {s : ℕ × ℕ} {P : Pauli (Fin n)} (h : Rep n s P) :
    Rep n (i.step n s) ((i.toCircuitInstr n).toPauliAut P) := by
  obtain ⟨hx, hz⟩ := h
  cases i with
  | h j =>
    by_cases hj : j < n
    · simp only [Instr.toCircuitInstr, hGate, hj, dite_true, CircuitInstr.toPauliAut_gate,
        CliffordGate.toPauliAut_apply, CliffordGate.apply, Instr.step, true_and]
      by_cases hne : s.1.testBit j ≠ s.2.testBit j
      · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
        refine ⟨funext fun k => ?_, funext fun k => ?_⟩ <;>
          simp only [Pauli.hadamardFun, hx, hz, vecOfMask, Function.update_apply, bitAt_flipBit] <;>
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
      · simp only [hne, ↓reduceIte]
        have he := bitAt_eq_of_testBit_eq (not_not.1 hne)
        refine ⟨funext fun k => ?_, funext fun k => ?_⟩ <;>
          simp only [Pauli.hadamardFun, hx, hz, vecOfMask, Function.update_apply] <;>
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
        CliffordGate.apply, Instr.step, ite_true]
      refine ⟨funext fun k => ?_, funext fun k => ?_⟩
      · simp only [Pauli.cnotFun, hx, vecOfMask, Function.update_apply]
        by_cases hk : k = ⟨t, ht⟩
        · subst hk
          by_cases hb : s.1.testBit c
          · simp only [hb, ↓reduceIte, F2.ofNatBit, testBit_flipBit, decide_true]
            cases s.1.testBit t <;> decide
          · simp [hb, F2.ofNatBit]
        · have : t ≠ k.val := fun e => hk (Fin.ext e.symm)
          by_cases hb : s.1.testBit c <;> simp [hk, hb, bitAt_flipBit, this]
      · simp only [Pauli.cnotFun, hz, vecOfMask, Function.update_apply]
        by_cases hk : k = ⟨c, hc⟩
        · subst hk
          by_cases hb : s.2.testBit t
          · simp only [hb, ↓reduceIte, F2.ofNatBit, testBit_flipBit, decide_true]
            cases s.2.testBit c <;> decide
          · simp [hb, F2.ofNatBit]
        · have : c ≠ k.val := fun e => hk (Fin.ext e.symm)
          by_cases hb : s.2.testBit t <;> simp [hk, hb, bitAt_flipBit, this]
    · simp only [Instr.toCircuitInstr, cxGate, hv, dite_false, CircuitInstr.toPauliAut_gate,
        CliffordGate.toPauliAut_apply, CliffordGate.apply, Instr.step, ite_false]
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
  rcases Bool.eq_false_or_eq_true (dotNat n s.2 s'.1) with h3 | h3 <;>
    rcases Bool.eq_false_or_eq_true (dotNat n s.1 s'.2) with h4 | h4 <;>
    simp only [h3, h4] <;> decide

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
    F2.ofNatBit ((if b then 1 else 0) + 2 * y) 0 = if b then 1 else 0 := by
  cases b <;> simp [F2.ofNatBit, Nat.testBit_zero, Nat.mul_mod_right]

private theorem bitAt_two_mul_add_succ (b : Bool) (y k : ℕ) :
    F2.ofNatBit ((if b then 1 else 0) + 2 * y) (k + 1) = F2.ofNatBit y k := by
  have : ((if b then 1 else 0) + 2 * y) / 2 = y := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [← bitAt_div_two, this]

private theorem bitAt_two_mul (y : ℕ) : F2.ofNatBit (2 * y) 0 = 0 := by
  simpa using bitAt_two_mul_add false y

private theorem bitAt_two_mul_succ (y k : ℕ) : F2.ofNatBit (2 * y) (k + 1) = F2.ofNatBit y k := by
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
        exact (pauliFlipVec_gate_zero (hGate n j) (circuit n l) (by simp) P m).trans
          (congrFun (ih 0 (by simp) _ _ (rep_step (.h j) hP)) m)
      | cx c t' =>
        exact (pauliFlipVec_gate_zero (cxGate n c t') (circuit n l) (by simp) P m).trans
          (congrFun (ih 0 (by simp) _ _ (rep_step (.cx c t') hP)) m)
      | meas x z =>
        refine Fin.cases ?_ (fun m' => ?_) m
        · refine (pauliFlipVec_mpp_zero_zero (pauliOf n x z) (circuit n l) (by simp) P).trans ?_
          rw [form_eq_formNat hP (rep_pauliOf n x z)]
          exact (bitAt_two_mul_add _ _).symm
        · refine (pauliFlipVec_mpp_zero_succ (pauliOf n x z) (circuit n l) (by simp) P m').trans
            ?_
          rw [congrFun (ih 0 (by simp) s P hP) m']
          exact (bitAt_two_mul_add_succ _ _ _).symm
    | succ t =>
      have ht' : t < (circuit n l).length + 1 := by simpa using ht
      cases i with
      | h j =>
        exact (pauliFlipVec_gate_succ (hGate n j) (circuit n l) t ht P m).trans
          (congrFun (ih t ht' s P hP) m)
      | cx c t' =>
        exact (pauliFlipVec_gate_succ (cxGate n c t') (circuit n l) t ht P m).trans
          (congrFun (ih t ht' s P hP) m)
      | meas x z =>
        refine Fin.cases ?_ (fun m' => ?_) m
        · refine (pauliFlipVec_mpp_succ_zero (pauliOf n x z) (circuit n l) t ht P).trans ?_
          exact (bitAt_two_mul _).symm
        · refine (pauliFlipVec_mpp_succ_succ (pauliOf n x z) (circuit n l) t ht P m').trans ?_
          rw [congrFun (ih t ht' s P hP) m']
          exact (bitAt_two_mul_succ _ _).symm

/-! ### Packed fault models, detectors and Detector Error Models -/

/-- A packed fault mechanism: step, `x` mask, `z` mask, readout-flip mask. -/
abbrev Mech := ℕ × ℕ × ℕ × ℕ

/-- The step of a packed mechanism, clamped to the circuit length. -/
def Mech.step (len : ℕ) (μ : Mech) : ℕ := min μ.1 len

/-- The fault model of a list of packed mechanisms. -/
def faultModel (n : ℕ) (l : List Instr) (ms : List Mech) : FaultModel (circuit n l) where
  Mech := Fin ms.length
  step μ := ⟨Mech.step l.length ms[μ], by simp [Mech.step]⟩
  pauli μ := pauliOf n ms[μ].2.1 ms[μ].2.2.1
  roFlip μ := vecOfMask _ ms[μ].2.2.2

/-- The measurement-flip mask of a packed mechanism. -/
def mechFlips (n : ℕ) (l : List Instr) (μ : Mech) : ℕ :=
  flips n l (Mech.step l.length μ) (μ.2.1, μ.2.2.1) ^^^ μ.2.2.2

theorem flipVec_faultModel (n : ℕ) (l : List Instr) (ms : List Mech) (μ : Fin ms.length) :
    (faultModel n l ms).flipVec μ = vecOfMask _ (mechFlips n l ms[μ]) := by
  unfold FaultModel.flipVec
  have h := pauliFlipVec_circuit n l (Mech.step l.length ms[μ])
    (by simp [Mech.step]) _ _ (rep_pauliOf n ms[μ].2.1 ms[μ].2.2.1)
  change (circuit n l).pauliFlipVec ⟨Mech.step l.length ms[μ], _⟩
    (pauliOf n ms[μ].2.1 ms[μ].2.2.1) + vecOfMask _ _ = _
  rw [h]
  funext m
  simp [mechFlips, vecOfMask, F2.ofNatBit_xor]

/-- The detectors (`dets`) and observables (`obs`) of packed measurement-parity masks. -/
def detectorData (n : ℕ) (l : List Instr) (dets obs : List ℕ) :
    DetectorData (circuit n l) (Fin dets.length) (Fin obs.length) where
  det := Matrix.of fun d m => F2.ofNatBit dets[d] m.val
  obs := Matrix.of fun o m => F2.ofNatBit obs[o] m.val

/-- The bitmask with bit `i` equal to `f` of the `i`-th entry of `l`. -/
def packList {α : Type*} (f : α → Bool) : List α → ℕ
  | [] => 0
  | a :: l => (if f a then 1 else 0) + 2 * packList f l

theorem bitAt_packList {α : Type*} (f : α → Bool) (l : List α) (i : Fin l.length) :
    F2.ofNatBit (packList f l) i.val = if f l[i] then 1 else 0 := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact bitAt_two_mul_add _ _
    · exact (bitAt_two_mul_add_succ _ _ _).trans (ih i')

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
    ((Matrix.of fun d (m : Fin (circuit n l).numMeas) => F2.ofNatBit ws[d] m.val) *ᵥ
        (faultModel n l ms).flipVec μ) w =
      F2.ofNatBit ((⟨ws.map (demRow n l (flipList n l ms)), List.length_map _⟩ :
        PMat ws.length ms.length).row w) μ.val := by
  rw [flipVec_faultModel]
  have hrow : (⟨ws.map (demRow n l (flipList n l ms)), List.length_map _⟩ :
      PMat ws.length ms.length).row w =
      demRow n l (flipList n l ms) ws[w] := by
    simp [PMat.row]
  rw [hrow, demRow]
  have hμ : μ.val < (flipList n l ms).length := by simp [flipList]
  rw [bitAt_packList _ _ ⟨μ.val, hμ⟩, dotNat_eq_dotProduct]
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

/-! ### Merging identical columns

A minimum-weight logical fault set never contains two mechanisms with the same column. So the
fault distance can be computed on the list `R` of distinct columns, given a map `pi` sending each
mechanism to the index of its column in `R` (`le_faultMinWt_of_merge`). An upper bound only needs
the columns of the mechanisms of one logical fault set (`faultMinWt_le_of_witness`). -/

/-- The column of a packed mechanism in the Detector Error Model: its detector mask and its
observable mask. -/
def mechCol (n : ℕ) (l : List Instr) (dets obs : List ℕ) (μ : Mech) : ℕ × ℕ :=
  (packList (fun w => dotNat (circuit n l).numMeas w (mechFlips n l μ)) dets,
    packList (fun w => dotNat (circuit n l).numMeas w (mechFlips n l μ)) obs)

theorem mulVec_flipVec (n : ℕ) (l : List Instr) (ms : List Mech) (ws : List ℕ)
    (w : Fin ws.length) (μ : Fin ms.length) :
    ((Matrix.of fun d (m : Fin (circuit n l).numMeas) => F2.ofNatBit ws[d] m.val) *ᵥ
        (faultModel n l ms).flipVec μ) w =
      F2.ofNatBit (packList (fun w => dotNat (circuit n l).numMeas w (mechFlips n l ms[μ])) ws)
        w.val := by
  rw [flipVec_faultModel, bitAt_packList, dotNat_eq_dotProduct]
  simp [Matrix.mulVec, dotProduct, vecOfMask]

theorem dem_H_eq_mechCol (n : ℕ) (l : List Instr) (ms : List Mech) (dets obs : List ℕ)
    (d : Fin dets.length) (μ : Fin ms.length) :
    (dem (circuit n l) (detectorData n l dets obs) (faultModel n l ms)).H d μ =
      F2.ofNatBit (mechCol n l dets obs ms[μ]).1 d.val :=
  mulVec_flipVec n l ms dets d μ

theorem dem_L_eq_mechCol (n : ℕ) (l : List Instr) (ms : List Mech) (dets obs : List ℕ)
    (o : Fin obs.length) (μ : Fin ms.length) :
    (dem (circuit n l) (detectorData n l dets obs) (faultModel n l ms)).L o μ =
      F2.ofNatBit (mechCol n l dets obs ms[μ]).2 o.val :=
  mulVec_flipVec n l ms obs o μ

/-- The packed matrix with `m` rows whose columns are the first components of `R`. -/
def colsH (R : List (ℕ × ℕ)) (m : ℕ) : PMat m R.length :=
  ⟨(List.range m).map fun d => packList (fun c => c.1.testBit d) R, by simp⟩

/-- The packed matrix with `m` rows whose columns are the second components of `R`. -/
def colsL (R : List (ℕ × ℕ)) (m : ℕ) : PMat m R.length :=
  ⟨(List.range m).map fun d => packList (fun c => c.2.testBit d) R, by simp⟩

theorem colsH_apply (R : List (ℕ × ℕ)) (m : ℕ) (d : Fin m) (i : Fin R.length) :
    (colsH R m).toMatrix d i = F2.ofNatBit R[i].1 d.val := by
  have h : (colsH R m).row d = packList (fun c => c.1.testBit d) R := by
    simp [colsH, PMat.row]
  rw [PMat.toMatrix_apply, h, bitAt_packList]
  rfl

theorem colsL_apply (R : List (ℕ × ℕ)) (m : ℕ) (d : Fin m) (i : Fin R.length) :
    (colsL R m).toMatrix d i = F2.ofNatBit R[i].2 d.val := by
  have h : (colsL R m).row d = packList (fun c => c.2.testBit d) R := by
    simp [colsL, PMat.row]
  rw [PMat.toMatrix_apply, h, bitAt_packList]
  rfl

/-- Mechanism `μ`, if there is one, has the column number `pi[μ]` of `R`. -/
def colMapOK (n : ℕ) (l : List Instr) (dets obs : List ℕ) (ms : List Mech)
    (R : List (ℕ × ℕ)) (pi : List ℕ) (μ : ℕ) : Bool :=
  decide (ms.length ≤ μ) || (decide (pi.getD μ 0 < R.length) &&
    mechCol n l dets obs (ms.getD μ (0, 0, 0, 0)) == R.getD (pi.getD μ 0) (0, 0))

/-- The test of `colMapOK` on the pairs of a mechanism and its column number. -/
def colPairOK (n : ℕ) (l : List Instr) (dets obs : List ℕ) (R : List (ℕ × ℕ))
    (p : Mech × ℕ) : Bool :=
  decide (p.2 < R.length) && mechCol n l dets obs p.1 == R.getD p.2 (0, 0)

/-- `colMapOK` for every mechanism, from one pass over the list of mechanisms and the map (the
indexed test reads the lists at every index, in quadratic time). -/
theorem colMapOK_of_zip (n : ℕ) (l : List Instr) (dets obs : List ℕ) (ms : List Mech)
    (R : List (ℕ × ℕ)) (pi : List ℕ) (hlen : ms.length ≤ pi.length)
    (h : (ms.zip pi).all (colPairOK n l dets obs R) = true) :
    ∀ μ < ms.length, colMapOK n l dets obs ms R pi μ = true := by
  intro μ hμ
  have hμ' : μ < (ms.zip pi).length := by simp [List.length_zip]; omega
  have hm := List.all_eq_true.1 h _ (List.getElem_mem hμ')
  simp only [List.getElem_zip, colPairOK] at hm
  simp only [colMapOK, List.getD_eq_getElem _ _ hμ, List.getD_eq_getElem _ _ (hμ.trans_le hlen)]
  simpa using Or.inr hm

/-- A property of all `μ < N` from its checks on consecutive blocks of `c` indices. -/
theorem all_of_blocks (p : ℕ → Bool) {c K N : ℕ} (hN : N ≤ c * K)
    (h : ∀ k < K, (List.range' (c * k) c).all p = true) : ∀ μ < N, p μ = true := by
  intro μ hμ
  have hc : 0 < c := Nat.pos_of_ne_zero fun hc => by simp [hc] at hN; omega
  have hk : μ / c < K := (Nat.div_lt_iff_lt_mul hc).2 (by rw [mul_comm]; omega)
  have := h _ hk
  rw [List.all_eq_true] at this
  exact this μ (List.mem_range'_1.2 ⟨Nat.mul_div_le μ c, by
    have := Nat.lt_div_mul_add (a := μ) hc; rw [mul_comm]; omega⟩)

/-- A distance problem whose columns are columns of another one has at least its distance. -/
theorem distGE_of_map {C O ι κ : Type*} [Fintype C] [Fintype O] [Fintype ι] [Fintype κ]
    (P : DistProblem C O ι) (Q : DistProblem C O κ) (π : ι → κ)
    (hH : ∀ c i, P.H c i = Q.H c (π i)) (hL : ∀ o i, P.L o i = Q.L o (π i)) {d : ℕ}
    (hQ : Q.DistGE d) : P.DistGE d := by
  classical
  intro f hf
  let g : κ → F2 := fun k => ∑ i ∈ Finset.univ.filter (fun i => π i = k), f i
  have hsum : ∀ (F : κ → ι → F2),
      ∑ k, ∑ i ∈ Finset.univ.filter (fun i => π i = k), F k i = ∑ i, F (π i) i := by
    intro F
    rw [← Finset.sum_fiberwise Finset.univ π (fun i => F (π i) i)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have hg : Q.IsLogical g := by
    obtain ⟨hH0, hL0⟩ := hf
    refine ⟨funext fun c => ?_, fun h0 => hL0 (funext fun o => ?_)⟩
    · have := congrFun hH0 c
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, g, Finset.mul_sum] at this ⊢
      rw [hsum (fun k i => Q.H c k * f i)]
      simpa only [hH] using this
    · have := congrFun h0 o
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, g, Finset.mul_sum] at this ⊢
      rw [hsum (fun k i => Q.L o k * f i)] at this
      simpa only [hL] using this
  refine (hQ g hg).trans ?_
  unfold hammingNorm
  calc (Finset.univ.filter fun k => g k ≠ 0).card
      ≤ ((Finset.univ.filter fun i => f i ≠ 0).image π).card := by
        refine Finset.card_le_card fun k hk => ?_
        rw [Finset.mem_filter] at hk
        obtain ⟨i, hi, hf0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk.2
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf0⟩,
          (Finset.mem_filter.1 hi).2⟩
    _ ≤ (Finset.univ.filter fun i => f i ≠ 0).card := Finset.card_image_le

/-- A duplicate-free list of coordinates whose columns sum to a nonzero observable and no check
is a logical operator of weight its length. -/
theorem exists_isLogical_of_list {C O ι : Type*} [Fintype C] [Fintype O] [Fintype ι]
    (P : DistProblem C O ι) (W : List ι) (hW : W.Nodup)
    (hH : ∀ c, (W.map (P.H c)).sum = 0) (o : O) (hL : (W.map (P.L o)).sum ≠ 0) :
    ∃ f, P.IsLogical f ∧ hammingNorm f = W.length := by
  classical
  let f : ι → F2 := fun i => if i ∈ W then 1 else 0
  have hsum : ∀ (F : ι → F2), ∑ i, F i * f i = (W.map F).sum := by
    intro F
    simp only [f, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, ← List.sum_toFinset F hW]
    congr 1
    ext i
    simp
  refine ⟨f, ⟨funext fun c => ?_, fun h0 => hL ?_⟩, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [hsum]
    exact hH c
  · have := congrFun h0 o
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rwa [hsum] at this
  · unfold hammingNorm
    rw [← List.toFinset_card_of_nodup hW]
    congr 1
    ext i
    simp [f]

/-- **Fault distance lower bound by merging identical columns.** -/
theorem le_faultMinWt_of_merge (n : ℕ) (l : List Instr) (ms : List Mech) (dets obs : List ℕ)
    (R : List (ℕ × ℕ)) (pi : List ℕ)
    (hmap : ∀ μ < ms.length, colMapOK n l dets obs ms R pi μ = true) {d : ℕ}
    (hlo : checkDistLower (colsH R dets.length) (colsL R obs.length) d = true) :
    (d : ℕ∞) ≤ faultMinWt (circuit n l) (detectorData n l dets obs) (faultModel n l ms) := by
  have hm : ∀ μ : Fin ms.length, pi.getD μ 0 < R.length ∧
      mechCol n l dets obs ms[μ] = R.getD (pi.getD μ 0) (0, 0) := by
    intro μ
    have h := hmap μ μ.isLt
    simp only [colMapOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    replace h := h.resolve_left (by have := μ.isLt; omega)
    refine ⟨h.1, ?_⟩
    rw [← h.2, List.getD_eq_getElem _ _ μ.isLt]
    rfl
  let π : Fin ms.length → Fin R.length := fun μ => ⟨pi.getD μ 0, (hm μ).1⟩
  have hcol : ∀ μ : Fin ms.length, mechCol n l dets obs ms[μ] = R[π μ] := by
    intro μ
    rw [(hm μ).2, List.getD_eq_getElem _ _ (hm μ).1]
    rfl
  rw [le_faultMinWt_iff]
  refine distGE_of_map _ (PMat.toDistProblem (colsH R dets.length) (colsL R obs.length)) π
    (fun c μ => ?_) (fun o μ => ?_) (checkDistLower_sound hlo)
  · exact (dem_H_eq_mechCol n l ms dets obs c μ).trans (by
      rw [hcol]; exact (colsH_apply R _ c (π μ)).symm)
  · exact (dem_L_eq_mechCol n l ms dets obs o μ).trans (by
      rw [hcol]; exact (colsL_apply R _ o (π μ)).symm)

/-- The XOR of the columns of the mechanisms `W`. -/
def colsXor (n : ℕ) (l : List Instr) (dets obs : List ℕ) (ms : List Mech) (W : List ℕ) :
    ℕ × ℕ :=
  W.foldr (fun μ acc => ((mechCol n l dets obs (ms.getD μ (0, 0, 0, 0))).1 ^^^ acc.1,
    (mechCol n l dets obs (ms.getD μ (0, 0, 0, 0))).2 ^^^ acc.2)) (0, 0)

theorem bitAt_colsXor (n : ℕ) (l : List Instr) (dets obs : List ℕ) (ms : List Mech)
    (W : List (Fin ms.length)) (j : ℕ) :
    F2.ofNatBit (colsXor n l dets obs ms (W.map Fin.val)).1 j =
        (W.map fun μ => F2.ofNatBit (mechCol n l dets obs ms[μ]).1 j).sum ∧
      F2.ofNatBit (colsXor n l dets obs ms (W.map Fin.val)).2 j =
        (W.map fun μ => F2.ofNatBit (mechCol n l dets obs ms[μ]).2 j).sum := by
  induction W with
  | nil => simp [colsXor]
  | cons μ W ih =>
    simp only [List.map_cons, List.sum_cons, colsXor, List.foldr_cons] at ih ⊢
    rw [F2.ofNatBit_xor, F2.ofNatBit_xor, ih.1, ih.2, List.getD_eq_getElem _ _ μ.isLt]
    exact ⟨rfl, rfl⟩

/-- **Fault distance upper bound from a logical fault set** `W`: the XOR of its columns has no
detector and flips the observable `o`. -/
theorem faultMinWt_le_of_witness (n : ℕ) (l : List Instr) (ms : List Mech) (dets obs : List ℕ)
    (W : List (Fin ms.length)) (hW : W.Nodup) (o : Fin obs.length)
    (hH : (colsXor n l dets obs ms (W.map Fin.val)).1 = 0)
    (hL : (colsXor n l dets obs ms (W.map Fin.val)).2.testBit o = true) :
    faultMinWt (circuit n l) (detectorData n l dets obs) (faultModel n l ms) ≤ W.length := by
  have hH' : ∀ c, (W.map ((dem (circuit n l) (detectorData n l dets obs)
      (faultModel n l ms)).H c)).sum = 0 := by
    intro c
    have h := (bitAt_colsXor n l dets obs ms W c.val).1
    rw [hH, F2.ofNatBit_zero] at h
    rw [h]
    exact congrArg List.sum (List.map_congr_left fun μ _ => dem_H_eq_mechCol n l ms dets obs c μ)
  have hL' : (W.map ((dem (circuit n l) (detectorData n l dets obs)
      (faultModel n l ms)).L o)).sum ≠ 0 := by
    have h := (bitAt_colsXor n l dets obs ms W o.val).2
    simp only [F2.ofNatBit, hL, ↓reduceIte] at h
    rw [show (W.map ((dem (circuit n l) (detectorData n l dets obs)
        (faultModel n l ms)).L o)).sum = 1 from h ▸
      congrArg List.sum (List.map_congr_left fun μ _ => dem_L_eq_mechCol n l ms dets obs o μ)]
    exact one_ne_zero
  obtain ⟨f, hf, hwt⟩ := exists_isLogical_of_list
    (dem (circuit n l) (detectorData n l dets obs) (faultModel n l ms)) W hW hH' o hL'
  calc faultMinWt (circuit n l) (detectorData n l dets obs) (faultModel n l ms)
      ≤ hammingNorm f := faultMinWt_le_of_isLogical hf
    _ = W.length := by exact_mod_cast hwt

end FTQCLean.Cert.Packed
