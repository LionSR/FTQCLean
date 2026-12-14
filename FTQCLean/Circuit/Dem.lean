/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Circuit
import FTQCLean.FT.Counting.Peierls
import FTQCLean.Stabilizer.Syndrome

/-!
# Flat stabilizer circuits, spacetime fault propagation, and Detector Error Models

A flat non-adaptive stabilizer circuit (`FlatCircuit ι`) is a list of elementary Clifford gates
(`CliffordGate ι`) and Pauli product measurements (`mpp P`), each recording one outcome bit in `F2`.
Pauli faults injected between instructions propagate forward through subsequent Clifford gates and
flip later measurement outcomes linearly modulo `2`.

Packaging a flat circuit `c` together with a finite `FaultModel c` (elementary fault mechanisms
with step, Pauli operator, and readout flip mask) and `DetectorData c D O` (parity-check matrices
for detectors `D` and logical observables `O` on the measurement record) produces a Detector Error
Model `dem c δ Λ : DistProblem D O Λ.Mech`. Its combinatorial soundness (`dem_sound_comb`,
`dem_sound_recordShift`) shows that the sequential accumulation of any subset of fault mechanisms
yields the exact detector syndrome and observable flip predicted by matrix multiplication in the
DEM, allowing Peierls percolation decoding thresholds (`Peierls.lean`) to apply directly at the
circuit level.

Finally, we construct multi-round repeated stabilizer syndrome extraction circuits
(`repeatMeasCircuit M T`) for arbitrary stabilizer and CSS codes, equip them with consecutive-round
difference detectors (`diffDetectors`) that are universally deterministic (`backPropSymp = 0`), and
analyze the phenomenological fault model (`phenomFaultModel`) including exact single-fault
signatures, detection of between-round data errors and readout errors, and LDPC degree bounds.

Sources:
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Sections 3.4, 5.1, 6.2;
* N. Delfosse and A. Paetznick, *Spacetime codes of Clifford circuits* (`2304.05943v2`),
  Proposition 1;
* P.-J. H. S. Derks et al., *Designing fault-tolerant circuits using detector error models*
  (`2407.13826v3`), Definitions 2.1–2.11;
* M. E. Beverland, S. Huang, and V. Kliuchnikov, *Fault tolerance of stabilizer channels*
  (`2401.12017v2`), Definition III.1.

## Main definitions

* `CircuitInstr ι`, `FlatCircuit ι`: flat non-adaptive stabilizer circuits of Clifford gates and
  Pauli product measurements (`mpp`).
* `FlatCircuit.numMeas`, `FlatCircuit.measPauli`, `FlatCircuit.measStep`,
  `FlatCircuit.cliffordPrefix`, `FlatCircuit.cliffordBetween`: measurement indexing and Clifford
  prefix / interval automorphisms.
* `FlatCircuit.pauliFlipVec`, `FlatCircuit.cumErr`, `FlatCircuit.recordShift`: single-fault flip
  vectors, sequential cumulative Pauli error, and total measurement record shift.
* `FaultModel c`, `FaultModel.flipVec`, `FaultModel.rShift`: elementary spacetime fault models.
* `DetectorData c D O`, `FlatCircuit.backPropSymp`, `DeterministicCheck`,
  `DetectorData.IsDeterministic`: detector / observable parity checks, back-propagated check
  operators, and determinism relative to an initial stabilizer code.
* `dem`, `faultMinWt`: the Detector Error Model as a `DistProblem` and its fault distance.
* `repeatMeasCircuit`, `diffDetectorMatrix`, `diffDetectors`, `phenomFaultModel`,
  `cssRepeatMeasCircuit`: multi-round repeated stabilizer / CSS extraction circuits, difference
  detectors, and the phenomenological fault model.

## Main statements

* `FlatCircuit.pauliFlipVec_mul`, `FlatCircuit.pauliFlipVec_one`, `FlatCircuit.pauliFlipVec_sum`:
  linearity of spacetime Pauli fault propagation.
* `FlatCircuit.recordShift_eq_sum_pauliFlipVec`: sequential fault accumulation equals linear
  superposition of single-fault flip vectors (Delfosse–Paetznick Proposition 1).
* `FlatCircuit.dotProduct_pauliFlipVec_eq_form_backProp`: back-propagation duality for initial
  Pauli errors.
* `dem_sound_comb`, `dem_sound_recordShift`: combinatorial soundness of the Detector Error Model.
* `le_faultMinWt_iff`: equivalence between fault distance `faultMinWt` and `DistProblem.DistGE`.
* `dem_prob_logicalFail_le_of_isMinWeight`, `dem_prob_logicalFail_le_of_ldpc`: circuit-level
  Peierls local-stochastic decoding thresholds via the DEM.
* `diffDetectors_isDeterministic`: consecutive-round difference detectors are deterministic for
  every stabilizer code.
* `diffDetector_mulVec_betweenRound_pauli`, `phenomFaultModel_detects_betweenRound_data_fault`,
  `phenomFaultModel_detects_readout_fault`: phenomenological fault signatures and single-fault
  detection for arbitrary stabilizer and CSS codes.
-/

open Finset Matrix

/-! ### Flat non-adaptive stabilizer circuits -/

/-- An instruction of a flat non-adaptive stabilizer circuit on qubits `ι`: either an elementary
Clifford gate or a Pauli product measurement (`mpp`) recording one outcome bit in `F2`. -/
inductive CircuitInstr (ι : Type*) where
  /-- An elementary Clifford gate. -/
  | gate (g : CliffordGate ι) : CircuitInstr ι
  /-- A Pauli product measurement of `P`, recording one outcome bit in `F2`. -/
  | mpp (P : Pauli ι) : CircuitInstr ι

/-- A flat non-adaptive stabilizer circuit on qubits `ι`: a list of Clifford gates and Pauli
product measurements, executed from head to tail. -/
abbrev FlatCircuit (ι : Type*) := List (CircuitInstr ι)

namespace CircuitInstr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Pauli automorphism induced by one circuit instruction: Clifford gates act by their
conjugation automorphism and measurements act as the identity on propagating Pauli errors. -/
def toPauliAut : CircuitInstr ι → PauliAut ι
  | .gate g => g.toPauliAut
  | .mpp _ => 1

@[simp] theorem toPauliAut_gate (g : CliffordGate ι) :
    (CircuitInstr.gate g).toPauliAut = g.toPauliAut := rfl

@[simp] theorem toPauliAut_mpp (P : Pauli ι) :
    (CircuitInstr.mpp P).toPauliAut = 1 := rfl

end CircuitInstr

namespace FlatCircuit

section Structure

variable {ι : Type*}

/-- The number of Pauli product measurement (`mpp`) instructions in a flat circuit. -/
def numMeas : FlatCircuit ι → ℕ
  | [] => 0
  | .gate _ :: c => numMeas c
  | .mpp _ :: c => numMeas c + 1

@[simp] theorem numMeas_nil : numMeas ([] : FlatCircuit ι) = 0 := rfl

@[simp] theorem numMeas_cons_gate (g : CliffordGate ι) (c : FlatCircuit ι) :
    numMeas (CircuitInstr.gate g :: c) = numMeas c := rfl

@[simp] theorem numMeas_cons_mpp (P : Pauli ι) (c : FlatCircuit ι) :
    numMeas (CircuitInstr.mpp P :: c) = numMeas c + 1 := rfl

@[simp] theorem numMeas_append (c₁ c₂ : FlatCircuit ι) :
    numMeas (c₁ ++ c₂) = numMeas c₁ + numMeas c₂ := by
  induction c₁ with
  | nil => simp
  | cons instr c₁ ih =>
    cases instr with
    | gate g => simpa using ih
    | mpp P => simp [ih, Nat.add_right_comm]

/-- The Pauli operator measured by the `m`-th measurement instruction of `c`. -/
def measPauli : (c : FlatCircuit ι) → Fin (numMeas c) → Pauli ι
  | [], m => Fin.elim0 m
  | .gate _ :: c, m => measPauli c m
  | .mpp P :: c, m => Fin.cases P (fun m' => measPauli c m') m

/-- The instruction step index in `Fin c.length` of the `m`-th measurement of `c`. -/
def measStep : (c : FlatCircuit ι) → Fin (numMeas c) → Fin c.length
  | [], m => Fin.elim0 m
  | .gate _ :: c, m => (measStep c m).succ
  | .mpp _ :: c, m => Fin.cases 0 (fun m' => (measStep c m').succ) m

@[simp] theorem measPauli_cons_gate (g : CliffordGate ι) (c : FlatCircuit ι)
    (m : Fin (numMeas c)) :
    measPauli (CircuitInstr.gate g :: c) m = measPauli c m := rfl

@[simp] theorem measPauli_cons_mpp_zero (P : Pauli ι) (c : FlatCircuit ι) :
    measPauli (CircuitInstr.mpp P :: c) (0 : Fin (numMeas c + 1)) = P := rfl

@[simp] theorem measPauli_cons_mpp_succ (P : Pauli ι) (c : FlatCircuit ι)
    (m : Fin (numMeas c)) :
    measPauli (CircuitInstr.mpp P :: c) m.succ = measPauli c m := rfl

@[simp] theorem measStep_cons_gate (g : CliffordGate ι) (c : FlatCircuit ι)
    (m : Fin (numMeas c)) :
    measStep (CircuitInstr.gate g :: c) m = (measStep c m).succ := rfl

@[simp] theorem measStep_cons_mpp_zero (P : Pauli ι) (c : FlatCircuit ι) :
    measStep (CircuitInstr.mpp P :: c) (0 : Fin (numMeas c + 1)) = 0 := rfl

@[simp] theorem measStep_cons_mpp_succ (P : Pauli ι) (c : FlatCircuit ι)
    (m : Fin (numMeas c)) :
    measStep (CircuitInstr.mpp P :: c) m.succ = (measStep c m).succ := rfl

/-- At step `c.measStep m`, the circuit instruction is `.mpp (c.measPauli m)`. -/
theorem getElem_measStep (c : FlatCircuit ι) (m : Fin (numMeas c)) :
    c[(measStep c m).val]'(measStep c m).isLt = .mpp (measPauli c m) := by
  induction c with
  | nil => exact Fin.elim0 m
  | cons instr c ih =>
    cases instr with
    | gate g => exact ih m
    | mpp P =>
      refine Fin.cases ?_ (fun m' => ?_) m
      · rfl
      · exact ih m'

/-- The measurement step map `c.measStep` is strictly increasing. -/
theorem measStep_strictMono (c : FlatCircuit ι) : StrictMono (measStep c) := by
  induction c with
  | nil => intro m₁; exact Fin.elim0 m₁
  | cons instr c ih =>
    cases instr with
    | gate g =>
      intro m₁ m₂ h
      exact Fin.succ_lt_succ_iff.2 (ih h)
    | mpp P =>
      intro m₁ m₂
      refine Fin.cases ?_ (fun m₁' => ?_) m₁
      · refine Fin.cases ?_ (fun m₂' => ?_) m₂
        · intro h; exact (lt_irrefl _ h).elim
        · intro _; exact Fin.succ_pos _
      · refine Fin.cases ?_ (fun m₂' => ?_) m₂
        · intro h; exact (Nat.not_lt_zero _ h).elim
        · intro h; exact Fin.succ_lt_succ_iff.2 (ih (Fin.succ_lt_succ_iff.1 h))

theorem measStep_injective (c : FlatCircuit ι) : Function.Injective (measStep c) :=
  (measStep_strictMono c).injective

/-- Every `mpp` instruction in `c` is indexed by a unique measurement index `m`. -/
theorem exists_measStep_eq (c : FlatCircuit ι) {k : Fin c.length} {P : Pauli ι}
    (hk : c[k.val]'k.isLt = .mpp P) :
    ∃ m : Fin (numMeas c), measStep c m = k ∧ measPauli c m = P := by
  induction c with
  | nil => exact Fin.elim0 k
  | cons instr c ih =>
    cases instr with
    | gate g =>
      revert hk
      refine Fin.cases ?_ (fun k' => ?_) k
      · intro hk; simp at hk
      · intro hk
        obtain ⟨m, hm, hP⟩ := ih hk
        exact ⟨m, congrArg Fin.succ hm, hP⟩
    | mpp Q =>
      revert hk
      refine Fin.cases ?_ (fun k' => ?_) k
      · intro hk
        simp only [Fin.val_zero, List.getElem_cons_zero, CircuitInstr.mpp.injEq] at hk
        exact ⟨(0 : Fin (numMeas c + 1)), rfl, hk⟩
      · intro hk
        obtain ⟨m, hm, hP⟩ := ih hk
        exact ⟨m.succ, congrArg Fin.succ hm, hP⟩

/-! ### Pure-measurement circuits -/

@[simp] theorem numMeas_map_mpp (l : List (Pauli ι)) :
    numMeas (l.map CircuitInstr.mpp) = l.length := by
  induction l with
  | nil => rfl
  | cons P l ih => simp [ih]

theorem measStep_map_mpp (l : List (Pauli ι)) (m : Fin (numMeas (l.map CircuitInstr.mpp))) :
    (measStep (l.map CircuitInstr.mpp) m).val = m.val := by
  induction l with
  | nil => exact Fin.elim0 m
  | cons P l ih =>
    refine Fin.cases rfl (fun m' => ?_) m
    change (measStep (CircuitInstr.mpp P :: l.map CircuitInstr.mpp) m'.succ).val = m'.succ.val
    rw [measStep_cons_mpp_succ, Fin.val_succ, Fin.val_succ, ih m']

theorem measPauli_map_mpp (l : List (Pauli ι)) (m : Fin (numMeas (l.map CircuitInstr.mpp))) :
    measPauli (l.map CircuitInstr.mpp) m =
      l[m.val]'(by simpa [numMeas_map_mpp] using m.isLt) := by
  induction l with
  | nil => exact Fin.elim0 m
  | cons P l ih =>
    refine Fin.cases rfl (fun m' => ?_) m
    change measPauli (CircuitInstr.mpp P :: l.map CircuitInstr.mpp) m'.succ = _
    rw [measPauli_cons_mpp_succ, ih m']
    rfl

end Structure

section CliffordAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the Pauli automorphisms of all Clifford gates in `c`, with the first gate
applied rightmost (matching `CliffordCircuit.toPauliAut`). -/
def cliffordAut : FlatCircuit ι → PauliAut ι
  | [] => 1
  | instr :: c => cliffordAut c * instr.toPauliAut

@[simp] theorem cliffordAut_nil : cliffordAut ([] : FlatCircuit ι) = 1 := rfl

@[simp] theorem cliffordAut_cons (instr : CircuitInstr ι) (c : FlatCircuit ι) :
    cliffordAut (instr :: c) = cliffordAut c * instr.toPauliAut := rfl

@[simp] theorem cliffordAut_append (c₁ c₂ : FlatCircuit ι) :
    cliffordAut (c₁ ++ c₂) = cliffordAut c₂ * cliffordAut c₁ := by
  induction c₁ with
  | nil => simp
  | cons instr c₁ ih => rw [List.cons_append, cliffordAut_cons, ih, cliffordAut_cons, mul_assoc]

@[simp] theorem cliffordAut_map_mpp (l : List (Pauli ι)) :
    cliffordAut (l.map CircuitInstr.mpp) = 1 := by
  induction l with
  | nil => rfl
  | cons P l ih => simp [ih]

/-- The product of all Clifford gates in the first `t` instructions of `c` (`c.take t`). -/
def cliffordPrefix (c : FlatCircuit ι) (t : ℕ) : PauliAut ι :=
  cliffordAut (c.take t)

@[simp] theorem cliffordPrefix_zero (c : FlatCircuit ι) : c.cliffordPrefix 0 = 1 := rfl

/-- Advancing the prefix past step `k` multiplies on the left by `c[k].toPauliAut`. -/
theorem cliffordPrefix_succ (c : FlatCircuit ι) {k : ℕ} (hk : k < c.length) :
    c.cliffordPrefix (k + 1) = (c[k]'hk).toPauliAut * c.cliffordPrefix k := by
  unfold cliffordPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, cliffordAut_append]
  simp [cliffordAut]

@[simp] theorem cliffordPrefix_map_mpp (l : List (Pauli ι)) (t : ℕ) :
    cliffordPrefix (l.map CircuitInstr.mpp) t = 1 := by
  unfold cliffordPrefix
  rw [← List.map_take, cliffordAut_map_mpp]

/-- The Clifford automorphism acting between steps `t₁` and `t₂`:
`c.cliffordPrefix t₂ * (c.cliffordPrefix t₁)⁻¹`. For `t₁ ≤ t₂`, this is the product of all
Clifford gates in steps `t₁, …, t₂ - 1`. -/
def cliffordBetween (c : FlatCircuit ι) (t₁ t₂ : ℕ) : PauliAut ι :=
  c.cliffordPrefix t₂ * (c.cliffordPrefix t₁)⁻¹

@[simp] theorem cliffordBetween_self (c : FlatCircuit ι) (t : ℕ) :
    c.cliffordBetween t t = 1 :=
  mul_inv_cancel _

@[simp] theorem cliffordBetween_zero (c : FlatCircuit ι) (t : ℕ) :
    c.cliffordBetween 0 t = c.cliffordPrefix t := by
  simp [cliffordBetween]

theorem cliffordBetween_mul_cliffordBetween (c : FlatCircuit ι) (t₁ t₂ t₃ : ℕ) :
    c.cliffordBetween t₂ t₃ * c.cliffordBetween t₁ t₂ = c.cliffordBetween t₁ t₃ := by
  simp [cliffordBetween, mul_assoc]

@[simp] theorem cliffordBetween_inv (c : FlatCircuit ι) (t₁ t₂ : ℕ) :
    (c.cliffordBetween t₁ t₂)⁻¹ = c.cliffordBetween t₂ t₁ := by
  simp [cliffordBetween]

theorem cliffordBetween_succ_right (c : FlatCircuit ι) (t : ℕ) {k : ℕ} (hk : k < c.length) :
    c.cliffordBetween t (k + 1) = (c[k]'hk).toPauliAut * c.cliffordBetween t k := by
  simp [cliffordBetween, cliffordPrefix_succ c hk, mul_assoc]

@[simp] theorem cliffordBetween_map_mpp (l : List (Pauli ι)) (t₁ t₂ : ℕ) :
    cliffordBetween (l.map CircuitInstr.mpp) t₁ t₂ = 1 := by
  simp [cliffordBetween]

/-! ### Spacetime Pauli fault propagation and cumulative fault record -/

/-- The measurement-outcome flip vector produced by a single spacetime Pauli fault `E` injected
immediately before step `t : Fin (c.length + 1)`: `E` propagates forward through all Clifford
gates between step `t` and each later measurement `m`, flipping outcome `m` if and only if the
propagated error anticommutes with `c.measPauli m` (Delfosse–Paetznick `2304.05943v2`,
Proposition 1). -/
def pauliFlipVec (c : FlatCircuit ι) (t : Fin (c.length + 1)) (E : Pauli ι) :
    Fin c.numMeas → F2 :=
  fun m =>
    if t.val ≤ (c.measStep m).val then
      Symp.form (c.cliffordBetween t.val (c.measStep m).val E).toSymp (c.measPauli m).toSymp
    else 0

/-- Pauli faults compose linearly modulo `2` in the measurement record. -/
theorem pauliFlipVec_mul (c : FlatCircuit ι) (t : Fin (c.length + 1)) (E E' : Pauli ι) :
    c.pauliFlipVec t (E * E') = c.pauliFlipVec t E + c.pauliFlipVec t E' := by
  funext m
  simp only [pauliFlipVec, Pi.add_apply]
  split_ifs
  · rw [map_mul, GenPauli.toSymp_mul, map_add, LinearMap.add_apply]
  · simp

@[simp] theorem pauliFlipVec_one (c : FlatCircuit ι) (t : Fin (c.length + 1)) :
    c.pauliFlipVec t 1 = 0 := by
  funext m
  simp [pauliFlipVec]

/-- Global phases never flip measurement outcomes. -/
@[simp] theorem pauliFlipVec_scalar (c : FlatCircuit ι) (t : Fin (c.length + 1)) (a : ZMod 4) :
    c.pauliFlipVec t (Pauli.scalar a) = 0 := by
  funext m
  simp [pauliFlipVec]

@[simp] theorem pauliFlipVec_neg (c : FlatCircuit ι) (t : Fin (c.length + 1)) (E : Pauli ι) :
    c.pauliFlipVec t (-E) = c.pauliFlipVec t E := by
  rw [GenPauli.neg_eq_scalar_mul, pauliFlipVec_mul, pauliFlipVec_scalar, zero_add]

@[simp] theorem pauliFlipVec_inv (c : FlatCircuit ι) (t : Fin (c.length + 1)) (E : Pauli ι) :
    c.pauliFlipVec t E⁻¹ = c.pauliFlipVec t E := by
  funext m
  simp only [pauliFlipVec]
  split_ifs
  · rw [map_inv, GenPauli.toSymp_inv, map_neg, LinearMap.neg_apply, F2.neg_eq]
  · rfl

/-- The flip vector of a spacetime Pauli fault depends only on its symplectic class. -/
theorem pauliFlipVec_congr (c : FlatCircuit ι) (t : Fin (c.length + 1)) {E E' : Pauli ι}
    (h : E.toSymp = E'.toSymp) :
    c.pauliFlipVec t E = c.pauliFlipVec t E' := by
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h
  rw [pauliFlipVec_mul, pauliFlipVec_scalar, zero_add]

/-- A Pauli fault injected after the last instruction of `c` flips no measurement in `c`. -/
@[simp] theorem pauliFlipVec_last (c : FlatCircuit ι) (E : Pauli ι) :
    c.pauliFlipVec (Fin.last c.length) E = 0 := by
  funext m
  simp only [pauliFlipVec, Fin.val_last, Pi.zero_apply, ite_eq_right_iff]
  intro h
  exact absurd (lt_of_le_of_lt h (c.measStep m).isLt) (lt_irrefl _)

/-- Linearity of `pauliFlipVec` over finite sums of symplectic vectors. -/
theorem pauliFlipVec_sum {α : Type*} (c : FlatCircuit ι) (t : Fin (c.length + 1))
    (s : Finset α) (v : α → Symp ι F2) :
    c.pauliFlipVec t (Pauli.ofSymp (∑ i ∈ s, v i)) =
      ∑ i ∈ s, c.pauliFlipVec t (Pauli.ofSymp (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact (pauliFlipVec_congr c t (by simp)).trans (pauliFlipVec_one c t)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, GenPauli.ofSymp_add,
      pauliFlipVec_mul, pauliFlipVec_scalar, zero_add, pauliFlipVec_mul, ih]

/-- Linearity of `pauliFlipVec` over list products of Pauli operators. -/
theorem pauliFlipVec_listProd (c : FlatCircuit ι) (t : Fin (c.length + 1)) (Es : List (Pauli ι)) :
    c.pauliFlipVec t Es.prod = (Es.map (c.pauliFlipVec t)).sum := by
  induction Es with
  | nil => simp
  | cons E Es ih => rw [List.prod_cons, pauliFlipVec_mul, ih, List.map_cons, List.sum_cons]

/-- Auxiliary recursion computing the cumulative propagated Pauli error immediately before step `k`.
At `k = 0`, the error is `faults 0`; advancing past step `k` conjugates the accumulated error by
`c[k].toPauliAut` (identity for `mpp`, Clifford conjugation for `gate`) and multiplies on the left
by `faults (k + 1)`. -/
def cumErrAux (c : FlatCircuit ι) (faults : Fin (c.length + 1) → Pauli ι) :
    (k : ℕ) → k ≤ c.length → Pauli ι
  | 0, _ => faults ⟨0, Nat.zero_lt_succ _⟩
  | k + 1, hk =>
    faults ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
      (c[k]'(Nat.lt_of_succ_le hk)).toPauliAut (cumErrAux c faults k (Nat.le_of_succ_le hk))

/-- The cumulative propagated Pauli error immediately before step `k : Fin (c.length + 1)` under
the step-wise fault assignment `faults`. -/
def cumErr (c : FlatCircuit ι) (faults : Fin (c.length + 1) → Pauli ι)
    (k : Fin (c.length + 1)) : Pauli ι :=
  c.cumErrAux faults k.val (Nat.le_of_lt_succ k.isLt)

@[simp] theorem cumErr_zero (c : FlatCircuit ι) (faults : Fin (c.length + 1) → Pauli ι) :
    c.cumErr faults 0 = faults 0 := rfl

theorem cumErr_succ (c : FlatCircuit ι) (faults : Fin (c.length + 1) → Pauli ι)
    (k : Fin c.length) :
    c.cumErr faults k.succ =
      faults k.succ * (c[k.val]'k.isLt).toPauliAut (c.cumErr faults k.castSucc) := rfl

theorem cumErr_succ_gate (c : FlatCircuit ι) (faults : Fin (c.length + 1) → Pauli ι)
    (k : Fin c.length) {g : CliffordGate ι} (hk : c[k.val]'k.isLt = .gate g) :
    c.cumErr faults k.succ = faults k.succ * g.toPauliAut (c.cumErr faults k.castSucc) := by
  rw [cumErr_succ, hk, CircuitInstr.toPauliAut_gate]

theorem cumErr_succ_mpp (c : FlatCircuit ι) (faults : Fin (c.length + 1) → Pauli ι)
    (k : Fin c.length) {P : Pauli ι} (hk : c[k.val]'k.isLt = .mpp P) :
    c.cumErr faults k.succ = faults k.succ * c.cumErr faults k.castSucc := by
  rw [cumErr_succ, hk, CircuitInstr.toPauliAut_mpp, PauliAut.one_apply]

/-- Closed-form symplectic vector of the cumulative error: at step `k`, `(c.cumErr faults k).toSymp`
is the sum over all steps `t ≤ k` of the propagated symplectic vectors of `faults t`. -/
theorem toSymp_cumErr (c : FlatCircuit ι) (faults : Fin (c.length + 1) → Pauli ι)
    (k : Fin (c.length + 1)) :
    (c.cumErr faults k).toSymp =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (c.length + 1) => t.val ≤ k.val),
        (c.cliffordBetween t.val k.val (faults t)).toSymp := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    have hfilt : (Finset.univ.filter fun t : Fin (c.length + 1) => t.val ≤ 0) = {0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      exact Nat.le_zero
    rw [hfilt, Finset.sum_singleton]
    change (c.cumErr faults 0).toSymp = _
    simp
  | succ k ih =>
    have hk_lt : k < c.length := Nat.lt_of_succ_lt_succ hk
    have hk_le : k < c.length + 1 := Nat.lt_trans hk_lt (Nat.lt_succ_self _)
    let kFin : Fin c.length := ⟨k, hk_lt⟩
    have hstep : (⟨k + 1, hk⟩ : Fin (c.length + 1)) = kFin.succ := rfl
    have hcast : (⟨k, hk_le⟩ : Fin (c.length + 1)) = kFin.castSucc := rfl
    have hfilt :
        (Finset.univ.filter fun t : Fin (c.length + 1) => t.val ≤ k + 1) =
          insert kFin.succ (Finset.univ.filter fun t : Fin (c.length + 1) => t.val ≤ k) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.val_succ, kFin]
      omega
    have hnot :
        kFin.succ ∉ Finset.univ.filter (fun t : Fin (c.length + 1) => t.val ≤ k) := by
      simp [kFin]
    rw [hstep, cumErr_succ, GenPauli.toSymp_mul, PauliAut.toSymp_apply, ← hcast, ih hk_le,
      show ((c[kFin.val]'kFin.isLt).toPauliAut.symplecticMatrix *ᵥ _) =
          Matrix.mulVecLin (c[kFin.val]'kFin.isLt).toPauliAut.symplecticMatrix _ from rfl,
      map_sum]
    change (faults kFin.succ).toSymp +
        ∑ t ∈ Finset.univ.filter (fun t : Fin (c.length + 1) => t.val ≤ k),
          (c[kFin.val]'kFin.isLt).toPauliAut.symplecticMatrix *ᵥ
            (c.cliffordBetween t.val k (faults t)).toSymp =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (c.length + 1) => t.val ≤ k + 1),
        (c.cliffordBetween t.val (k + 1) (faults t)).toSymp
    rw [hfilt, Finset.sum_insert hnot]
    congr 1
    · simp [kFin]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [← PauliAut.toSymp_apply, ← PauliAut.mul_apply, ← cliffordBetween_succ_right c t.val hk_lt]

/-- The total measurement-outcome flip vector produced by sequential accumulation of Pauli faults
`faults` together with classical readout flips `ro`. -/
def recordShift (c : FlatCircuit ι) (faults : Fin (c.length + 1) → Pauli ι)
    (ro : Fin c.numMeas → F2) : Fin c.numMeas → F2 :=
  fun m =>
    Symp.form (c.cumErr faults (c.measStep m).castSucc).toSymp (c.measPauli m).toSymp + ro m

/-- **Spacetime fault propagation theorem** (Delfosse–Paetznick `2304.05943v2`, Proposition 1):
the measurement-outcome flip vector produced by sequential fault accumulation `cumErr` plus readout
errors `ro` equals the linear superposition of the single-fault flip vectors `pauliFlipVec` plus
`ro`. -/
theorem recordShift_eq_sum_pauliFlipVec (c : FlatCircuit ι)
    (faults : Fin (c.length + 1) → Pauli ι) (ro : Fin c.numMeas → F2) :
    c.recordShift faults ro = (∑ t : Fin (c.length + 1), c.pauliFlipVec t (faults t)) + ro := by
  funext m
  simp only [recordShift, Pi.add_apply, Finset.sum_apply, pauliFlipVec]
  congr 1
  rw [toSymp_cumErr, Fin.val_castSucc, map_sum, LinearMap.sum_apply, Finset.sum_filter]

/-! ### Back-propagated detector operators and duality -/

/-- The symplectic vector obtained by back-propagating a measurement parity mask
`w : Fin c.numMeas → F2` to the initial state (step `0`), reversing all Clifford gates preceding
each measured operator. -/
def backPropSymp (c : FlatCircuit ι) (w : Fin c.numMeas → F2) : Symp ι F2 :=
  ∑ m : Fin c.numMeas, w m • ((c.cliffordPrefix (c.measStep m).val)⁻¹ (c.measPauli m)).toSymp

/-- The symplectic vector obtained by back-propagating all measurements at steps `≥ t` in a parity
mask `w` to spacetime slice `t : Fin (c.length + 1)` (the detecting region / spackle operator at
step `t`). -/
def backPropSympAt (c : FlatCircuit ι) (t : Fin (c.length + 1)) (w : Fin c.numMeas → F2) :
    Symp ι F2 :=
  ∑ m : Fin c.numMeas,
    if t.val ≤ (c.measStep m).val then
      w m • ((c.cliffordBetween t.val (c.measStep m).val)⁻¹ (c.measPauli m)).toSymp
    else 0

@[simp] theorem backPropSympAt_zero (c : FlatCircuit ι) (w : Fin c.numMeas → F2) :
    c.backPropSympAt 0 w = c.backPropSymp w := by
  simp [backPropSympAt, backPropSymp]

@[simp] theorem backPropSymp_zero (c : FlatCircuit ι) :
    c.backPropSymp 0 = 0 := by
  simp [backPropSymp]

theorem backPropSymp_add (c : FlatCircuit ι) (w₁ w₂ : Fin c.numMeas → F2) :
    c.backPropSymp (w₁ + w₂) = c.backPropSymp w₁ + c.backPropSymp w₂ := by
  simp only [backPropSymp, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- **Spacetime back-propagation duality at step `t`**: a Pauli fault `E` at step `t` flips the
parity check `w` if and only if `E` anticommutes with the back-propagated check operator
`c.backPropSympAt t w`. -/
theorem dotProduct_pauliFlipVec_eq_form_backPropAt (c : FlatCircuit ι)
    (t : Fin (c.length + 1)) (w : Fin c.numMeas → F2) (E : Pauli ι) :
    w ⬝ᵥ c.pauliFlipVec t E = Symp.form E.toSymp (c.backPropSympAt t w) := by
  simp only [dotProduct, pauliFlipVec, backPropSympAt, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [map_smul, smul_eq_mul]
    congr 1
    let φ := c.cliffordBetween t.val (c.measStep m).val
    have hinv := PauliAut.form_toSymp_apply φ⁻¹ (φ E) (c.measPauli m)
    rw [PauliAut.inv_apply_apply] at hinv
    exact hinv.symm
  · simp

/-- **Initial-state back-propagation duality**: an initial-state Pauli error `E` at step `0` flips
the measurement parity check `w` if and only if `E` anticommutes with `c.backPropSymp w`. -/
theorem dotProduct_pauliFlipVec_eq_form_backProp (c : FlatCircuit ι)
    (w : Fin c.numMeas → F2) (E : Pauli ι) :
    w ⬝ᵥ c.pauliFlipVec 0 E = Symp.form E.toSymp (c.backPropSymp w) := by
  rw [dotProduct_pauliFlipVec_eq_form_backPropAt, backPropSympAt_zero]

end CliffordAction

end FlatCircuit

/-! ### Fault models, detectors, and the Detector Error Model (DEM) -/

/-- An elementary spacetime Pauli-plus-readout fault model on a flat stabilizer circuit `c`
(Derks et al. `2407.13826v3`, Section 2.1): a finite index type `Mech` of elementary fault
mechanisms, each injecting a Pauli fault `pauli μ` at step `step μ` and flipping measurement
readouts according to `roFlip μ`. -/
structure FaultModel.{u, v} {ι : Type u} (c : FlatCircuit ι) : Type (max u (v + 1)) where
  /-- The finite index type of elementary fault mechanisms. -/
  Mech : Type v
  /-- Fintype instance on fault mechanisms. -/
  [fintypeMech : Fintype Mech]
  /-- Decidable equality on fault mechanisms. -/
  [decEqMech : DecidableEq Mech]
  /-- Circuit step at which mechanism `μ` injects its Pauli fault. -/
  step : Mech → Fin (c.length + 1)
  /-- Pauli operator injected by mechanism `μ` at `step μ`. -/
  pauli : Mech → Pauli ι
  /-- Classical measurement-readout bit-flip mask induced by mechanism `μ`. -/
  roFlip : Mech → (Fin c.numMeas → F2)

attribute [instance] FaultModel.fintypeMech FaultModel.decEqMech

namespace FaultModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : FlatCircuit ι}

/-- The measurement-record flip vector produced by a single elementary fault mechanism `μ`. -/
def flipVec (Λ : FaultModel c) (μ : Λ.Mech) : Fin c.numMeas → F2 :=
  c.pauliFlipVec (Λ.step μ) (Λ.pauli μ) + Λ.roFlip μ

/-- The measurement-flip matrix of `Λ`: column `μ` is `Λ.flipVec μ`. -/
def flipMatrix (Λ : FaultModel c) : Matrix (Fin c.numMeas) Λ.Mech F2 :=
  Matrix.of fun m μ => Λ.flipVec μ m

/-- The canonical phase-free Pauli fault assignment at each step `t` combining all mechanisms in
`f : Finset Λ.Mech` that act at step `t`. -/
def combinedPauli (Λ : FaultModel c) (f : Finset Λ.Mech) : Fin (c.length + 1) → Pauli ι :=
  fun t => Pauli.ofSymp (∑ μ ∈ f.filter (fun μ => Λ.step μ = t), (Λ.pauli μ).toSymp)

/-- The combined classical readout flip vector of a subset `f : Finset Λ.Mech` of mechanisms. -/
def combinedRo (Λ : FaultModel c) (f : Finset Λ.Mech) : Fin c.numMeas → F2 :=
  ∑ μ ∈ f, Λ.roFlip μ

/-- The linear superposition of single-mechanism measurement flip vectors for a subset
`f : Finset Λ.Mech` of fault mechanisms. -/
def rShift (Λ : FaultModel c) (f : Finset Λ.Mech) : Fin c.numMeas → F2 :=
  ∑ μ ∈ f, Λ.flipVec μ

/-- Multiplying `Λ.flipMatrix` by the indicator vector of a mechanism subset `f` yields
`Λ.rShift f`. -/
theorem flipMatrix_mulVec_indicator (Λ : FaultModel c) (f : Finset Λ.Mech) :
    Λ.flipMatrix *ᵥ F2.indicator f = Λ.rShift f := by
  funext m
  simp only [flipMatrix, rShift, Matrix.mulVec, dotProduct, Matrix.of_apply, F2.indicator_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_apply]

/-- For ANY step-wise Pauli fault assignment `faults` whose symplectic class at each step `t`
equals the sum of the classes of mechanisms in `f` at step `t` (independent of multiplication order
and global phases), sequential fault propagation `c.recordShift faults (Λ.combinedRo f)` equals
`Λ.rShift f`. -/
theorem recordShift_eq_rShift_of_toSymp (Λ : FaultModel c) (f : Finset Λ.Mech)
    (faults : Fin (c.length + 1) → Pauli ι)
    (hf : ∀ t, (faults t).toSymp = ∑ μ ∈ f.filter (fun μ => Λ.step μ = t), (Λ.pauli μ).toSymp) :
    c.recordShift faults (Λ.combinedRo f) = Λ.rShift f := by
  rw [FlatCircuit.recordShift_eq_sum_pauliFlipVec]
  have hsum :
      (∑ t : Fin (c.length + 1), c.pauliFlipVec t (faults t)) =
        ∑ μ ∈ f, c.pauliFlipVec (Λ.step μ) (Λ.pauli μ) := by
    calc ∑ t : Fin (c.length + 1), c.pauliFlipVec t (faults t)
        = ∑ t : Fin (c.length + 1),
            c.pauliFlipVec t (Pauli.ofSymp
              (∑ μ ∈ f.filter (fun μ => Λ.step μ = t), (Λ.pauli μ).toSymp)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          exact c.pauliFlipVec_congr t (by rw [hf t, GenPauli.toSymp_ofSymp])
      _ = ∑ t : Fin (c.length + 1),
            ∑ μ ∈ f.filter (fun μ => Λ.step μ = t),
              c.pauliFlipVec (Λ.step μ) (Λ.pauli μ) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [FlatCircuit.pauliFlipVec_sum]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          have hstep : Λ.step μ = t := (Finset.mem_filter.1 hμ).2
          rw [hstep]
          exact c.pauliFlipVec_congr t (GenPauli.toSymp_ofSymp _)
      _ = ∑ μ ∈ f, c.pauliFlipVec (Λ.step μ) (Λ.pauli μ) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hsum, combinedRo, ← Finset.sum_add_distrib]
  rfl

/-- Sequential fault accumulation of `Λ.combinedPauli f` and `Λ.combinedRo f` equals
`Λ.rShift f`. -/
theorem recordShift_combined_eq_rShift (Λ : FaultModel c) (f : Finset Λ.Mech) :
    c.recordShift (Λ.combinedPauli f) (Λ.combinedRo f) = Λ.rShift f :=
  Λ.recordShift_eq_rShift_of_toSymp f (Λ.combinedPauli f) fun _ => GenPauli.toSymp_ofSymp _

end FaultModel

/-- Detector and logical observable parity-check data on the measurement record of a flat circuit
`c` (Derks et al. `2407.13826v3`, Definitions 2.3–2.5). -/
structure DetectorData {ι : Type*} (c : FlatCircuit ι) (D O : Type*)
    [Fintype D] [Fintype O] where
  /-- Detector matrix: row `d` specifies the measurement subset XORed to form detector `d`. -/
  det : Matrix D (Fin c.numMeas) F2
  /-- Observable matrix: row `o` specifies the measurement subset XORed to form logical observable
  `o`. -/
  obs : Matrix O (Fin c.numMeas) F2

/-- A measurement parity check `w : Fin c.numMeas → F2` is deterministic for an initial state in
the stabilizer code `S` if its back-propagated initial-state symplectic vector belongs to `S.hat`.
-/
def DeterministicCheck {ι : Type*} [Fintype ι] [DecidableEq ι] (c : FlatCircuit ι)
    (S : StabCode ι) (w : Fin c.numMeas → F2) : Prop :=
  c.backPropSymp w ∈ S.hat

section DeterministicCheck

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem deterministicCheck_zero (c : FlatCircuit ι) (S : StabCode ι) :
    DeterministicCheck c S 0 := by
  rw [DeterministicCheck, FlatCircuit.backPropSymp_zero]
  exact S.hat.zero_mem

theorem deterministicCheck_add {c : FlatCircuit ι} {S : StabCode ι} {w₁ w₂ : Fin c.numMeas → F2}
    (h₁ : DeterministicCheck c S w₁) (h₂ : DeterministicCheck c S w₂) :
    DeterministicCheck c S (w₁ + w₂) := by
  rw [DeterministicCheck, FlatCircuit.backPropSymp_add]
  exact S.hat.add_mem h₁ h₂

/-- Any measurement parity check whose back-propagated check operator vanishes is deterministic for
every stabilizer code `S`. -/
theorem deterministicCheck_of_backPropSymp_eq_zero {c : FlatCircuit ι} {w : Fin c.numMeas → F2}
    (hw : c.backPropSymp w = 0) (S : StabCode ι) :
    DeterministicCheck c S w := by
  rw [DeterministicCheck, hw]
  exact S.hat.zero_mem

/-- A check is deterministic for the trivial stabilizer `⊥` if and only if its back-propagated
symplectic vector is zero. -/
theorem deterministicCheck_bot_iff {c : FlatCircuit ι} {w : Fin c.numMeas → F2} :
    DeterministicCheck c ⊥ w ↔ c.backPropSymp w = 0 := by
  rw [DeterministicCheck, StabCode.hat_bot, Submodule.mem_bot]

/-- An initial-state error in the normalizer `S.normalizer` (in particular any initial stabilizer
error in `S`) never flips a deterministic check. -/
theorem DeterministicCheck.dotProduct_pauliFlipVec_eq_zero {c : FlatCircuit ι} {S : StabCode ι}
    {w : Fin c.numMeas → F2} (hw : DeterministicCheck c S w) {E : Pauli ι}
    (hE : E ∈ S.normalizer) :
    w ⬝ᵥ c.pauliFlipVec 0 E = 0 := by
  rw [FlatCircuit.dotProduct_pauliFlipVec_eq_form_backProp]
  have hmem : E.toSymp ∈ Symp.dual S.hat := StabCode.mem_normalizer_iff_toSymp.1 hE
  exact Symp.mem_dual'.1 hmem (c.backPropSymp w) hw

theorem DeterministicCheck.dotProduct_pauliFlipVec_eq_zero_of_mem {c : FlatCircuit ι}
    {S : StabCode ι} {w : Fin c.numMeas → F2} (hw : DeterministicCheck c S w) {E : Pauli ι}
    (hE : E ∈ S) :
    w ⬝ᵥ c.pauliFlipVec 0 E = 0 :=
  hw.dotProduct_pauliFlipVec_eq_zero (StabCode.le_normalizer S hE)

end DeterministicCheck

namespace DetectorData

variable {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]
variable {c : FlatCircuit ι}

/-- `δ` has deterministic detectors relative to an initial stabilizer code `S` if every detector
row `δ.det.row d` back-propagates to an element of `S.hat`. -/
def IsDeterministic (δ : DetectorData c D O) (S : StabCode ι) : Prop :=
  ∀ d : D, DeterministicCheck c S (δ.det.row d)

/-- Every logical observable row of `δ` back-propagates into the normalizer `Symp.dual S.hat`
(so initial stabilizer errors never flip logical observables). -/
def ObsInNormalizer (δ : DetectorData c D O) (S : StabCode ι) : Prop :=
  ∀ o : O, c.backPropSymp (δ.obs.row o) ∈ Symp.dual S.hat

/-- For a stabilizer state `S` (`S.numLogical = 0`), every detector row and every observable row
is deterministic (`backPropSymp ∈ S.hat`). -/
def IsStateDeterministic (δ : DetectorData c D O) (S : StabCode ι) : Prop :=
  δ.IsDeterministic S ∧ ∀ o : O, DeterministicCheck c S (δ.obs.row o)

/-- Initial errors in `S.normalizer` (in particular initial stabilizer errors in `S`) never
trigger any detector of a deterministic detector set. -/
theorem IsDeterministic.det_mulVec_pauliFlipVec_eq_zero {δ : DetectorData c D O} {S : StabCode ι}
    (hdet : δ.IsDeterministic S) {E : Pauli ι} (hE : E ∈ S.normalizer) :
    δ.det *ᵥ c.pauliFlipVec 0 E = 0 := by
  funext d
  exact (hdet d).dotProduct_pauliFlipVec_eq_zero hE

theorem IsDeterministic.det_mulVec_pauliFlipVec_eq_zero_of_mem {δ : DetectorData c D O}
    {S : StabCode ι} (hdet : δ.IsDeterministic S) {E : Pauli ι} (hE : E ∈ S) :
    δ.det *ᵥ c.pauliFlipVec 0 E = 0 :=
  hdet.det_mulVec_pauliFlipVec_eq_zero (StabCode.le_normalizer S hE)

/-- Initial stabilizer errors in `S` never flip logical observables whose back-propagated check
operators lie in the normalizer `Symp.dual S.hat`. -/
theorem ObsInNormalizer.obs_mulVec_pauliFlipVec_eq_zero_of_mem {δ : DetectorData c D O}
    {S : StabCode ι} (hobs : δ.ObsInNormalizer S) {E : Pauli ι} (hE : E ∈ S) :
    δ.obs *ᵥ c.pauliFlipVec 0 E = 0 := by
  funext o
  change δ.obs.row o ⬝ᵥ c.pauliFlipVec 0 E = 0
  rw [FlatCircuit.dotProduct_pauliFlipVec_eq_form_backProp]
  exact Symp.mem_dual.1 (hobs o) E.toSymp (StabCode.toSymp_mem_hat hE)

/-- On a stabilizer state (`S.numLogical = 0`), observables in the normalizer are automatically
deterministic (`IsStateDeterministic`). -/
theorem isStateDeterministic_iff_of_numLogical_eq_zero {δ : DetectorData c D O} {S : StabCode ι}
    (hS : S.numLogical = 0) :
    δ.IsStateDeterministic S ↔ δ.IsDeterministic S ∧ δ.ObsInNormalizer S := by
  have hdual : Symp.dual S.hat = S.hat := (StabCode.numLogical_eq_zero_iff S).1 hS
  simp [IsStateDeterministic, ObsInNormalizer, DeterministicCheck, hdual]

end DetectorData

/-- The **Detector Error Model (DEM)** associated to a flat stabilizer circuit `c`, detector /
observable specification `δ`, and elementary fault model `Λ`, packaged as a binary distance problem
`DistProblem D O Λ.Mech` (Derks et al. `2407.13826v3`, Definition 2.9; Beverland et al.
`2401.12017v2`, Definition III.1). -/
def dem {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]
    (c : FlatCircuit ι) (δ : DetectorData c D O) (Λ : FaultModel c) :
    DistProblem D O Λ.Mech where
  H := δ.det * (Matrix.of fun m μ => Λ.flipVec μ m)
  L := δ.obs * (Matrix.of fun m μ => Λ.flipVec μ m)

theorem dem_H_apply {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]
    (c : FlatCircuit ι) (δ : DetectorData c D O) (Λ : FaultModel c) (d : D) (μ : Λ.Mech) :
    (dem c δ Λ).H d μ = (δ.det *ᵥ Λ.flipVec μ) d := rfl

theorem dem_L_apply {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]
    (c : FlatCircuit ι) (δ : DetectorData c D O) (Λ : FaultModel c) (o : O) (μ : Λ.Mech) :
    (dem c δ Λ).L o μ = (δ.obs *ᵥ Λ.flipVec μ) o := rfl

/-- **Combinatorial soundness of the Detector Error Model (`dem_sound_comb`)**
(Delfosse–Paetznick `2304.05943v2`, Proposition 1; Derks et al. `2407.13826v3`, Definition 2.9):
for any subset `f : Finset Λ.Mech` of elementary fault mechanisms, the detector syndrome and logical
observable flip computed from the measurement record shift `Λ.rShift f` equal the DEM matrix-vector
products `(dem c δ Λ).H *ᵥ F2.indicator f` and `(dem c δ Λ).L *ᵥ F2.indicator f`. -/
theorem dem_sound_comb {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]
    (c : FlatCircuit ι) (δ : DetectorData c D O) (Λ : FaultModel c) (f : Finset Λ.Mech) :
    δ.det *ᵥ Λ.rShift f = (dem c δ Λ).H *ᵥ F2.indicator f ∧
      δ.obs *ᵥ Λ.rShift f = (dem c δ Λ).L *ᵥ F2.indicator f := by
  constructor
  · change δ.det *ᵥ Λ.rShift f = (δ.det * Λ.flipMatrix) *ᵥ F2.indicator f
    rw [← Matrix.mulVec_mulVec, Λ.flipMatrix_mulVec_indicator f]
  · change δ.obs *ᵥ Λ.rShift f = (δ.obs * Λ.flipMatrix) *ᵥ F2.indicator f
    rw [← Matrix.mulVec_mulVec, Λ.flipMatrix_mulVec_indicator f]

/-- **Sequential-execution combinatorial soundness of the DEM**: for any subset `f` of elementary
fault mechanisms and any step-wise Pauli fault assignment `faults` realizing the symplectic class of
`f` at every step (in particular `Λ.combinedPauli f`), the detector syndrome and observable flip of
the sequential fault shift `c.recordShift faults (Λ.combinedRo f)` equal the DEM products. -/
theorem dem_sound_recordShift_of_toSymp {ι D O : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype D] [Fintype O] (c : FlatCircuit ι) (δ : DetectorData c D O) (Λ : FaultModel c)
    (f : Finset Λ.Mech) (faults : Fin (c.length + 1) → Pauli ι)
    (hf : ∀ t, (faults t).toSymp = ∑ μ ∈ f.filter (fun μ => Λ.step μ = t), (Λ.pauli μ).toSymp) :
    δ.det *ᵥ c.recordShift faults (Λ.combinedRo f) = (dem c δ Λ).H *ᵥ F2.indicator f ∧
      δ.obs *ᵥ c.recordShift faults (Λ.combinedRo f) = (dem c δ Λ).L *ᵥ F2.indicator f := by
  rw [Λ.recordShift_eq_rShift_of_toSymp f faults hf]
  exact dem_sound_comb c δ Λ f

/-- Sequential-execution combinatorial soundness for `Λ.combinedPauli f` and `Λ.combinedRo f`. -/
theorem dem_sound_recordShift {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]
    (c : FlatCircuit ι) (δ : DetectorData c D O) (Λ : FaultModel c) (f : Finset Λ.Mech) :
    δ.det *ᵥ c.recordShift (Λ.combinedPauli f) (Λ.combinedRo f) =
        (dem c δ Λ).H *ᵥ F2.indicator f ∧
      δ.obs *ᵥ c.recordShift (Λ.combinedPauli f) (Λ.combinedRo f) =
        (dem c δ Λ).L *ᵥ F2.indicator f := by
  rw [Λ.recordShift_combined_eq_rShift f]
  exact dem_sound_comb c δ Λ f

/-- The fault distance (minimum weight of an undetectable logical fault) of a DEM: the minimum
Hamming weight of a mechanism vector `f : Λ.Mech → F2` satisfying `(dem c δ Λ).IsLogical f`
(and `⊤` when no logical fault exists). -/
noncomputable def faultMinWt {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]
    (c : FlatCircuit ι) (δ : DetectorData c D O) (Λ : FaultModel c) : ℕ∞ :=
  ⨅ f : {f : Λ.Mech → F2 // (dem c δ Λ).IsLogical f}, (hammingNorm f.val : ℕ∞)

/-- `d ≤ faultMinWt c δ Λ` if and only if the DEM has distance at least `d` as a `DistProblem`. -/
theorem le_faultMinWt_iff {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]
    (c : FlatCircuit ι) (δ : DetectorData c D O) (Λ : FaultModel c) {d : ℕ} :
    (d : ℕ∞) ≤ faultMinWt c δ Λ ↔ (dem c δ Λ).DistGE d := by
  rw [faultMinWt, le_iInf_iff, DistProblem.DistGE]
  constructor
  · intro h f hf
    exact Nat.cast_le.1 (h ⟨f, hf⟩)
  · rintro h ⟨f, hf⟩
    exact Nat.cast_le.2 (h f hf)

theorem faultMinWt_le_of_isLogical {ι D O : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype D] [Fintype O] {c : FlatCircuit ι} {δ : DetectorData c D O} {Λ : FaultModel c}
    {f : Λ.Mech → F2} (hf : (dem c δ Λ).IsLogical f) :
    faultMinWt c δ Λ ≤ hammingNorm f :=
  iInf_le (fun g : {g : Λ.Mech → F2 // (dem c δ Λ).IsLogical g} => (hammingNorm g.val : ℕ∞)) ⟨f, hf⟩

/-! ### Correctness of syndrome decoding and Peierls thresholds via the DEM -/

section DemDecoding

variable {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]

/-- On any mechanism fault subset `Φ : Finset Λ.Mech`, the circuit-level observable decoding
failure event (`δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ)`)
coincides with the DEM `DistProblem` logical failure event. -/
theorem dem_logicalFail_iff (c : FlatCircuit ι) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (Φ : Finset Λ.Mech) :
    δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ) ↔
      (dem c δ Λ).L *ᵥ (F2.indicator Φ + dec.decode ((dem c δ Λ).H *ᵥ F2.indicator Φ)) ≠ 0 := by
  obtain ⟨hH, hL⟩ := dem_sound_comb c δ Λ Φ
  rw [hH, hL, Matrix.mulVec_add, ne_eq, ne_eq]
  refine not_congr ?_
  constructor
  · intro h
    rw [h, F2.vec_add_self]
  · intro h
    funext o
    have ho := congrFun h o
    simpa [Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero] using ho

/-- Sequential-execution form of `dem_logicalFail_iff`: observable decoding failure on the
sequential fault shift `c.recordShift (Λ.combinedPauli Φ) (Λ.combinedRo Φ)` coincides with the DEM
`DistProblem` logical failure event. -/
theorem dem_recordShift_logicalFail_iff (c : FlatCircuit ι) (δ : DetectorData c D O)
    (Λ : FaultModel c) (dec : Decoder (dem c δ Λ)) (Φ : Finset Λ.Mech) :
    δ.obs *ᵥ c.recordShift (Λ.combinedPauli Φ) (Λ.combinedRo Φ) ≠
        (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ c.recordShift (Λ.combinedPauli Φ) (Λ.combinedRo Φ)) ↔
      (dem c δ Λ).L *ᵥ (F2.indicator Φ + dec.decode ((dem c δ Λ).H *ᵥ F2.indicator Φ)) ≠ 0 := by
  rw [Λ.recordShift_combined_eq_rShift Φ]
  exact dem_logicalFail_iff c δ Λ dec Φ

/-- **Circuit-level Peierls threshold for cluster-halving DEM decoders**: if the DEM has fault
distance at least `d ≥ 1` and adjacency-graph degree at most `Δ ≥ 1`, then under local stochastic
fault noise of uniform rate `p` with `2 * e * Δ * √p < 1`, the circuit-level observable decoding
failure probability is exponentially suppressed in `d`. -/
theorem dem_prob_logicalFail_le_of_isClusterHalving (c : FlatCircuit ι) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving) {Δ d : ℕ}
    (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : (d : ℕ∞) ≤ faultMinWt c δ Λ) (hd1 : 1 ≤ d)
    {w : Finset Λ.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ), w Φ ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  have hsum_eq :
      (∑ Φ with δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ), w Φ) =
        ∑ Φ with (dem c δ Λ).L *ᵥ
          (F2.indicator Φ + dec.decode ((dem c δ Λ).H *ᵥ F2.indicator Φ)) ≠ 0, w Φ := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dem_logicalFail_iff]
  rw [hsum_eq]
  exact hdec.prob_logicalFail_le hΔ hΔ1 ((le_faultMinWt_iff c δ Λ).1 hd) hd1 hw hr

/-- **Circuit-level Peierls threshold for minimum-weight DEM decoders**: specialization of
`Decoder.IsMinWeight.prob_logicalFail_le` to `dem c δ Λ` via `dem_sound_comb`. -/
theorem dem_prob_logicalFail_le_of_isMinWeight (c : FlatCircuit ι) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hmin : dec.IsMinWeight) {Δ d : ℕ}
    (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : (d : ℕ∞) ≤ faultMinWt c δ Λ) (hd1 : 1 ≤ d)
    {w : Finset Λ.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ), w Φ ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) :=
  dem_prob_logicalFail_le_of_isClusterHalving c δ Λ hmin.isClusterHalving hΔ hΔ1 hd hd1 hw hr

/-- **LDPC circuit-level Peierls threshold**: when `(dem c δ Λ).H` has row weights at most `r` and
column weights at most `c_w` with `1 ≤ (r - 1) * c_w`, any cluster-halving (in particular
minimum-weight) DEM decoder achieves exponential logical error suppression below
`2 * e * (r - 1) * c_w * √p < 1`. -/
theorem dem_prob_logicalFail_le_of_ldpc (c : FlatCircuit ι) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving) {r c_w d : ℕ}
    (hrow : ∀ k, hammingNorm ((dem c δ Λ).H.row k) ≤ r)
    (hcol : ∀ μ, hammingNorm ((dem c δ Λ).H.col μ) ≤ c_w)
    (hrc : 1 ≤ (r - 1) * c_w) (hd : (d : ℕ∞) ≤ faultMinWt c δ Λ) (hd1 : 1 ≤ d)
    {w : Finset Λ.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ), w Φ ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ) * Real.sqrt p) :=
  dem_prob_logicalFail_le_of_isClusterHalving c δ Λ hdec
    ((dem c δ Λ).degree_adjGraph_le hrow hcol) hrc hd hd1 hw hr

end DemDecoding

/-! ### Multi-round repeated stabilizer syndrome extraction circuits -/

section RepeatMeas

/-- `T` repeated rounds of measuring the Pauli operators `M 0, …, M (r - 1)`. -/
def repeatMeasCircuit {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ) : FlatCircuit ι :=
  (List.ofFn fun k : Fin (T * r) =>
    M ⟨k.val % r,
      Nat.mod_lt _ (Nat.pos_of_ne_zero fun hr => Fin.elim0 (by simpa [hr] using k))⟩).map
    CircuitInstr.mpp

@[simp] theorem length_repeatMeasCircuit {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ) :
    (repeatMeasCircuit M T).length = T * r := by
  simp [repeatMeasCircuit]

@[simp] theorem numMeas_repeatMeasCircuit {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ) :
    (repeatMeasCircuit M T).numMeas = T * r := by
  rw [repeatMeasCircuit, FlatCircuit.numMeas_map_mpp, List.length_ofFn]

/-- The measurement index of generator `i : Fin r` in round `t : Fin T` of `repeatMeasCircuit M T`.
-/
def repeatMeasFin {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) {T : ℕ}
    (t : Fin T) (i : Fin r) : Fin (repeatMeasCircuit M T).numMeas :=
  ⟨t.val * r + i.val, by
    rw [numMeas_repeatMeasCircuit]
    calc t.val * r + i.val
        < t.val * r + r := Nat.add_lt_add_left i.isLt _
      _ = (t.val + 1) * r := (Nat.succ_mul t.val r).symm
      _ ≤ T * r := Nat.mul_le_mul_right r t.isLt⟩

@[simp] theorem val_repeatMeasFin {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) {T : ℕ}
    (t : Fin T) (i : Fin r) :
    (repeatMeasFin M t i).val = t.val * r + i.val := rfl

theorem repeatMeasFin_inj {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) {T : ℕ}
    {t₁ t₂ : Fin T} {i₁ i₂ : Fin r} :
    repeatMeasFin M t₁ i₁ = repeatMeasFin M t₂ i₂ ↔ t₁ = t₂ ∧ i₁ = i₂ := by
  constructor
  · intro h
    have hval : t₁.val * r + i₁.val = t₂.val * r + i₂.val := congrArg Fin.val h
    have hr : 0 < r := Nat.zero_lt_of_lt i₁.isLt
    have hdiv : t₁.val = t₂.val := by
      have h1 := congrArg (· / r) hval
      rw [Nat.mul_comm t₁.val r, Nat.mul_comm t₂.val r, Nat.mul_add_div hr, Nat.mul_add_div hr,
        Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt, add_zero, add_zero] at h1
      exact h1
    have hmod : i₁.val = i₂.val := by
      have h1 := congrArg (· % r) hval
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at h1
      exact h1
    exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp] theorem measStep_repeatMeasFin {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) {T : ℕ}
    (t : Fin T) (i : Fin r) :
    ((repeatMeasCircuit M T).measStep (repeatMeasFin M t i)).val = t.val * r + i.val := by
  unfold repeatMeasCircuit
  exact FlatCircuit.measStep_map_mpp _ _

@[simp] theorem measPauli_repeatMeasFin {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) {T : ℕ}
    (t : Fin T) (i : Fin r) :
    (repeatMeasCircuit M T).measPauli (repeatMeasFin M t i) = M i := by
  have h := FlatCircuit.measPauli_map_mpp
    (List.ofFn fun k : Fin (T * r) =>
      M ⟨k.val % r,
        Nat.mod_lt _ (Nat.pos_of_ne_zero fun hr => Fin.elim0 (by simpa [hr] using k))⟩)
    (repeatMeasFin M t i)
  refine h.trans ?_
  simp only [List.getElem_ofFn, val_repeatMeasFin]
  congr 1
  ext
  simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem cliffordPrefix_repeatMeasCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (M : Fin r → Pauli ι) (T k : ℕ) :
    (repeatMeasCircuit M T).cliffordPrefix k = 1 := by
  unfold repeatMeasCircuit
  exact FlatCircuit.cliffordPrefix_map_mpp _ k

@[simp] theorem cliffordBetween_repeatMeasCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (M : Fin r → Pauli ι) (T k₁ k₂ : ℕ) :
    (repeatMeasCircuit M T).cliffordBetween k₁ k₂ = 1 := by
  unfold repeatMeasCircuit
  exact FlatCircuit.cliffordBetween_map_mpp _ k₁ k₂

/-- The circuit step `(u + 1) * r` strictly between round `u` and round `u + 1` of
`repeatMeasCircuit M T`. -/
def betweenRoundStep {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ) (u : Fin (T - 1)) :
    Fin ((repeatMeasCircuit M T).length + 1) :=
  ⟨(u.val + 1) * r, by
    rw [length_repeatMeasCircuit]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right r (by omega))⟩

@[simp] theorem val_betweenRoundStep {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (u : Fin (T - 1)) :
    (betweenRoundStep M T u).val = (u.val + 1) * r := rfl

/-- Consecutive-round difference detector matrix for `T` rounds of measuring `M : Fin r → Pauli ι`:
detector `(t, i)` computes the XOR `m_{t+1, i} + m_{t, i}` of generator `i` across adjacent rounds
`t` and `t + 1`. -/
def diffDetectorMatrix {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ) :
    Matrix (Fin (T - 1) × Fin r) (Fin (repeatMeasCircuit M T).numMeas) F2 :=
  Matrix.of fun p m =>
    (if m = repeatMeasFin M ⟨p.1.val + 1, by omega⟩ p.2 then 1 else 0) +
      (if m = repeatMeasFin M ⟨p.1.val, by omega⟩ p.2 then 1 else 0)

/-- Applying `diffDetectorMatrix M T` to any measurement record `v` yields the adjacent-round
differences `v_{t+1, i} + v_{t, i}`. -/
@[simp] theorem diffDetectorMatrix_mulVec {ι : Type*} {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (v : Fin (repeatMeasCircuit M T).numMeas → F2) (t : Fin (T - 1)) (i : Fin r) :
    (diffDetectorMatrix M T *ᵥ v) (t, i) =
      v (repeatMeasFin M ⟨t.val + 1, by omega⟩ i) + v (repeatMeasFin M ⟨t.val, by omega⟩ i) := by
  simp only [diffDetectorMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Detector data for `T` repeated rounds of stabilizer measurements `M : Fin r → Pauli ι`, using
consecutive-round difference detectors `d_{t, i} = m_{t+1, i} + m_{t, i}` and observable parity
matrix `obs`. -/
def diffDetectors {ι O : Type*} [Fintype O] {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2) :
    DetectorData (repeatMeasCircuit M T) (Fin (T - 1) × Fin r) O where
  det := diffDetectorMatrix M T
  obs := obs

/-- Every consecutive-round difference detector back-propagates to the zero symplectic vector. -/
theorem backPropSymp_diffDetectorRow {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (M : Fin r → Pauli ι) (T : ℕ) (t : Fin (T - 1)) (i : Fin r) :
    (repeatMeasCircuit M T).backPropSymp ((diffDetectorMatrix M T).row (t, i)) = 0 := by
  simp only [FlatCircuit.backPropSymp, cliffordPrefix_repeatMeasCircuit, inv_one,
    PauliAut.one_apply, Matrix.row_apply, diffDetectorMatrix, Matrix.of_apply, add_smul,
    Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, measPauli_repeatMeasFin]
  exact F2.vec_add_self _

/-- **Universal determinism of consecutive-round difference detectors**: every difference detector
of `diffDetectors M T obs` is deterministic for EVERY stabilizer code `S` (even `⊥`), because its
back-propagated symplectic check operator vanishes identically. -/
theorem diffDetectors_isDeterministic {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O]
    {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2) (S : StabCode ι) :
    (diffDetectors M T obs).IsDeterministic S :=
  fun p => deterministicCheck_of_backPropSymp_eq_zero (backPropSymp_diffDetectorRow M T p.1 p.2) S

/-- Exact difference-detector response to an arbitrary Pauli error `E` injected between round `u`
and round `u + 1`: it triggers the exact code syndrome `Pauli.syndrome M E` in time slice `u` and
nothing in any other time slice `v ≠ u`. -/
theorem diffDetector_mulVec_betweenRound_pauli {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ) (u v : Fin (T - 1)) (i : Fin r) (E : Pauli ι) :
    (diffDetectorMatrix M T *ᵥ
        (repeatMeasCircuit M T).pauliFlipVec (betweenRoundStep M T u) E) (v, i) =
      if v = u then Pauli.syndrome M E i else 0 := by
  rw [diffDetectorMatrix_mulVec]
  simp only [FlatCircuit.pauliFlipVec, val_betweenRoundStep, measStep_repeatMeasFin,
    cliffordBetween_repeatMeasCircuit, PauliAut.one_apply, measPauli_repeatMeasFin]
  have hiff : ∀ k : ℕ, (u.val + 1) * r ≤ k * r + i.val ↔ u.val + 1 ≤ k := by
    intro k
    constructor
    · intro h
      by_contra hlt
      have hk : k ≤ u.val := by omega
      have h1 : k * r + i.val < (k + 1) * r := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left i.isLt _
      have h2 : (k + 1) * r ≤ (u.val + 1) * r := Nat.mul_le_mul_right r (by omega)
      omega
    · intro h
      exact le_trans (Nat.mul_le_mul_right r h) (Nat.le_add_right _ _)
  rw [if_congr (hiff (v.val + 1)) rfl rfl, if_congr (hiff v.val) rfl rfl]
  by_cases hvu : v = u
  · subst hvu
    have h2 : ¬ (v.val + 1 ≤ v.val) := by omega
    simp [h2, Pauli.syndrome_apply, Symp.form_comm]
  · have hne : v.val ≠ u.val := fun h => hvu (Fin.ext h)
    by_cases hlt : v.val < u.val
    · have h1 : ¬ (u.val + 1 ≤ v.val + 1) := by omega
      have h2 : ¬ (u.val + 1 ≤ v.val) := by omega
      simp [hvu, h1, h2]
    · have h1 : u.val + 1 ≤ v.val + 1 := by omega
      have h2 : u.val + 1 ≤ v.val := by omega
      simp [hvu, h1, h2, F2.add_self]

/-! ### Phenomenological fault model on repeated stabilizer extraction -/

/-- The three nontrivial single-qubit Pauli error types (`X`, `Z`, `Y`). -/
inductive SinglePauliType where
  /-- Single-qubit `X` error. -/
  | X : SinglePauliType
  /-- Single-qubit `Z` error. -/
  | Z : SinglePauliType
  /-- Single-qubit `Y` error. -/
  | Y : SinglePauliType
  deriving DecidableEq

namespace SinglePauliType

instance : Fintype SinglePauliType where
  elems := {.X, .Z, .Y}
  complete := by rintro (_ | _ | _) <;> simp

/-- The single-qubit Pauli operator on qubit `q` corresponding to `τ : SinglePauliType`. -/
def toPauli {ι : Type*} [DecidableEq ι] (q : ι) : SinglePauliType → Pauli ι
  | .X => Pauli.X q
  | .Z => Pauli.Z q
  | .Y => Pauli.Y q

/-- Every nontrivial single-qubit Pauli error has Pauli weight `1`. -/
theorem weight_toPauli {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι) (τ : SinglePauliType) :
    (τ.toPauli q).weight = 1 := by
  cases τ with
  | X => exact GenPauli.weight_X q
  | Z => exact GenPauli.weight_Z q
  | Y =>
    rw [toPauli, GenPauli.weight_eq_card_support]
    have hsupp : (Pauli.Y q).support = {q} := by
      ext i
      by_cases hi : i = q <;> simp [hi]
    rw [hsupp, Finset.card_singleton]

/-- Every nontrivial single-qubit Pauli error is supported only on `{q}`. -/
theorem support_toPauli {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι) (τ : SinglePauliType) :
    (τ.toPauli q).support = {q} := by
  cases τ with
  | X => exact GenPauli.support_X q
  | Z => exact GenPauli.support_Z q
  | Y =>
    ext i
    by_cases hi : i = q <;> simp [toPauli, hi]

/-- A single-qubit Pauli error on `q` commutes with any Pauli operator `P` not supported on `q`. -/
theorem form_toPauli_eq_zero_of_notMem_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Pauli ι} {q : ι} (hq : q ∉ P.support) (τ : SinglePauliType) :
    Symp.form P.toSymp (τ.toPauli q).toSymp = 0 := by
  rw [GenPauli.mem_support, not_or, not_not, not_not] at hq
  cases τ with
  | X =>
    simp [toPauli, GenPauli.X_def, GenPauli.toSymp_ofX, Symp.form_apply, hq.2]
  | Z =>
    simp [toPauli, GenPauli.Z_def, GenPauli.toSymp_ofZ, Symp.form_apply, hq.1]
  | Y =>
    simp [toPauli, Symp.form_apply, GenPauli.toSymp, hq.1, hq.2]

end SinglePauliType

/-- The phenomenological fault model on `repeatMeasCircuit M T`:
* `.inl (u, q, τ)`: single-qubit Pauli error `τ ∈ {X, Z, Y}` on data qubit `q` between round `u`
  and round `u + 1`;
* `.inr (t, i)`: classical measurement readout error flipping outcome `m_{t, i}`. -/
def phenomFaultModel {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (M : Fin r → Pauli ι) (T : ℕ) : FaultModel (repeatMeasCircuit M T) where
  Mech := (Fin (T - 1) × ι × SinglePauliType) ⊕ (Fin T × Fin r)
  step := Sum.elim (fun p => betweenRoundStep M T p.1) (fun _ => 0)
  pauli := Sum.elim (fun p => p.2.2.toPauli p.2.1) (fun _ => 1)
  roFlip := Sum.elim (fun _ => 0) (fun p => Pi.single (repeatMeasFin M p.1 p.2) 1)

/-- A between-round single-qubit data Pauli fault mechanism in `phenomFaultModel M T`. -/
def phenomDataMech {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (M : Fin r → Pauli ι) (T : ℕ) (u : Fin (T - 1)) (q : ι) (τ : SinglePauliType) :
    (phenomFaultModel M T).Mech :=
  Sum.inl (u, q, τ)

/-- A classical measurement readout fault mechanism in `phenomFaultModel M T`. -/
def phenomRoMech {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (M : Fin r → Pauli ι) (T : ℕ) (t : Fin T) (i : Fin r) :
    (phenomFaultModel M T).Mech :=
  Sum.inr (t, i)

/-- Every mechanism of `phenomFaultModel M T` is either a between-round data fault or a readout
fault. -/
theorem phenomMech_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (M : Fin r → Pauli ι) (T : ℕ) (μ : (phenomFaultModel M T).Mech) :
    (∃ u q τ, μ = phenomDataMech M T u q τ) ∨ (∃ t i, μ = phenomRoMech M T t i) := by
  rcases μ with ⟨u, q, τ⟩ | ⟨t, i⟩
  · exact Or.inl ⟨u, q, τ, rfl⟩
  · exact Or.inr ⟨t, i, rfl⟩

/-- Matrix entry of the phenomenological DEM check matrix on a between-round data fault mechanism.
-/
theorem phenomDem_H_data {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O] {r : ℕ}
    (M : Fin r → Pauli ι) (T : ℕ) (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
    (u v : Fin (T - 1)) (q : ι) (τ : SinglePauliType) (i : Fin r) :
    (dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H
        (v, i) (phenomDataMech M T u q τ) =
      if v = u then Pauli.syndrome M (τ.toPauli q) i else 0 := by
  rw [dem_H_apply]
  change (diffDetectorMatrix M T *ᵥ
      ((repeatMeasCircuit M T).pauliFlipVec (betweenRoundStep M T u) (τ.toPauli q) + 0)) (v, i) = _
  rw [add_zero]
  exact diffDetector_mulVec_betweenRound_pauli M T u v i (τ.toPauli q)

/-- Matrix entry of the phenomenological DEM check matrix on a classical readout fault mechanism. -/
theorem phenomDem_H_ro {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O] {r : ℕ}
    (M : Fin r → Pauli ι) (T : ℕ) (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
    (t : Fin T) (i j : Fin r) (v : Fin (T - 1)) :
    (dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H
        (v, j) (phenomRoMech M T t i) =
      if j = i then
        (if v.val + 1 = t.val then 1 else 0) + (if v.val = t.val then 1 else 0)
      else 0 := by
  rw [dem_H_apply]
  change (diffDetectorMatrix M T *ᵥ
      ((repeatMeasCircuit M T).pauliFlipVec 0 1 + Pi.single (repeatMeasFin M t i) 1)) (v, j) = _
  rw [FlatCircuit.pauliFlipVec_one, zero_add, diffDetectorMatrix_mulVec]
  simp only [Pi.single_apply, repeatMeasFin_inj]
  by_cases hji : j = i <;> simp [hji, Fin.ext_iff]

/-- Exact DEM syndrome of a single between-round data fault in `phenomFaultModel M T`. -/
theorem phenomFaultModel_betweenRound_syndrome {ι O : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype O] {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
    (u v : Fin (T - 1)) (q : ι) (τ : SinglePauliType) (i : Fin r) :
    ((dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H *ᵥ
        F2.indicator {phenomDataMech M T u q τ}) (v, i) =
      if v = u then Pauli.syndrome M (τ.toPauli q) i else 0 := by
  have hsound := (dem_sound_comb (repeatMeasCircuit M T) (diffDetectors M T obs)
    (phenomFaultModel M T) {phenomDataMech M T u q τ}).1
  rw [← hsound, FaultModel.rShift, Finset.sum_singleton]
  exact phenomDem_H_data M T obs u v q τ i

/-- Exact DEM syndrome of a single readout fault in `phenomFaultModel M T`: it triggers the two
adjacent difference detectors `(t - 1, i)` and `(t, i)` (or one at the temporal boundaries). -/
theorem phenomFaultModel_readout_syndrome {ι O : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype O] {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
    (t : Fin T) (i j : Fin r) (v : Fin (T - 1)) :
    ((dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H *ᵥ
        F2.indicator {phenomRoMech M T t i}) (v, j) =
      if j = i then
        (if v.val + 1 = t.val then 1 else 0) + (if v.val = t.val then 1 else 0)
      else 0 := by
  have hsound := (dem_sound_comb (repeatMeasCircuit M T) (diffDetectors M T obs)
    (phenomFaultModel M T) {phenomRoMech M T t i}).1
  rw [← hsound, FaultModel.rShift, Finset.sum_singleton]
  exact phenomDem_H_ro M T obs t i j v

/-- A single between-round data fault `(u, q, τ)` that anticommutes with generator `M i` triggers
the adjacent difference detector `(u, i)` in the phenomenological DEM. -/
theorem phenomFaultModel_detects_betweenRound_of_not_commute {ι O : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype O] {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
    (u : Fin (T - 1)) (q : ι) (τ : SinglePauliType) (i : Fin r)
    (hanti : ¬ Commute (M i) (τ.toPauli q)) :
    ((dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H *ᵥ
        F2.indicator {phenomDataMech M T u q τ}) (u, i) = 1 := by
  rw [phenomFaultModel_betweenRound_syndrome]
  simp only [↓reduceIte]
  exact F2.eq_one_of_ne_zero (fun h0 => hanti (Pauli.syndrome_apply_eq_zero_iff.1 h0))

/-- For any stabilizer code `S` generated by `M`, any single between-round data error outside
`S.normalizer` is detected by an adjacent difference detector at time slice `u`. -/
theorem phenomFaultModel_detects_betweenRound_of_notMem_normalizer {ι O : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype O] {r : ℕ} {S : StabCode ι} {M : Fin r → Pauli ι}
    (hM : S.IsGeneratedBy M) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
    (u : Fin (T - 1)) (q : ι) (τ : SinglePauliType) (hE : τ.toPauli q ∉ S.normalizer) :
    ∃ i : Fin r,
      ((dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H *ᵥ
          F2.indicator {phenomDataMech M T u q τ}) (u, i) = 1 := by
  have hsyn : Pauli.syndrome M (τ.toPauli q) ≠ 0 := by
    intro h0
    exact hE (hM.syndrome_eq_zero_iff.1 h0)
  have hex : ∃ i : Fin r, Pauli.syndrome M (τ.toPauli q) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hsyn (funext h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  rw [phenomFaultModel_betweenRound_syndrome]
  simp only [↓reduceIte]
  exact F2.eq_one_of_ne_zero hi

/-- **Single-error detection theorem for distance-`≥ 2` stabilizer codes**: for any stabilizer code
`S` generated by `M : Fin r → Pauli ι` with `S.DistGE 2`, every nontrivial (non-stabilizer)
single-qubit data error `(u, q, τ)` between rounds `u` and `u + 1` triggers an adjacent difference
detector `(u, i)` (and therefore has nonzero DEM syndrome). -/
theorem phenomFaultModel_detects_betweenRound_data_fault {ι O : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype O] {r : ℕ} {S : StabCode ι} {M : Fin r → Pauli ι}
    (hM : S.IsGeneratedBy M) (hd : S.DistGE 2) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
    (u : Fin (T - 1)) (q : ι) (τ : SinglePauliType) (hnotStab : (τ.toPauli q).toSymp ∉ S.hat) :
    ∃ i : Fin r,
      ((dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H *ᵥ
          F2.indicator {phenomDataMech M T u q τ}) (u, i) = 1 := by
  refine phenomFaultModel_detects_betweenRound_of_notMem_normalizer hM T obs u q τ ?_
  intro hN
  exact hnotStab (hd (τ.toPauli q) hN (by rw [τ.weight_toPauli]; decide))

/-- For `T ≥ 2` rounds, every single readout error in `phenomFaultModel M T` triggers at least one
adjacent difference detector. -/
theorem phenomFaultModel_detects_readout_fault {ι O : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype O] {r : ℕ} (M : Fin r → Pauli ι) {T : ℕ} (hT : 2 ≤ T)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2) (t : Fin T) (i : Fin r) :
    ∃ v : Fin (T - 1),
      ((dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H *ᵥ
          F2.indicator {phenomRoMech M T t i}) (v, i) = 1 := by
  by_cases ht : t.val = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [phenomFaultModel_readout_syndrome]
    simp [ht]
  · refine ⟨⟨t.val - 1, by omega⟩, ?_⟩
    rw [phenomFaultModel_readout_syndrome]
    have h1 : t.val - 1 + 1 = t.val := by omega
    have h2 : t.val - 1 ≠ t.val := by omega
    simp [h1, h2]

/-! ### Bounded-degree LDPC bounds for the phenomenological DEM -/

/-- Every column of the phenomenological DEM check matrix has Hamming weight at most `max 2 c_col`,
where `c_col` bounds the number of generators `M i` supported on any single qubit `q`. -/
theorem hammingNorm_col_phenomDem_le {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O]
    {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2) {c_col : ℕ}
    (hc : ∀ q : ι, (Finset.univ.filter fun i : Fin r => q ∈ (M i).support).card ≤ c_col)
    (μ : (phenomFaultModel M T).Mech) :
    hammingNorm
        ((dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H.col μ) ≤
      max 2 c_col := by
  rcases phenomMech_eq M T μ with ⟨u, q, τ, rfl⟩ | ⟨t, i, rfl⟩
  · have hsub :
        (Finset.univ.filter fun d : Fin (T - 1) × Fin r =>
          (dem (repeatMeasCircuit M T) (diffDetectors M T obs)
            (phenomFaultModel M T)).H.col (phenomDataMech M T u q τ) d ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin r => q ∈ (M i).support).image (fun i => (u, i)) := by
      intro ⟨v, i⟩ hd
      have hne : (dem (repeatMeasCircuit M T) (diffDetectors M T obs)
          (phenomFaultModel M T)).H (v, i) (phenomDataMech M T u q τ) ≠ 0 :=
        (Finset.mem_filter.1 hd).2
      rw [phenomDem_H_data] at hne
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte] at hne
        refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩, rfl⟩
        by_contra hnot
        exact hne (τ.form_toPauli_eq_zero_of_notMem_support hnot)
      · simp [hvu] at hne
    calc hammingNorm
            ((dem (repeatMeasCircuit M T) (diffDetectors M T obs)
              (phenomFaultModel M T)).H.col (phenomDataMech M T u q τ))
        ≤ ((Finset.univ.filter fun i : Fin r => q ∈ (M i).support).image
            (fun i => (u, i))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun i : Fin r => q ∈ (M i).support).card := Finset.card_image_le
      _ ≤ c_col := hc q
      _ ≤ max 2 c_col := le_max_right _ _
  · let S : Finset (Fin (T - 1) × Fin r) :=
      (Finset.univ.filter fun v : Fin (T - 1) => v.val + 1 = t.val ∨ v.val = t.val).image
        (fun v => (v, i))
    have hsub :
        (Finset.univ.filter fun d : Fin (T - 1) × Fin r =>
          (dem (repeatMeasCircuit M T) (diffDetectors M T obs)
            (phenomFaultModel M T)).H.col (phenomRoMech M T t i) d ≠ 0) ⊆ S := by
      intro ⟨v, j⟩ hd
      have hne : (dem (repeatMeasCircuit M T) (diffDetectors M T obs)
          (phenomFaultModel M T)).H (v, j) (phenomRoMech M T t i) ≠ 0 :=
        (Finset.mem_filter.1 hd).2
      rw [phenomDem_H_ro] at hne
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte] at hne
        refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩, rfl⟩
        by_contra hnor
        push Not at hnor
        simp [hnor.1, hnor.2] at hne
      · simp [hji] at hne
    have hcard_v :
        (Finset.univ.filter fun v : Fin (T - 1) => v.val + 1 = t.val ∨ v.val = t.val).card ≤ 2 := by
      have hsub2 :
          (Finset.univ.filter fun v : Fin (T - 1) => v.val + 1 = t.val ∨ v.val = t.val) ⊆
          (Finset.univ.filter fun v : Fin (T - 1) => v.val + 1 = t.val) ∪
            (Finset.univ.filter fun v : Fin (T - 1) => v.val = t.val) := by
        intro v hv
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases (Finset.mem_filter.1 hv).2 with h | h
        · exact Or.inl ⟨Finset.mem_univ v, h⟩
        · exact Or.inr ⟨Finset.mem_univ v, h⟩
      have hcard1 : (Finset.univ.filter fun v : Fin (T - 1) => v.val + 1 = t.val).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact Fin.ext (by
          have ha' := (Finset.mem_filter.1 ha).2
          have hb' := (Finset.mem_filter.1 hb).2
          omega)
      have hcard2 : (Finset.univ.filter fun v : Fin (T - 1) => v.val = t.val).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact Fin.ext (by
          have ha' := (Finset.mem_filter.1 ha).2
          have hb' := (Finset.mem_filter.1 hb).2
          omega)
      exact (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by omega))
    calc hammingNorm
            ((dem (repeatMeasCircuit M T) (diffDetectors M T obs)
              (phenomFaultModel M T)).H.col (phenomRoMech M T t i))
        ≤ S.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun v : Fin (T - 1) => v.val + 1 = t.val ∨ v.val = t.val).card :=
          Finset.card_image_le
      _ ≤ 2 := hcard_v
      _ ≤ max 2 c_col := le_max_left _ _

/-- Every row of the phenomenological DEM check matrix has Hamming weight at most `3 * r_row + 2`,
where `r_row` bounds the Pauli weight of every stabilizer generator `M i`. -/
theorem hammingNorm_row_phenomDem_le {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O]
    {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2) {r_row : ℕ}
    (hr : ∀ i : Fin r, (M i).weight ≤ r_row) (d : Fin (T - 1) × Fin r) :
    hammingNorm
        ((dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H.row d) ≤
      3 * r_row + 2 := by
  rcases d with ⟨v, i⟩
  have hv1 : v.val + 1 < T := by omega
  have hv0 : v.val < T := by omega
  let SData : Finset (phenomFaultModel M T).Mech :=
    ((M i).support ×ˢ (Finset.univ : Finset SinglePauliType)).image
      (fun p => phenomDataMech M T v p.1 p.2)
  let SRo : Finset (phenomFaultModel M T).Mech :=
    {phenomRoMech M T ⟨v.val + 1, hv1⟩ i, phenomRoMech M T ⟨v.val, hv0⟩ i}
  have hsub :
      (Finset.univ.filter fun μ : (phenomFaultModel M T).Mech =>
        (dem (repeatMeasCircuit M T) (diffDetectors M T obs)
          (phenomFaultModel M T)).H.row (v, i) μ ≠ 0) ⊆ SData ∪ SRo := by
    intro μ hμ
    have hne : (dem (repeatMeasCircuit M T) (diffDetectors M T obs)
        (phenomFaultModel M T)).H (v, i) μ ≠ 0 :=
      (Finset.mem_filter.1 hμ).2
    rcases phenomMech_eq M T μ with ⟨u, q, τ, rfl⟩ | ⟨t, j, rfl⟩
    · rw [phenomDem_H_data] at hne
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte] at hne
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(q, τ), ?_, rfl⟩)
        refine Finset.mem_product.2 ⟨?_, Finset.mem_univ τ⟩
        by_contra hnot
        exact hne (τ.form_toPauli_eq_zero_of_notMem_support hnot)
      · simp [hvu] at hne
    · rw [phenomDem_H_ro] at hne
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte] at hne
        refine Finset.mem_union_right _ ?_
        by_cases h1 : v.val + 1 = t.val
        · have ht : t = ⟨v.val + 1, hv1⟩ := Fin.ext h1.symm
          rw [ht]
          simp [SRo]
        · by_cases h2 : v.val = t.val
          · have ht : t = ⟨v.val, hv0⟩ := Fin.ext h2.symm
            rw [ht]
            simp [SRo]
          · simp [h1, h2] at hne
      · simp [hij] at hne
  have hSData : SData.card ≤ 3 * r_row := by
    calc SData.card
        ≤ ((M i).support ×ˢ (Finset.univ : Finset SinglePauliType)).card := Finset.card_image_le
      _ = (M i).support.card * Fintype.card SinglePauliType := Finset.card_product _ _
      _ = (M i).weight * 3 := by
          rw [GenPauli.weight_eq_card_support]
          have hcard3 : Fintype.card SinglePauliType = 3 := by decide
          rw [hcard3]
      _ = 3 * (M i).weight := Nat.mul_comm _ _
      _ ≤ 3 * r_row := Nat.mul_le_mul_left 3 (hr i)
  have hSRo : SRo.card ≤ 2 := Finset.card_le_two
  calc hammingNorm
          ((dem (repeatMeasCircuit M T) (diffDetectors M T obs)
            (phenomFaultModel M T)).H.row (v, i))
      ≤ (SData ∪ SRo).card := Finset.card_le_card hsub
    _ ≤ SData.card + SRo.card := Finset.card_union_le _ _
    _ ≤ 3 * r_row + 2 := Nat.add_le_add hSData hSRo

/-- **LDPC phenomenological Peierls threshold**: for any stabilizer extraction circuit
`repeatMeasCircuit M T` whose generators have Pauli weight at most `r_row` and qubit participation
at most `c_col`, any minimum-weight (or cluster-halving) decoder on the phenomenological DEM has
exponentially suppressed logical failure probability in `d ≤ faultMinWt` below the explicit
threshold `2 * e * (3 * r_row + 1) * max 2 c_col * √p < 1`. -/
theorem phenomDem_prob_logicalFail_le_of_ldpc {ι O : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype O] {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
    {dec : Decoder (dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T))}
    (hdec : dec.IsClusterHalving) {r_row c_col d : ℕ}
    (hr : ∀ i : Fin r, (M i).weight ≤ r_row)
    (hc : ∀ q : ι, (Finset.univ.filter fun i : Fin r => q ∈ (M i).support).card ≤ c_col)
    (hd : (d : ℕ∞) ≤ faultMinWt (repeatMeasCircuit M T) (diffDetectors M T obs)
      (phenomFaultModel M T))
    (hd1 : 1 ≤ d) {w : Finset (phenomFaultModel M T).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp : 2 * Real.exp 1 * (((3 * r_row + 1) * max 2 c_col : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with
        (diffDetectors M T obs).obs *ᵥ (phenomFaultModel M T).rShift Φ ≠
          (dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).L *ᵥ
            dec.decode ((diffDetectors M T obs).det *ᵥ (phenomFaultModel M T).rShift Φ), w Φ ≤
      (Fintype.card (phenomFaultModel M T).Mech : ℝ) /
          (Real.exp 1 * (((3 * r_row + 1) * max 2 c_col : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((3 * r_row + 1) * max 2 c_col : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((3 * r_row + 1) * max 2 c_col : ℕ) : ℝ) * Real.sqrt p) := by
  have hrc : 1 ≤ ((3 * r_row + 2) - 1) * max 2 c_col := by
    have h2 : 2 ≤ max 2 c_col := le_max_left _ _
    have h1 : 1 ≤ 3 * r_row + 1 := Nat.succ_le_succ (Nat.zero_le _)
    simpa [Nat.add_sub_cancel] using Nat.mul_le_mul h1 (le_trans (by decide : 1 ≤ 2) h2)
  simpa [Nat.add_sub_cancel] using
    dem_prob_logicalFail_le_of_ldpc (repeatMeasCircuit M T) (diffDetectors M T obs)
      (phenomFaultModel M T) hdec (hammingNorm_row_phenomDem_le M T obs hr)
      (hammingNorm_col_phenomDem_le M T obs hc) hrc hd hd1 hw
      (by simpa [Nat.add_sub_cancel] using hp)

/-! ### Multi-round extraction circuits for arbitrary `StabCode` and `CSSCode` -/

/-- The family of `rX + rZ` CSS check operators obtained by concatenating the `X`-check rows of
`HX` and the `Z`-check rows of `HZ` along `Fin (rX + rZ)`. -/
def cssCheckFamily {ι : Type*} {rX rZ : ℕ} (HX : Matrix (Fin rX) ι F2)
    (HZ : Matrix (Fin rZ) ι F2) : Fin (rX + rZ) → Pauli ι :=
  Fin.addCases (fun i => Pauli.ofX (HX.row i)) (fun j => Pauli.ofZ (HZ.row j))

@[simp] theorem cssCheckFamily_castAdd {ι : Type*} {rX rZ : ℕ} (HX : Matrix (Fin rX) ι F2)
    (HZ : Matrix (Fin rZ) ι F2) (i : Fin rX) :
    cssCheckFamily HX HZ (Fin.castAdd rZ i) = Pauli.ofX (HX.row i) := by
  simp [cssCheckFamily]

@[simp] theorem cssCheckFamily_natAdd {ι : Type*} {rX rZ : ℕ} (HX : Matrix (Fin rX) ι F2)
    (HZ : Matrix (Fin rZ) ι F2) (j : Fin rZ) :
    cssCheckFamily HX HZ (Fin.natAdd rX j) = Pauli.ofZ (HZ.row j) := by
  simp [cssCheckFamily]

/-- Every check operator of `cssCheckFamily HX HZ` is Hermitian. -/
theorem cssCheckFamily_isHermitian {ι : Type*} [Fintype ι] {rX rZ : ℕ}
    (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2) (k : Fin (rX + rZ)) :
    (cssCheckFamily HX HZ k).IsHermitian := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [cssCheckFamily_castAdd, GenPauli.isHermitian_iff_mul_self]
    ext1 <;> simp [F2.vec_add_self]
  · rw [cssCheckFamily_natAdd, GenPauli.isHermitian_iff_mul_self]
    ext1 <;> simp [F2.vec_add_self]

/-- When `HX * HZᵀ = 0`, all check operators of `cssCheckFamily HX HZ` pairwise commute. -/
theorem cssCheckFamily_commute {ι : Type*} [Fintype ι] {rX rZ : ℕ}
    (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2) (h : HX * HZᵀ = 0)
    (k₁ k₂ : Fin (rX + rZ)) :
    Commute (cssCheckFamily HX HZ k₁) (cssCheckFamily HX HZ k₂) := by
  have horth : ∀ (i : Fin rX) (j : Fin rZ), HX.row i ⬝ᵥ HZ.row j = 0 := fun i j => by
    have hij := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, dotProduct, Matrix.row] using hij
  refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) k₁ <;>
    refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) k₂
  · rw [cssCheckFamily_castAdd, cssCheckFamily_castAdd, Pauli.commute_iff,
      GenPauli.toSymp_ofX, GenPauli.toSymp_ofX, Symp.form_mk]
    simp
  · rw [cssCheckFamily_castAdd, cssCheckFamily_natAdd, CSSCode.commute_ofX_ofZ_iff]
    exact horth i₁ j₂
  · rw [cssCheckFamily_natAdd, cssCheckFamily_castAdd]
    exact ((CSSCode.commute_ofX_ofZ_iff _ _).2 (horth i₂ j₁)).symm
  · rw [cssCheckFamily_natAdd, cssCheckFamily_natAdd, Pauli.commute_iff,
      GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, Symp.form_mk]
    simp

/-- `cssCheckFamily HX HZ` generates the stabilizer code `(CSSCode.ofCheck HX HZ h).toStabCode`. -/
theorem cssCheckFamily_isGeneratedBy {ι : Type*} [Fintype ι] {rX rZ : ℕ}
    (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2) (h : HX * HZᵀ = 0) :
    (CSSCode.ofCheck HX HZ h).toStabCode.IsGeneratedBy (cssCheckFamily HX HZ) := by
  have hrange : Set.range (cssCheckFamily HX HZ) = Set.range (CSSCode.checkGenerators HX HZ) := by
    ext P
    constructor
    · rintro ⟨k, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · exact ⟨Sum.inl i, by simp⟩
      · exact ⟨Sum.inr j, by simp⟩
    · rintro ⟨i | j, rfl⟩
      · exact ⟨Fin.castAdd rZ i, by simp⟩
      · exact ⟨Fin.natAdd rX j, by simp⟩
  rw [StabCode.IsGeneratedBy, hrange]
  exact CSSCode.ofCheck_isGeneratedBy HX HZ h

/-- `T`-round repeated CSS syndrome extraction circuit measuring the `X`-checks `HX` and
`Z`-checks `HZ` in every round. -/
def cssRepeatMeasCircuit {ι : Type*} {rX rZ : ℕ} (HX : Matrix (Fin rX) ι F2)
    (HZ : Matrix (Fin rZ) ι F2) (T : ℕ) : FlatCircuit ι :=
  repeatMeasCircuit (cssCheckFamily HX HZ) T

/-- Difference detectors of `cssRepeatMeasCircuit HX HZ T` are deterministic for the CSS code
`CSSCode.ofCheck HX HZ h`. -/
theorem cssDiffDetectors_isDeterministic {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O]
    {rX rZ : ℕ} (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2) (h : HX * HZᵀ = 0)
    (T : ℕ) (obs : Matrix O (Fin (cssRepeatMeasCircuit HX HZ T).numMeas) F2) :
    (diffDetectors (cssCheckFamily HX HZ) T obs).IsDeterministic
      (CSSCode.ofCheck HX HZ h).toStabCode :=
  diffDetectors_isDeterministic (cssCheckFamily HX HZ) T obs (CSSCode.ofCheck HX HZ h).toStabCode

/-- Syndrome decoupling in a multi-round CSS extraction circuit: a between-round `X`-type error
`Pauli.ofX e` between rounds `u` and `u + 1` triggers `0` on all `X`-check difference detectors and
`(HZ *ᵥ e) j` on the `Z`-check difference detectors in time slice `u`. -/
theorem cssRepeatMeasCircuit_betweenRound_ofX {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rX rZ : ℕ} (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2) (T : ℕ)
    (u v : Fin (T - 1)) (e : ι → F2) :
    (∀ i : Fin rX,
      (diffDetectorMatrix (cssCheckFamily HX HZ) T *ᵥ
        (cssRepeatMeasCircuit HX HZ T).pauliFlipVec
          (betweenRoundStep (cssCheckFamily HX HZ) T u) (Pauli.ofX e))
          (v, Fin.castAdd rZ i) = 0) ∧
    (∀ j : Fin rZ,
      (diffDetectorMatrix (cssCheckFamily HX HZ) T *ᵥ
        (cssRepeatMeasCircuit HX HZ T).pauliFlipVec
          (betweenRoundStep (cssCheckFamily HX HZ) T u) (Pauli.ofX e))
          (v, Fin.natAdd rX j) = if v = u then (HZ *ᵥ e) j else 0) := by
  unfold cssRepeatMeasCircuit
  constructor
  · intro i
    rw [diffDetector_mulVec_betweenRound_pauli]
    split_ifs
    · simp [Pauli.syndrome_apply, GenPauli.toSymp_ofX]
    · rfl
  · intro j
    rw [diffDetector_mulVec_betweenRound_pauli]
    split_ifs
    · simp [Pauli.syndrome_apply, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofX,
        Matrix.mulVec, Matrix.row]
    · rfl

/-- Syndrome decoupling in a multi-round CSS extraction circuit: a between-round `Z`-type error
`Pauli.ofZ e` between rounds `u` and `u + 1` triggers `(HX *ᵥ e) i` on the `X`-check difference
detectors in time slice `u` and `0` on all `Z`-check difference detectors. -/
theorem cssRepeatMeasCircuit_betweenRound_ofZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rX rZ : ℕ} (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2) (T : ℕ)
    (u v : Fin (T - 1)) (e : ι → F2) :
    (∀ i : Fin rX,
      (diffDetectorMatrix (cssCheckFamily HX HZ) T *ᵥ
        (cssRepeatMeasCircuit HX HZ T).pauliFlipVec
          (betweenRoundStep (cssCheckFamily HX HZ) T u) (Pauli.ofZ e))
          (v, Fin.castAdd rZ i) = if v = u then (HX *ᵥ e) i else 0) ∧
    (∀ j : Fin rZ,
      (diffDetectorMatrix (cssCheckFamily HX HZ) T *ᵥ
        (cssRepeatMeasCircuit HX HZ T).pauliFlipVec
          (betweenRoundStep (cssCheckFamily HX HZ) T u) (Pauli.ofZ e))
          (v, Fin.natAdd rX j) = 0) := by
  unfold cssRepeatMeasCircuit
  constructor
  · intro i
    rw [diffDetector_mulVec_betweenRound_pauli]
    split_ifs
    · simp [Pauli.syndrome_apply, GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ,
        Matrix.mulVec, Matrix.row]
    · rfl
  · intro j
    rw [diffDetector_mulVec_betweenRound_pauli]
    split_ifs
    · simp [Pauli.syndrome_apply, GenPauli.toSymp_ofZ]
    · rfl

/-- Every stabilizer code `S : StabCode ι` admits a `T`-round repeated syndrome extraction circuit
measuring an independent basis of commuting Hermitian generators of `S`, whose consecutive-round
difference detectors are deterministic for `S` and whose phenomenological fault model detects every
nontrivial single-qubit between-round data error whenever `S.DistGE 2`. -/
theorem StabCode.exists_repeatMeasCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : StabCode ι) (T : ℕ) :
    ∃ M : Fin S.rank → Pauli ι,
      S.IsBasis M ∧
      (∀ i, (M i).IsHermitian) ∧
      (∀ i j, Commute (M i) (M j)) ∧
      (∀ (O : Type) [Fintype O] (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2),
        (diffDetectors M T obs).IsDeterministic S) ∧
      (S.DistGE 2 →
        ∀ (O : Type) [Fintype O] (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
          (u : Fin (T - 1)) (q : ι) (τ : SinglePauliType),
          (τ.toPauli q).toSymp ∉ S.hat →
          ∃ i : Fin S.rank,
            ((dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).H *ᵥ
                F2.indicator {phenomDataMech M T u q τ})
              (u, i) = 1) := by
  obtain ⟨M, hM⟩ := S.exists_isBasis
  refine ⟨M, hM, fun i => hM.isGeneratedBy.isHermitian i,
    fun i j => hM.isGeneratedBy.commute i j,
    fun O _ obs => diffDetectors_isDeterministic M T obs S,
    fun hd O _ obs u q τ hnot =>
      phenomFaultModel_detects_betweenRound_data_fault hM.isGeneratedBy hd T obs u q τ hnot⟩

/-- Every CSS code `C : CSSCode ι` admits a `T`-round repeated CSS check extraction circuit
`cssRepeatMeasCircuit HX HZ T` with `HX * HZᵀ = 0` generating `C.toStabCode`, whose
consecutive-round difference detectors are deterministic for `C.toStabCode`. -/
theorem CSSCode.exists_repeatMeasCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : CSSCode ι) (T : ℕ) :
    ∃ (HX : Matrix (Fin (Module.finrank F2 C.C_X)) ι F2)
      (HZ : Matrix (Fin (Module.finrank F2 C.C_Z)) ι F2),
      HX * HZᵀ = 0 ∧
      C.toStabCode.IsGeneratedBy (cssCheckFamily HX HZ) ∧
      (∀ k, (cssCheckFamily HX HZ k).IsHermitian) ∧
      (∀ k₁ k₂, Commute (cssCheckFamily HX HZ k₁) (cssCheckFamily HX HZ k₂)) ∧
      (∀ (O : Type) [Fintype O] (obs : Matrix O (Fin (cssRepeatMeasCircuit HX HZ T).numMeas) F2),
        (diffDetectors (cssCheckFamily HX HZ) T obs).IsDeterministic C.toStabCode) := by
  obtain ⟨HX, HZ, horth, hbasis⟩ := C.exists_isBasis_checkGenerators
  have hgen : C.toStabCode.IsGeneratedBy (cssCheckFamily HX HZ) := by
    have hrange : Set.range (cssCheckFamily HX HZ) = Set.range (CSSCode.checkGenerators HX HZ) := by
      ext P
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · exact ⟨Sum.inl i, by simp⟩
        · exact ⟨Sum.inr j, by simp⟩
      · rintro ⟨i | j, rfl⟩
        · exact ⟨Fin.castAdd _ i, by simp⟩
        · exact ⟨Fin.natAdd _ j, by simp⟩
    rw [StabCode.IsGeneratedBy, hrange]
    exact hbasis.isGeneratedBy
  exact ⟨HX, HZ, horth, hgen, cssCheckFamily_isHermitian HX HZ,
    cssCheckFamily_commute HX HZ horth,
    fun O _ obs => diffDetectors_isDeterministic (cssCheckFamily HX HZ) T obs C.toStabCode⟩

end RepeatMeas
