/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.GadgetCircuit

/-!
# Pauli propagation through a fragment, location by location

The flip of the record and the error at the end of a fragment (`Frag.flipIn`, `Frag.outFrame`)
are defined through the flat stabilizer circuit of the fragment and its cumulative errors. This
file computes them location by location: a Pauli error `e` (a symplectic vector) passes a
location by the symplectic action of its operation (`Op.act`: the row operations of Gottesman,
Table 6.1, for `H`, `S` and the controlled-NOT, the identity otherwise), and then the fault of the
location is added (`Frag.errStep`). A measurement records the commutation bit of the error with
the measured operator (`Op.bit`): the `x` part of the error on the measured qubit for a
measurement of `Z`, its `z` part for a measurement of `X`.

The two descriptions agree (`Frag.flipIn_eq`, `Frag.outFrame_eq`): the error at the end is the
fold of `errStep` over the locations in time order, and the flip at a location is the bit of its
operation evaluated on the error before it (`Frag.errBefore`) plus its fault. This is the
Delfosse–Paetznick propagation (`FlatCircuit.recordShift`) read location by location, and it is
what makes the Pauli-frame bookkeeping of a compiled circuit local.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.3 (Table 6.1)
and Definition 10.2; Delfosse–Paetznick, arXiv:2304.05943, Proposition 1.

## Main definitions

* `FTQCLean.Tower.restrictInl`, `FTQCLean.Tower.extendInl`, `FTQCLean.Tower.blockHat`: Pauli
  errors on the blocks of a fragment, and the stabilizer space of several blocks.
* `FTQCLean.Tower.Frag.outFrame`, `FTQCLean.Tower.Frag.flipIn`, `FTQCLean.Tower.Frag.nFaults`:
  propagation of an input error and faults through a fragment, through its flat circuit, and the
  fault count.
* `FTQCLean.Tower.Op.act`, `FTQCLean.Tower.Op.bit`: the symplectic action of an operation and the
  bit it records.
* `FTQCLean.Tower.errStep`, `FTQCLean.Tower.Frag.errBefore`: one location of propagation, and the
  error before a location.

## Main statements

* `FTQCLean.Tower.Frag.flipIn_eq`, `FTQCLean.Tower.Frag.outFrame_eq`: the flip and the final error
  location by location.
-/

open Finset

namespace FTQCLean.Tower

/-! ### Pauli errors on blocks and ancillas -/

/-- The part on the blocks `κ` of a Pauli error on blocks and ancillas. -/
def restrictInl {κ X : Type} (v : Symp (κ ⊕ X) F2) : Symp κ F2 :=
  Symp.mk (fun k => Symp.x v (.inl k)) (fun k => Symp.z v (.inl k))

/-- A Pauli error on the blocks `κ`, as a Pauli error on blocks and ancillas. -/
def extendInl {κ X : Type} (v : Symp κ F2) : Symp (κ ⊕ X) F2 :=
  Symp.mk (Sum.elim (Symp.x v) 0) (Sum.elim (Symp.z v) 0)

@[simp] theorem restrictInl_extendInl {κ X : Type} (v : Symp κ F2) :
    restrictInl (extendInl (X := X) v) = v := by
  refine Symp.ext_xz ?_ ?_ <;> rfl

/-- The stabilizer space of `n` blocks of a code with stabilizer space `V`: every block is in
`V`. -/
def blockHat {B : Type} (n : ℕ) (V : Submodule F2 (Symp B F2)) :
    Submodule F2 (Symp (Fin n × B) F2) :=
  ⨅ j : Fin n, V.comap (LinearMap.funLeft F2 F2 (Sum.map (fun b => (j, b)) fun b => (j, b)))

/-! ### Propagation through a fragment -/

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- The Pauli operators injected at every step: the input error `v` before the first
instruction, and the faults `F` at their locations. -/
def stepFaultIn (v : Symp Q F2) (F : P.Loc → Symp Q F2) (t : Fin (P.flat.length + 1)) :
    Pauli Q :=
  GenPauli.ofSymp ((if t = 0 then v else 0) + ∑ l with P.faultStep l = t, F l)

/-- The Pauli error at the end of the fragment, from the input error `v` and the faults `F`. -/
def outFrame (v : Symp Q F2) (F : P.Loc → Symp Q F2) : Symp Q F2 :=
  (P.flat.cumErr (P.stepFaultIn v F) (Fin.last _)).toSymp

/-- The flip of the record of the fragment caused by the input error `v` and the faults `F`. -/
def flipIn (v : Symp Q F2) (F : P.Loc → Symp Q F2) : P.Loc → F2 :=
  P.locRecord (P.flat.recordShift (P.stepFaultIn v F) 0)

/-- The number of faulty locations: those with a nontrivial Pauli operator. -/
def nFaults (F : P.Loc → Symp Q F2) : ℕ := #{l | F l ≠ 0}

omit [DecidableEq Q] in
@[simp] theorem nFaults_zero : P.nFaults 0 = 0 := by simp [nFaults]

omit [Fintype Q] in
theorem stepFaultIn_zero (F : P.Loc → Symp Q F2) : P.stepFaultIn 0 F = P.stepFault F := by
  funext t
  simp [stepFaultIn, stepFault]

theorem flipIn_zero (F : P.Loc → Symp Q F2) : P.flipIn 0 F = P.flip F := by
  rw [flipIn, stepFaultIn_zero, flip]

/-- The branches of a fragment: faults on the qubits of their locations. -/
abbrev Branch : Type := {F : P.Loc → Symp Q F2 // P.Adm univ F}

end Frag

/-! ### The symplectic action of an operation -/

section Act

variable {Q : Type} [DecidableEq Q]

/-- The Hadamard gate on the qubit `j` exchanges `x_j` and `z_j` (Gottesman, Table 6.1). -/
def hAct (j : Q) (v : Symp Q F2) : Symp Q F2 :=
  Symp.mk (Function.update (Symp.x v) j (Symp.z v j)) (Function.update (Symp.z v) j (Symp.x v j))

/-- The phase gate on the qubit `j` adds `x_j` to `z_j` (Gottesman, Table 6.1). -/
def sAct (j : Q) (v : Symp Q F2) : Symp Q F2 :=
  Symp.mk (Symp.x v) (Function.update (Symp.z v) j (Symp.z v j + Symp.x v j))

/-- The controlled-NOT adds `x_c` to `x_t` and `z_t` to `z_c` (Gottesman, Table 6.1). -/
def cnotAct (c t : Q) (v : Symp Q F2) : Symp Q F2 :=
  Symp.mk (Function.update (Symp.x v) t (Symp.x v t + Symp.x v c))
    (Function.update (Symp.z v) c (Symp.z v c + Symp.z v t))

theorem hAct_add (j : Q) (v w : Symp Q F2) : hAct j (v + w) = hAct j v + hAct j w := by
  funext s; rcases s with i | i <;> simp [hAct, Function.update_apply, ite_add_ite]

theorem sAct_add (j : Q) (v w : Symp Q F2) : sAct j (v + w) = sAct j v + sAct j w := by
  funext s
  rcases s with i | i <;> simp [sAct, Function.update_apply, ite_add_ite, add_add_add_comm]

theorem cnotAct_add (c t : Q) (v w : Symp Q F2) :
    cnotAct c t (v + w) = cnotAct c t v + cnotAct c t w := by
  funext s
  rcases s with i | i <;> simp [cnotAct, Function.update_apply, ite_add_ite, add_add_add_comm]

namespace Op

/-- The symplectic action of an operation on Pauli errors (Gottesman, Table 6.1): `H` for the
Hadamard gate and the preparation of `|+⟩`, `S` for the phase gate, the controlled-NOT, and the
identity for the preparation of `|0⟩`, the wait and the measurements. -/
def act (o : Op Q) (v : Symp Q F2) : Symp Q F2 :=
  match o with
  | ⟨.prepPlus, q⟩ => hAct (q ⟨0, by decide⟩) v
  | ⟨.H, q⟩ => hAct (q ⟨0, by decide⟩) v
  | ⟨.S, q⟩ => sAct (q ⟨0, by decide⟩) v
  | ⟨.cnot, q⟩ => cnotAct (q ⟨0, by decide⟩) (q ⟨1, by decide⟩) v
  | ⟨.prep0, _⟩ => v
  | ⟨.wait, _⟩ => v
  | ⟨.measZ, _⟩ => v
  | ⟨.measX, _⟩ => v

/-- The bit recorded by an operation on the error `v` before it: the commutation bit of `v` with
the measured operator for a measurement, `0` otherwise. -/
def bit (o : Op Q) (v : Symp Q F2) : F2 :=
  match o with
  | ⟨.measZ, q⟩ => v (.inl (q ⟨0, by decide⟩))
  | ⟨.measX, q⟩ => v (.inr (q ⟨0, by decide⟩))
  | ⟨.prep0, _⟩ => 0
  | ⟨.prepPlus, _⟩ => 0
  | ⟨.wait, _⟩ => 0
  | ⟨.H, _⟩ => 0
  | ⟨.S, _⟩ => 0
  | ⟨.cnot, _⟩ => 0

theorem act_add (o : Op Q) (v w : Symp Q F2) : o.act (v + w) = o.act v + o.act w := by
  rcases o with ⟨k, q⟩
  cases k <;> simp only [act, hAct_add, sAct_add, cnotAct_add]

@[simp] theorem act_zero (o : Op Q) : o.act 0 = 0 := by
  have h := o.act_add 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

omit [DecidableEq Q] in
theorem bit_add (o : Op Q) (v w : Symp Q F2) : o.bit (v + w) = o.bit v + o.bit w := by
  rcases o with ⟨k, q⟩
  cases k <;> simp [bit]

omit [DecidableEq Q] in
@[simp] theorem bit_zero (o : Op Q) : o.bit 0 = 0 := by
  rcases o with ⟨k, q⟩
  cases k <;> simp [bit]

theorem act_of_isMeas {o : Op Q} (h : o.kind.IsMeas) (v : Symp Q F2) : o.act v = v := by
  rcases o with ⟨k, q⟩
  cases k <;> first | rfl | simp [Kind.IsMeas] at h

omit [DecidableEq Q] in
theorem bit_of_not_isMeas {o : Op Q} (h : ¬ o.kind.IsMeas) (v : Symp Q F2) : o.bit v = 0 := by
  rcases o with ⟨k, q⟩
  cases k <;> first | rfl | simp [Kind.IsMeas] at h

variable [Fintype Q]

/-- A measurement instruction records the bit `Op.bit`. -/
theorem form_of_instr_eq_mpp {o : Op Q} {M : Pauli Q} (h : o.instr = .mpp M) (e : Symp Q F2) :
    Symp.form e M.toSymp = o.bit e ∧ o.kind.IsMeas := by
  rcases o with ⟨k, q⟩
  cases k <;> simp only [instr, reduceCtorEq, CircuitInstr.mpp.injEq] at h <;> subst h <;>
    refine ⟨?_, trivial⟩ <;>
    simp [bit, Symp.form_apply, GenPauli.Z_def, GenPauli.X_def, GenPauli.toSymp_ofZ,
      GenPauli.toSymp_ofX, dotProduct, Pi.single_apply, CharTwo.neg_eq]

/-- The Pauli automorphism of the instruction of an operation acts on symplectic vectors by
`Op.act`. -/
theorem toSymp_instr_apply (o : Op Q) (P : Pauli Q) :
    (o.instr.toPauliAut P).toSymp = o.act P.toSymp := by
  rcases o with ⟨k, q⟩
  cases k <;>
    simp only [instr, act, CircuitInstr.toPauliAut_gate, CircuitInstr.toPauliAut_mpp,
      PauliAut.one_apply, CliffordGate.toPauliAut]
  · simp
  · rw [PauliAut.toSymp_apply, PauliAut.symplecticMatrix_hadamard, Symp.hadamardMatrix_mulVec]
    rfl
  · simp
  · rw [PauliAut.toSymp_apply, PauliAut.symplecticMatrix_hadamard, Symp.hadamardMatrix_mulVec]
    rfl
  · rw [PauliAut.toSymp_apply, PauliAut.symplecticMatrix_phaseGate, Symp.phaseMatrix_mulVec]
    rfl
  · rw [PauliAut.toSymp_apply, PauliAut.symplecticMatrix_cnot, Symp.cnotMatrix_mulVec]
    rfl

end Op

end Act

/-! ### Propagation location by location -/

section Propagation

variable {Q : Type} [DecidableEq Q]

/-- One location of propagation: the operation of the location acts on the error `e`, then the
fault of the location is added. -/
def errStep {α : Type*} (op : α → Op Q) (F : α → Symp Q F2) (e : Symp Q F2) (l : α) :
    Symp Q F2 :=
  (op l).act e + F l

theorem _root_.List.takeWhile_ne_eq_take_idxOf {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (h : a ∈ l) : l.takeWhile (· ≠ a) = l.take (l.idxOf a) := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      simp
    · have ha : a ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm hb)
      rw [List.takeWhile_cons_of_pos (by simpa using hb), List.idxOf_cons_ne _ hb,
        List.take_succ_cons, ih ha]

namespace Frag

variable [Fintype Q] (P : Frag Q)

/-- The error before the location `l`, from the input error `v` and the faults `F`: the
propagation through the locations before `l`. -/
def errBefore (v : Symp Q F2) (F : P.Loc → Symp Q F2) (l : P.Loc) : Symp Q F2 :=
  (P.order.takeWhile (· ≠ l)).foldl (errStep P.op F) v

omit [Fintype Q] in
theorem step_val (l : P.Loc) : (P.step l).val = P.order.idxOf l := by
  simp [step]

omit [Fintype Q] [DecidableEq Q] in
theorem idxOf_lt (l : P.Loc) : P.order.idxOf l < P.order.length :=
  List.idxOf_lt_length_of_mem (P.mem_order l)

omit [Fintype Q] [DecidableEq Q] in
theorem getElem_idxOf' (l : P.Loc) : P.order[P.order.idxOf l]'(P.idxOf_lt l) = l :=
  List.getElem_idxOf _

omit [Fintype Q] [DecidableEq Q] in
theorem idxOf_eq_iff {l : P.Loc} {k : ℕ} (hk : k < P.order.length) :
    P.order.idxOf l = k ↔ l = P.order[k] := by
  constructor
  · rintro rfl
    exact (P.getElem_idxOf' l).symm
  · rintro rfl
    simp [P.nodup]

omit [Fintype Q] in
theorem faultStep_val (l : P.Loc) : (P.faultStep l).val =
    if (P.op l).kind.IsMeas then P.order.idxOf l else P.order.idxOf l + 1 := by
  unfold faultStep
  split_ifs <;> simp [step_val]

omit [Fintype Q] in
theorem getElem_flat (k : ℕ) (hk : k < P.flat.length) :
    P.flat[k] = (P.op (P.order[k]'(by rwa [← P.length_flat]))).instr := by
  simp [flat]

omit [Fintype Q] in
/-- The faults injected at a step that belong to measurements: the fault of the location at that
step, if it is a measurement. -/
theorem sum_meas (F : P.Loc → Symp Q F2) (k : ℕ) (hk : k < P.order.length) :
    ∑ l with (P.faultStep l).val = k ∧ (P.op l).kind.IsMeas, F l =
      if (P.op (P.order[k])).kind.IsMeas then F (P.order[k]) else 0 := by
  split_ifs with hm
  · rw [sum_eq_single (P.order[k])]
    · intro l hl hne
      simp only [mem_filter, mem_univ, true_and, faultStep_val] at hl
      rw [ite_eq_left hl.2, P.idxOf_eq_iff hk] at hl
      exact absurd hl.1 hne
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ _, by
        rw [faultStep_val, ite_eq_left hm, P.idxOf_eq_iff hk], hm⟩) h
  · refine sum_eq_zero fun l hl => ?_
    simp only [mem_filter, mem_univ, true_and, faultStep_val] at hl
    rw [ite_eq_left hl.2, P.idxOf_eq_iff hk] at hl
    exact absurd (hl.1 ▸ hl.2) hm

omit [Fintype Q] in
/-- The faults injected at a step that belong to other locations: the fault of the location at
the previous step, if it is not a measurement. -/
theorem sum_not_meas (F : P.Loc → Symp Q F2) (k : ℕ) :
    ∑ l with (P.faultStep l).val = k ∧ ¬ (P.op l).kind.IsMeas, F l =
      if h : k = 0 then 0 else if h' : k - 1 < P.order.length then
        (if (P.op (P.order[k - 1])).kind.IsMeas then 0 else F (P.order[k - 1])) else 0 := by
  split_ifs with h0 h1 hm
  · refine sum_eq_zero fun l hl => ?_
    simp only [mem_filter, mem_univ, true_and, faultStep_val] at hl
    rw [ite_eq_right hl.2] at hl
    omega
  · refine sum_eq_zero fun l hl => ?_
    simp only [mem_filter, mem_univ, true_and, faultStep_val] at hl
    rw [ite_eq_right hl.2, show P.order.idxOf l + 1 = k ↔ P.order.idxOf l = k - 1 by omega,
      P.idxOf_eq_iff h1] at hl
    exact absurd (hl.1 ▸ hm) hl.2
  · rw [sum_eq_single (P.order[k - 1])]
    · intro l hl hne
      simp only [mem_filter, mem_univ, true_and, faultStep_val] at hl
      rw [ite_eq_right hl.2, show P.order.idxOf l + 1 = k ↔ P.order.idxOf l = k - 1 by omega,
        P.idxOf_eq_iff h1] at hl
      exact absurd hl.1 hne
    · intro h
      refine absurd (mem_filter.2 ⟨mem_univ _, ?_⟩) h
      rw [faultStep_val, ite_eq_right hm]
      refine ⟨?_, hm⟩
      have := (P.idxOf_eq_iff h1 (l := P.order[k - 1])).2 rfl
      omega
  · refine sum_eq_zero fun l hl => ?_
    simp only [mem_filter, mem_univ, true_and, faultStep_val] at hl
    rw [ite_eq_right hl.2] at hl
    have := P.idxOf_lt l
    omega

omit [Fintype Q] in
theorem toSymp_stepFaultIn (v : Symp Q F2) (F : P.Loc → Symp Q F2) (k : ℕ)
    (hk : k < P.flat.length + 1) :
    (P.stepFaultIn v F ⟨k, hk⟩).toSymp = (if k = 0 then v else 0) +
      ∑ l with (P.faultStep l).val = k ∧ (P.op l).kind.IsMeas, F l +
      ∑ l with (P.faultStep l).val = k ∧ ¬ (P.op l).kind.IsMeas, F l := by
  rw [stepFaultIn, GenPauli.toSymp_ofSymp, add_assoc, ← sum_filter_add_sum_filter_not _
    (fun l => (P.op l).kind.IsMeas), filter_filter, filter_filter]
  congr 1
  · simp [Fin.ext_iff]

/-- The cumulative error of the flat circuit, location by location: before step `k` it is the
propagation through the first `k` locations, plus the fault of the location at step `k` if it is
a measurement (whose fault is injected before it). -/
theorem toSymp_cumErrAux (v : Symp Q F2) (F : P.Loc → Symp Q F2) (k : ℕ)
    (hk : k ≤ P.flat.length) :
    (P.flat.cumErrAux (P.stepFaultIn v F) k hk).toSymp =
      (P.order.take k).foldl (errStep P.op F) v +
        ∑ l with (P.faultStep l).val = k ∧ (P.op l).kind.IsMeas, F l := by
  induction k with
  | zero =>
    have h0 := P.sum_not_meas F 0
    rw [dite_eq_left rfl] at h0
    simp only [FlatCircuit.cumErrAux, List.take_zero, List.foldl_nil]
    rw [toSymp_stepFaultIn, h0, ite_eq_left rfl, add_zero]
  | succ k ih =>
    have hk' : k < P.order.length := by rw [← P.length_flat]; omega
    simp only [FlatCircuit.cumErrAux, GenPauli.toSymp_mul, toSymp_stepFaultIn,
      ite_eq_right (Nat.succ_ne_zero k)]
    rw [P.getElem_flat k (by omega), Op.toSymp_instr_apply, ih (by omega), P.sum_meas F k hk',
      P.sum_not_meas F (k + 1), dite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
      dite_eq_left hk',
      List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Op.act_add]
    simp only [errStep, zero_add]
    split_ifs with hm
    · rw [Op.act_of_isMeas hm, Op.act_of_isMeas hm]
      abel
    · rw [Op.act_zero]
      abel

/-- **The final error, location by location**: the error at the end of a fragment is the
propagation of the input error and the faults through its locations in time order. -/
theorem outFrame_eq (v : Symp Q F2) (F : P.Loc → Symp Q F2) :
    P.outFrame v F = P.order.foldl (errStep P.op F) v := by
  rw [outFrame, FlatCircuit.cumErr]
  refine (P.toSymp_cumErrAux v F _ _).trans ?_
  rw [Fin.val_last, show List.take P.flat.length P.order = P.order by
    rw [P.length_flat, List.take_length]]
  convert add_zero _
  refine sum_eq_zero fun l hl => ?_
  simp only [mem_filter, mem_univ, true_and, faultStep_val] at hl
  rw [ite_eq_left hl.2] at hl
  exact absurd hl.1 (by rw [P.length_flat]; exact (P.idxOf_lt l).ne)

/-- **The flip, location by location**: the flip of the record at a location is the bit its
operation records on the error before it plus its fault. -/
theorem flipIn_eq (v : Symp Q F2) (F : P.Loc → Symp Q F2) (l : P.Loc) :
    P.flipIn v F l = (P.op l).bit (P.errBefore v F l + F l) := by
  have hl := P.idxOf_lt l
  have hcum : (P.flat.cumErr (P.stepFaultIn v F) (P.step l).castSucc).toSymp =
      P.errBefore v F l + (if (P.op l).kind.IsMeas then F l else 0) := by
    rw [FlatCircuit.cumErr]
    refine (P.toSymp_cumErrAux v F _ _).trans ?_
    rw [Fin.val_castSucc, step_val, P.sum_meas F _ hl, P.getElem_idxOf', errBefore,
      List.takeWhile_ne_eq_take_idxOf (P.mem_order l)]
  have hlt : (P.step l).val < P.order.length := by rw [step_val]; exact hl
  have hget : P.order[(P.step l).val]'hlt = l := by simp only [step_val]; exact P.getElem_idxOf' l
  rw [flipIn, locRecord]
  by_cases hm : (P.op l).kind.IsMeas
  · obtain ⟨M, hM⟩ : ∃ M, (P.op l).instr = .mpp M := by
      generalize P.op l = o at hm ⊢
      rcases o with ⟨k, q⟩
      cases k <;> first | exact ⟨_, rfl⟩ | simp [Kind.IsMeas] at hm
    have hstep : P.flat[(P.step l).val] = .mpp M := by
      rw [P.getElem_flat]
      exact (congrArg (fun x => (P.op x).instr) hget).trans hM
    obtain ⟨m₀, hm₀, hP⟩ := FlatCircuit.exists_measStep_eq P.flat hstep
    rw [sum_eq_single m₀]
    · rw [FlatCircuit.recordShift, hm₀, hcum, ite_eq_left hm, Pi.zero_apply, add_zero, hP]
      exact (Op.form_of_instr_eq_mpp hM _).1
    · intro m hm' hne
      exact absurd (FlatCircuit.measStep_injective _ ((mem_filter.1 hm').2.trans hm₀.symm)) hne
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ m₀, hm₀⟩) h
  · rw [Op.bit_of_not_isMeas hm]
    refine sum_eq_zero fun m hm' => ?_
    have h1 := FlatCircuit.getElem_measStep P.flat m
    have e : (P.flat.measStep m).val = (P.step l).val := by rw [(mem_filter.1 hm').2]
    simp only [e] at h1
    rw [P.getElem_flat, hget] at h1
    exact absurd (Op.form_of_instr_eq_mpp h1 0).2 hm

omit [Fintype Q] in
theorem foldl_errStep_add {α : Type*} (op : α → Op Q) (F F' : α → Symp Q F2) (l : List α)
    (v v' : Symp Q F2) :
    l.foldl (errStep op (F + F')) (v + v') =
      l.foldl (errStep op F) v + l.foldl (errStep op F') v' := by
  induction l generalizing v v' with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    simp only [errStep, Op.act_add, Pi.add_apply]
    abel

omit [Fintype Q] in
theorem errBefore_add (v v' : Symp Q F2) (F F' : P.Loc → Symp Q F2) (l : P.Loc) :
    P.errBefore (v + v') (F + F') l = P.errBefore v F l + P.errBefore v' F' l :=
  foldl_errStep_add _ _ _ _ _ _

/-- **Linearity of the flip** in the input error and the faults jointly. -/
theorem flipIn_add (v v' : Symp Q F2) (F F' : P.Loc → Symp Q F2) :
    P.flipIn (v + v') (F + F') = P.flipIn v F + P.flipIn v' F' := by
  funext l
  simp only [Pi.add_apply, flipIn_eq, errBefore_add, ← Op.bit_add]
  congr 1
  abel

/-- **Linearity of the final error** in the input error and the faults jointly. -/
theorem outFrame_add (v v' : Symp Q F2) (F F' : P.Loc → Symp Q F2) :
    P.outFrame (v + v') (F + F') = P.outFrame v F + P.outFrame v' F' := by
  simp only [outFrame_eq, foldl_errStep_add]

/-- The flip of an input error and faults is the flip of the input error plus the flip of the
faults. -/
theorem flipIn_eq_add_flip (v : Symp Q F2) (F : P.Loc → Symp Q F2) :
    P.flipIn v F = P.flipIn v 0 + P.flip F := by
  rw [← flipIn_zero, ← flipIn_add, add_zero, zero_add]

end Frag

end Propagation

end FTQCLean.Tower
