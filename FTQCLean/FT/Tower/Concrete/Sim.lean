/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.FrameGadget

/-!
# Fragments from instruction lists and their Pauli-frame simulation

A concrete gadget fragment is written as a list of *raw instructions*: a kind and one or two
qubits. `Concrete.frag` turns such a list into a `Frag` whose locations are the positions of the
list, in list order. For these fragments the propagated input error and the flip of the record
(`Frag.outFrame`, `Frag.flipIn`) are computed by a step-by-step symplectic simulation
(`Concrete.state`): a fault at a measurement is applied before the measurement and every other
fault after its operation, the Clifford operations act on symplectic vectors by their binary
symplectic matrices, and the outcome of a measurement of `Z` (of `X`) flips when the propagated
error has an `X` (a `Z`) component on the measured qubit (Delfosse–Paetznick, Proposition 1).

The simulation is then run on bit masks: a symplectic vector on the qubits `Q` is stored as two
natural numbers, the bits of the `X` and `Z` parts at the positions `ι q` for an injective
numbering `ι` of the qubits (`Concrete.dec`). `Concrete.natRun` is the bit-mask simulation of a
list of instructions with a list of faults; `Concrete.outFrame_dec` and `Concrete.flipIn_dec`
identify its results with `Frag.outFrame` and `Frag.flipIn`. The kernel evaluates `natRun`
quickly, which is what the finite checks of the concrete gadgets use.

Source: N. Delfosse and A. Paetznick, *Spacetime codes of Clifford circuits* (`2304.05943v2`),
Proposition 1; Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.4
(the binary symplectic representation of Clifford gates).

## Main definitions

* `FTQCLean.Tower.Concrete.RawOp`, `FTQCLean.Tower.Concrete.frag`: fragments from instruction
  lists.
* `FTQCLean.Tower.Concrete.state`: the propagated error before every step.
* `FTQCLean.Tower.Concrete.natRun`: the bit-mask simulation.

## Main statements

* `FTQCLean.Tower.Concrete.outFrame_eq_state`, `FTQCLean.Tower.Concrete.flipIn_eq_state`: the
  propagation through a fragment is the step-by-step simulation.
* `FTQCLean.Tower.Concrete.outFrame_dec`, `FTQCLean.Tower.Concrete.flipIn_dec`: and it is
  computed by the bit-mask simulation.
* `FTQCLean.Tower.Concrete.outFrame_add`, `FTQCLean.Tower.Concrete.flipIn_add`: linearity.
-/

open Finset

namespace FTQCLean.Tower.Concrete

/-! ### Raw instructions -/

/-- A raw instruction: a kind and its qubits; the second qubit is used only by `cnot`, where the
first is the control and the second the target. -/
structure RawOp (Q : Type) where
  /-- The kind of the instruction. -/
  kind : Kind
  /-- The first qubit (the control of a `cnot`). -/
  q0 : Q
  /-- The second qubit (the target of a `cnot`; ignored otherwise). -/
  q1 : Q

namespace RawOp

variable {Q : Type}

/-- A raw instruction is valid if a `cnot` acts on two distinct qubits. -/
def Valid [DecidableEq Q] (o : RawOp Q) : Prop := o.kind = .cnot → o.q0 ≠ o.q1

instance [DecidableEq Q] (o : RawOp Q) : Decidable o.Valid := by unfold Valid; infer_instance

/-- The qubits of a valid raw instruction, as an embedding. -/
def emb [DecidableEq Q] (o : RawOp Q) (h : o.Valid) : Fin o.kind.arity ↪ Q where
  toFun i := if i.val = 0 then o.q0 else o.q1
  inj' := by
    intro i j hij
    rcases o with ⟨k, q0, q1⟩
    have hi := i.isLt
    have hj := j.isLt
    cases k <;> simp only [Kind.arity] at hi hj <;> try exact Fin.ext (by omega)
    have h' : q0 ≠ q1 := h rfl
    apply Fin.ext
    by_cases h0 : i.val = 0 <;> by_cases h1 : j.val = 0 <;> simp only [h0, h1, ↓reduceIte] at hij
    · omega
    · exact absurd hij h'
    · exact absurd hij.symm h'
    · omega

/-- The operation of a valid raw instruction. -/
def toOp [DecidableEq Q] (o : RawOp Q) (h : o.Valid) : Op Q := ⟨o.kind, o.emb h⟩

/-- The action of the operation of a raw instruction on symplectic vectors (its binary
symplectic matrix): `H` exchanges the `x` and `z` bits of its qubit, `S` adds the `x` bit to
the `z` bit, the controlled-NOT adds the `x` bit of the control to the target and the `z` bit
of the target to the control; preparations of `|0⟩`, waits and measurements act trivially, and
preparation of `|+⟩` is `H` on a fresh qubit. -/
def act [DecidableEq Q] (o : RawOp Q) (v : Symp Q F2) : Symp Q F2 :=
  match o.kind with
  | .prepPlus | .H => Symp.mk (Function.update (Symp.x v) o.q0 (Symp.z v o.q0))
      (Function.update (Symp.z v) o.q0 (Symp.x v o.q0))
  | .S => Symp.mk (Symp.x v) (Function.update (Symp.z v) o.q0 (Symp.z v o.q0 + Symp.x v o.q0))
  | .cnot => Symp.mk (Function.update (Symp.x v) o.q1 (Symp.x v o.q1 + Symp.x v o.q0))
      (Function.update (Symp.z v) o.q0 (Symp.z v o.q0 + Symp.z v o.q1))
  | _ => v

/-- The flip of the outcome of a measurement caused by the error `v` just before it: the `x` bit
of the measured qubit for a measurement of `Z`, the `z` bit for a measurement of `X`, and `0`
for an instruction that is not a measurement. -/
def measBit (o : RawOp Q) (v : Symp Q F2) : F2 :=
  match o.kind with
  | .measZ => Symp.x v o.q0
  | .measX => Symp.z v o.q0
  | _ => 0

theorem act_add [DecidableEq Q] (o : RawOp Q) (v w : Symp Q F2) :
    o.act (v + w) = o.act v + o.act w := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;> simp only [act]
  all_goals
    refine Symp.ext_xz ?_ ?_ <;> funext q <;>
      simp only [Symp.x_mk, Symp.z_mk, map_add, Pi.add_apply, Function.update_apply] <;>
      split_ifs <;> ring

@[simp] theorem act_zero [DecidableEq Q] (o : RawOp Q) : o.act 0 = 0 := by
  have h := o.act_add 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem measBit_add (o : RawOp Q) (v w : Symp Q F2) :
    o.measBit (v + w) = o.measBit v + o.measBit w := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;> simp [measBit]

@[simp] theorem measBit_zero (o : RawOp Q) : o.measBit 0 = 0 := by
  have h := o.measBit_add 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem measBit_of_not_isMeas (o : RawOp Q) (hk : ¬ o.kind.IsMeas) (v : Symp Q F2) :
    o.measBit v = 0 := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;> simp [measBit, Kind.IsMeas] at hk ⊢

/-- The symplectic action of the instruction of the operation of a raw instruction. -/
theorem toSymp_instr [Fintype Q] [DecidableEq Q] (o : RawOp Q) (h : o.Valid) (P : Pauli Q) :
    ((o.toOp h).instr.toPauliAut P).toSymp = o.act P.toSymp := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;>
    simp [toOp, Op.instr, act, CircuitInstr.toPauliAut, CliffordGate.toPauliAut, emb,
      Pauli.hadamardFun, Pauli.phaseFun, Pauli.cnotFun, GenPauli.toSymp]

/-- The flip of a measurement outcome is the commutation bit with the measured Pauli
operator. -/
theorem form_measured [Fintype Q] [DecidableEq Q] (o : RawOp Q) (v : Symp Q F2) :
    (o.kind = .measZ → Symp.form v (Pauli.Z o.q0 : Pauli Q).toSymp = o.measBit v) ∧
    (o.kind = .measX → Symp.form v (Pauli.X o.q0 : Pauli Q).toSymp = o.measBit v) := by
  rcases o with ⟨k, q0, q1⟩
  refine ⟨fun hk => ?_, fun hk => ?_⟩ <;> subst hk <;>
    simp [measBit, Symp.form_apply, Pauli.Z, Pauli.X, GenPauli.toSymp_ofZ,
      GenPauli.toSymp_ofX]

theorem instr_of_measZ [DecidableEq Q] (o : RawOp Q) (h : o.Valid) (hk : o.kind = .measZ) :
    (o.toOp h).instr = .mpp (Pauli.Z o.q0) := by
  rcases o with ⟨k, q0, q1⟩
  subst hk
  simp [toOp, Op.instr, emb]

theorem instr_of_measX [DecidableEq Q] (o : RawOp Q) (h : o.Valid) (hk : o.kind = .measX) :
    (o.toOp h).instr = .mpp (Pauli.X o.q0) := by
  rcases o with ⟨k, q0, q1⟩
  subst hk
  simp [toOp, Op.instr, emb]

theorem instr_of_not_isMeas [DecidableEq Q] (o : RawOp Q) (h : o.Valid)
    (hk : ¬ o.kind.IsMeas) : ∃ g, (o.toOp h).instr = .gate g := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;> simp [toOp, Op.instr, Kind.IsMeas] at hk ⊢

end RawOp

/-! ### Fragments from instruction lists -/

variable {Q : Type}

/-- The fragment of a list of valid raw instructions: its locations are the positions of the list,
in list order. -/
def frag [DecidableEq Q] (L : List (RawOp Q)) (h : ∀ o ∈ L, o.Valid) : Frag Q where
  Loc := Fin L.length
  op i := (L.get i).toOp (h _ (List.get_mem L i))
  order := List.finRange L.length
  nodup := List.nodup_finRange _
  mem_order := List.mem_finRange

/-! ### The step-by-step simulation -/

section State

variable (L : List (RawOp Q))

/-- The fault injected just before the instruction at position `k`: the fault of a
measurement. -/
def preFault (F : Fin L.length → Symp Q F2) (k : ℕ) : Symp Q F2 :=
  if hk : k < L.length then (if (L.get ⟨k, hk⟩).kind.IsMeas then F ⟨k, hk⟩ else 0) else 0

/-- The fault injected just after the instruction at position `k`: the fault of an instruction
that is not a measurement. -/
def postFault (F : Fin L.length → Symp Q F2) (k : ℕ) : Symp Q F2 :=
  if hk : k < L.length then (if (L.get ⟨k, hk⟩).kind.IsMeas then 0 else F ⟨k, hk⟩) else 0

/-- The action of the instruction at position `k` (the identity past the end). -/
def actAt [DecidableEq Q] (k : ℕ) (v : Symp Q F2) : Symp Q F2 :=
  if hk : k < L.length then (L.get ⟨k, hk⟩).act v else v

/-- The propagated error just before the instruction at position `k`, including the fault
injected there: the input error `v` and the faults `F` propagated through the instructions
before position `k`. -/
def state [DecidableEq Q] (v : Symp Q F2) (F : Fin L.length → Symp Q F2) : ℕ → Symp Q F2
  | 0 => v + preFault L F 0
  | k + 1 => preFault L F (k + 1) + postFault L F k + actAt L k (state v F k)

theorem preFault_add (F G : Fin L.length → Symp Q F2) (k : ℕ) :
    preFault L (F + G) k = preFault L F k + preFault L G k := by
  unfold preFault; split_ifs <;> simp

theorem postFault_add (F G : Fin L.length → Symp Q F2) (k : ℕ) :
    postFault L (F + G) k = postFault L F k + postFault L G k := by
  unfold postFault; split_ifs <;> simp

theorem actAt_add [DecidableEq Q] (k : ℕ) (v w : Symp Q F2) :
    actAt L k (v + w) = actAt L k v + actAt L k w := by
  unfold actAt; split_ifs
  · exact RawOp.act_add _ _ _
  · rfl

/-- The simulation is linear in the input error and the faults. -/
theorem state_add [DecidableEq Q] (v w : Symp Q F2) (F G : Fin L.length → Symp Q F2) (k : ℕ) :
    state L (v + w) (F + G) k = state L v F k + state L w G k := by
  induction k with
  | zero => simp only [state, preFault_add]; abel
  | succ k ih => simp only [state, preFault_add, postFault_add, ih, actAt_add]; abel

end State

/-! ### The simulation computes the propagation through the fragment -/

section Bridge

variable [Fintype Q] [DecidableEq Q] (L : List (RawOp Q)) (h : ∀ o ∈ L, o.Valid)

omit [Fintype Q] in
theorem length_flat_frag : (frag L h).flat.length = L.length := by
  simp [Frag.flat, frag]

omit [Fintype Q] in
theorem getElem_flat_frag (k : ℕ) (hk : k < (frag L h).flat.length) :
    (frag L h).flat[k] = ((L.get ⟨k, by simpa [length_flat_frag] using hk⟩).toOp
      (h _ (List.get_mem _ _))).instr := by
  simp [Frag.flat, frag]

omit [Fintype Q] in
theorem val_step_frag (l : (frag L h).Loc) :
    ((frag L h).step l).val = (l : Fin L.length).val := by
  change List.idxOf l (List.finRange L.length) = l.val
  exact List.idxOf_finRange l

omit [Fintype Q] in
theorem val_faultStep_frag (l : (frag L h).Loc) :
    ((frag L h).faultStep l).val =
      if (L.get l).kind.IsMeas then (l : Fin L.length).val else (l : Fin L.length).val + 1 := by
  have hs := val_step_frag L h l
  have hk : ((frag L h).op l).kind = (L.get l).kind := rfl
  unfold Frag.faultStep
  rw [hk]
  split_ifs <;> simp [hs]

theorem sum_ite_val_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (P : Fin n → Prop)
    [DecidablePred P] (f : Fin n → M) (k : ℕ) :
    ∑ l : Fin n, (if l.val = k ∧ P l then f l else 0) =
      if hk : k < n then (if P ⟨k, hk⟩ then f ⟨k, hk⟩ else 0) else 0 := by
  split_ifs with hk hP
  · rw [sum_eq_single ⟨k, hk⟩]
    · simp [hP]
    · intro b _ hb
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hb (Fin.ext h1)
    · simp
  · refine sum_eq_zero fun b _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    obtain rfl : b = ⟨k, hk⟩ := Fin.ext h1
    exact hP h2
  · refine sum_eq_zero fun b _ => ?_
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hk (h1 ▸ b.isLt)

omit [Fintype Q] in
/-- The faults injected at a step: the fault of the measurement at that position and the fault
of the instruction before it when it is not a measurement. -/
theorem sum_faultStep_frag (F : Fin L.length → Symp Q F2)
    (t : Fin ((frag L h).flat.length + 1)) :
    ∑ l with (frag L h).faultStep l = t, F l =
      preFault L F t.val + (if t.val = 0 then 0 else postFault L F (t.val - 1)) := by
  rw [sum_filter]
  have hsplit : ∀ l : Fin L.length, (if (frag L h).faultStep l = t then F l else 0) =
      (if (l.val = t.val ∧ (L.get l).kind.IsMeas) then F l else 0) +
      (if (l.val = t.val - 1 ∧ t.val ≠ 0 ∧ ¬ (L.get l).kind.IsMeas) then F l else 0) := by
    intro l
    have hv := val_faultStep_frag L h l
    by_cases hm : (L.get l).kind.IsMeas
    · have e : ((frag L h).faultStep l = t) ↔ l.val = t.val := by
        rw [Fin.ext_iff, hv, if_pos hm]
      simp only [e, hm, and_true, not_true_eq_false, and_false, if_false, add_zero]
    · have e : ((frag L h).faultStep l = t) ↔ (l.val = t.val - 1 ∧ t.val ≠ 0) := by
        rw [Fin.ext_iff, hv, if_neg hm]
        omega
      simp only [e, hm, and_false, if_false, zero_add, not_false_eq_true, and_true]
  rw [sum_congr rfl fun l _ => hsplit l, sum_add_distrib, sum_ite_val_eq]
  congr 1
  · rfl
  · rw [sum_ite_val_eq]
    unfold postFault
    by_cases ht : t.val = 0 <;> simp [ht]

omit [Fintype Q] in
theorem toSymp_stepFaultIn_frag (v : Symp Q F2) (F : Fin L.length → Symp Q F2)
    (t : Fin ((frag L h).flat.length + 1)) :
    ((frag L h).stepFaultIn v F t).toSymp =
      (if t = 0 then v else 0) + preFault L F t.val +
        (if t.val = 0 then 0 else postFault L F (t.val - 1)) := by
  rw [Frag.stepFaultIn, GenPauli.toSymp_ofSymp, sum_faultStep_frag, add_assoc]

/-- **The cumulative error of the fragment is the simulated state.** -/
theorem toSymp_cumErr_frag (v : Symp Q F2) (F : Fin L.length → Symp Q F2) (k : ℕ)
    (hk : k < (frag L h).flat.length + 1) :
    ((frag L h).flat.cumErr ((frag L h).stepFaultIn v F) ⟨k, hk⟩).toSymp = state L v F k := by
  induction k with
  | zero =>
    change ((frag L h).stepFaultIn v F 0).toSymp = _
    rw [toSymp_stepFaultIn_frag]
    simp [state]
  | succ k ih =>
    have hk' : k < (frag L h).flat.length := by omega
    have e1 : (⟨k + 1, hk⟩ : Fin ((frag L h).flat.length + 1)) =
        (⟨k, hk'⟩ : Fin (frag L h).flat.length).succ := rfl
    rw [e1, FlatCircuit.cumErr_succ, GenPauli.toSymp_mul, getElem_flat_frag,
      RawOp.toSymp_instr, ← e1, toSymp_stepFaultIn_frag]
    have e2 : (⟨k, hk'⟩ : Fin (frag L h).flat.length).castSucc = ⟨k, by omega⟩ := rfl
    rw [e2, ih (by omega)]
    have hkL : k < L.length := by rwa [length_flat_frag] at hk'
    simp [state, actAt, hkL, Fin.ext_iff]

/-- **The propagated error at the end of the fragment is the simulated state at the end.** -/
theorem outFrame_eq_state (v : Symp Q F2) (F : Fin L.length → Symp Q F2) :
    (frag L h).outFrame v F = state L v F L.length := by
  unfold Frag.outFrame
  rw [show Fin.last (frag L h).flat.length = ⟨(frag L h).flat.length, by omega⟩ from rfl,
    toSymp_cumErr_frag, length_flat_frag]

/-- **The flip of the record of the fragment is the measured bit of the simulated state.** -/
theorem flipIn_eq_state (v : Symp Q F2) (F : Fin L.length → Symp Q F2) (l : (frag L h).Loc) :
    (frag L h).flipIn v F l = (L.get l).measBit (state L v F (l : Fin L.length).val) := by
  have hl := val_step_frag L h l
  have hlt : (l : Fin L.length).val < (frag L h).flat.length := by
    rw [length_flat_frag]; exact l.isLt
  unfold Frag.flipIn Frag.locRecord
  rw [sum_filter]
  by_cases hm : (L.get l).kind.IsMeas
  · obtain ⟨P, hP, hform⟩ : ∃ P : Pauli Q,
        ((L.get l).toOp (h _ (List.get_mem _ _))).instr = .mpp P ∧
          ∀ w, Symp.form w P.toSymp = (L.get l).measBit w := by
      rcases hk : (L.get l).kind with _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [Kind.IsMeas, hk] at hm
      · exact ⟨_, RawOp.instr_of_measZ _ _ hk, fun w => ((L.get l).form_measured w).1 hk⟩
      · exact ⟨_, RawOp.instr_of_measX _ _ hk, fun w => ((L.get l).form_measured w).2 hk⟩
    have hstep : (frag L h).flat[((frag L h).step l).val]'((frag L h).step l).isLt =
        .mpp P := by
      rw [getElem_flat_frag, ← hP]
      congr 2
      exact Fin.ext hl
    obtain ⟨m, hm1, hm2⟩ := FlatCircuit.exists_measStep_eq _ hstep
    rw [sum_eq_single m]
    · rw [if_pos hm1, FlatCircuit.recordShift, Pi.zero_apply, add_zero, hm2, hform]
      have e : (FlatCircuit.measStep (frag L h).flat m).castSucc =
          ⟨(l : Fin L.length).val, by omega⟩ := by
        ext; simp [hm1, hl]
      rw [e, toSymp_cumErr_frag]
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (FlatCircuit.measStep_injective _ (hb'.trans hm1.symm))
    · simp
  · rw [RawOp.measBit_of_not_isMeas _ hm]
    refine sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro hm1
    obtain ⟨g, hg⟩ := RawOp.instr_of_not_isMeas (L.get l) (h _ (List.get_mem _ _)) hm
    have h1 := FlatCircuit.getElem_measStep (frag L h).flat m
    have h2 : (frag L h).flat[(FlatCircuit.measStep (frag L h).flat m).val] = .gate g := by
      rw [getElem_flat_frag, ← hg]
      congr 2
      exact Fin.ext (by simp [hm1, hl])
    rw [h1] at h2
    cases h2

end Bridge

end FTQCLean.Tower.Concrete
