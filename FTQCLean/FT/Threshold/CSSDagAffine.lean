/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSDag

/-!
# The CSS circuit on its wiring is affine

The circuit `C` on its wiring (`CSSTower.Circuit.dagWith`) acts at every location by one step of
each picture, and a step is additive in its fault, its fresh bit and its input
(`CSSTower.step_add`). So the values a location puts on its output links and its record are
additive in the faults, the tape and the values on its input links
(`CSSTower.Circuit.dagWith_act_add`, `CSSTower.Circuit.dagWith_res_add`), and so are the ideal
values on the links (`CSSTower.Circuit.ideal_dagWith_add`). The record of a location is read in the
picture that sees its basis, where no fresh bit is drawn: it does not depend on the tape
(`CSSTower.Circuit.dagWith_res_tape`). A `CNOT` or a wait draws no fresh bit either
(`CSSTower.Circuit.dagWith_act_tape`), and a preparation puts its own value on its output link
whatever its input (`CSSTower.Circuit.dagWith_act_prep`).

## Main statements

* `CSSTower.Circuit.dagWith_act_add`, `CSSTower.Circuit.dagWith_res_add`,
  `CSSTower.Circuit.ideal_dagWith_add`: additivity.
* `CSSTower.Circuit.dagWith_res_tape`, `CSSTower.Circuit.dagWith_act_tape`: no fresh bit.
* `CSSTower.Circuit.dagWith_act_prep`: the output of a preparation.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1, Section 12.3; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §5.
-/

open Finset

namespace CSSTower

namespace Circuit

variable {Out : Type} {C : Circuit Out}

/-- The location of a label in a split of the program is the location of the label. -/
theorem op_eq_of_split {pre rest : List (C.L × Op C.Q)} {j : C.L} {op op' : Op C.Q}
    (hs : C.prog = pre ++ (j, op') :: rest) (hj : (j, op) ∈ C.prog) : op' = op := by
  obtain ⟨h1, h2⟩ := notMem_of_split hs
  rw [hs, List.mem_append, List.mem_cons] at hj
  rcases hj with hj | hj | hj
  · exact absurd (List.mem_map_of_mem (f := Prod.fst) hj) h1
  · exact (Prod.ext_iff.mp hj).2.symm
  · exact absurd (List.mem_map_of_mem (f := Prod.fst) hj) h2

/-- The input of a location is additive in the values on its input links. -/
theorem inSt_add (j : C.L) (y y' : C.Link → Bool) :
    C.inSt j (y + y') = C.inSt j y + C.inSt j y' := by
  ext q
  · simp only [inSt, Pi.add_apply, sum_add_distrib, PSt.add_v]
  · simp only [inSt, PSt.add_r, Pi.add_apply]
    rfl

/-- **A location on its input links is additive** in its faults, its tape and its inputs. -/
theorem locSt_add (β : C.L → Bool) (G G' : C.L → PF) (ω ω' : C.L → Bool) (j : C.L)
    (y y' : C.Link → Bool) :
    C.locSt β (G + G') (ω + ω') j (y + y') = C.locSt β G ω j y + C.locSt β G' ω' j y' := by
  rw [locSt, inSt_add, run_add]
  rfl

/-- **The values a location puts on its output links are additive** in the faults, the tape and
the values on its input links. -/
theorem dagWith_act_add (F F' : C.L → Fault) (ω ω' : C.L → Bool) (j : C.L)
    (x x' : C.Link → Bool × Bool) (k : C.Link) :
    (C.dagWith (F + F') (ω + ω')).act j (x + x') k =
      (C.dagWith F ω).act j x k + (C.dagWith F' ω').act j x' k := by
  have h1 := locSt_add C.basis (fun l => (F l).1) (fun l => (F' l).1) ω ω' j
    (fun k => (x k).1) (fun k => (x' k).1)
  have h2 := locSt_add (fun l => !C.basis l) (fun l => (F l).2) (fun l => (F' l).2) ω ω' j
    (fun k => (x k).2) (fun k => (x' k).2)
  change ((C.locSt C.basis (fun l => (F l).1 + (F' l).1) (ω + ω') j
      fun k => (x k).1 + (x' k).1).v k.val.2,
    (C.locSt (fun l => !C.basis l) (fun l => (F l).2 + (F' l).2) (ω + ω') j
      fun k => (x k).2 + (x' k).2).v k.val.2) = _
  rw [show (fun l => (F l).1 + (F' l).1) = (fun l => (F l).1) + fun l => (F' l).1 from rfl,
    show (fun k => (x k).1 + (x' k).1) = (fun k => (x k).1) + fun k => (x' k).1 from rfl, h1,
    show (fun l => (F l).2 + (F' l).2) = (fun l => (F l).2) + fun l => (F' l).2 from rfl,
    show (fun k => (x k).2 + (x' k).2) = (fun k => (x k).2) + fun k => (x' k).2 from rfl, h2]
  rfl

/-- **The record of a location is additive** in the faults, the tape and the values on its input
links. -/
theorem dagWith_res_add (F F' : C.L → Fault) (ω ω' : C.L → Bool) (j : C.L)
    (x x' : C.Link → Bool × Bool) :
    (C.dagWith (F + F') (ω + ω')).res j (x + x') =
      (C.dagWith F ω).res j x + (C.dagWith F' ω').res j x' := by
  have h1 := locSt_add C.basis (fun l => (F l).1) (fun l => (F' l).1) ω ω' j
    (fun k => (x k).1) (fun k => (x' k).1)
  have h2 := locSt_add (fun l => !C.basis l) (fun l => (F l).2) (fun l => (F' l).2) ω ω' j
    (fun k => (x k).2) (fun k => (x' k).2)
  change (if C.basis j then (C.locSt (fun l => !C.basis l) (fun l => (F l).2 + (F' l).2)
      (ω + ω') j fun k => (x k).2 + (x' k).2).r j
    else (C.locSt C.basis (fun l => (F l).1 + (F' l).1) (ω + ω') j
      fun k => (x k).1 + (x' k).1).r j) = _
  rw [show (fun l => (F l).1 + (F' l).1) = (fun l => (F l).1) + fun l => (F' l).1 from rfl,
    show (fun k => (x k).1 + (x' k).1) = (fun k => (x k).1) + fun k => (x' k).1 from rfl, h1,
    show (fun l => (F l).2 + (F' l).2) = (fun l => (F l).2) + fun l => (F' l).2 from rfl,
    show (fun k => (x k).2 + (x' k).2) = (fun k => (x k).2) + fun k => (x' k).2 from rfl, h2]
  change _ = (if C.basis j then _ else _) + (if C.basis j then _ else _)
  split_ifs <;> rfl

/-- **The ideal values on the links are additive** in the faults and the tape. -/
theorem ideal_dagWith_add (F F' : C.L → Fault) (ω ω' : C.L → Bool) :
    (C.dagWith (F + F') (ω + ω')).ideal = (C.dagWith F ω).ideal + (C.dagWith F' ω').ideal := by
  refine ((C.dagWith (F + F') (ω + ω')).eq_ideal fun k => ?_).symm
  rw [dagWith_act_add, Pi.add_apply, ← (C.dagWith F ω).ideal_spec k,
    ← (C.dagWith F' ω').ideal_spec k]

/-- **The record of a location does not depend on the tape**: it is read in the picture that sees
the basis of the location, which draws no fresh bit. -/
theorem dagWith_res_tape (F : C.L → Fault) (ω ω' : C.L → Bool) (j : C.L)
    (x : C.Link → Bool × Bool) : (C.dagWith F ω).res j x = (C.dagWith F ω').res j x := by
  obtain ⟨pre, op, rest, hs⟩ := C.exists_split j
  change ite _ _ _ = ite _ _ _
  rw [locSt_eq hs, locSt_eq hs, locSt_eq hs, locSt_eq hs]
  cases C.basis j <;> cases op <;> simp [step]

/-- **A `CNOT` or a wait draws no fresh bit**: the values it puts on its output links do not depend
on the tape. -/
theorem dagWith_act_tape (F : C.L → Fault) (ω ω' : C.L → Bool) {j : C.L} {op : Op C.Q}
    (hj : (j, op) ∈ C.prog) (hp : ∀ q, op ≠ .prep q) (hm : ∀ q, op ≠ .meas q)
    (x : C.Link → Bool × Bool) (k : C.Link) :
    (C.dagWith F ω).act j x k = (C.dagWith F ω').act j x k := by
  obtain ⟨pre, op', rest, hs⟩ := C.exists_split j
  have hop : op' = op := op_eq_of_split hs hj
  subst hop
  change (_, _) = (_, _)
  rw [locSt_eq hs, locSt_eq hs, locSt_eq hs, locSt_eq hs]
  cases op' with
  | prep q => exact absurd rfl (hp q)
  | meas q => exact absurd rfl (hm q)
  | cnot a c h => simp [step]
  | wait q => simp [step]

/-- **The output of a preparation**: the bit `ω j` in the picture that does not see its basis, `0`
in the other one, plus its fault, whatever the values on its input links. -/
theorem dagWith_act_prep (F : C.L → Fault) (ω : C.L → Bool) {j : C.L} {q : C.Q}
    (hj : (j, Op.prep q) ∈ C.prog) (x : C.Link → Bool × Bool) {k : C.Link} (hk : k.val.1 = j) :
    (C.dagWith F ω).act j x k =
      ((C.basis j && ω j) + (F j).1.1.1, (!C.basis j && ω j) + (F j).2.1.1) := by
  obtain ⟨pre, op', rest, hs⟩ := C.exists_split j
  have hop : op' = .prep q := op_eq_of_split hs hj
  subst hop
  have hq : k.val.2 = q := by
    obtain ⟨x', hx', h1, h2⟩ := exists_mem_of_isLink k.property
    obtain ⟨j', op⟩ := x'
    simp only at h1 h2
    rw [hk] at h1
    subst h1
    rw [← op_eq_of_split hs hx'] at h2
    simpa [Op.supp] using h2
  change ((C.locSt _ _ ω j _).v k.val.2, (C.locSt _ _ ω j _).v k.val.2) = _
  rw [locSt_eq hs, locSt_eq hs, hq]
  cases C.basis j <;> simp [step] <;> rfl

end Circuit

end CSSTower
