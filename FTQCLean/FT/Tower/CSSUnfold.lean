/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BornBridge
import FTQCLean.FT.Tower.CSSLine

/-!
# Unfolding the lifetimes of the qubits of a CSS program

A CSS program (`CSSTower.Op`, `CSSTower.run`) may prepare the same qubit several times: every
preparation starts a new lifetime of the qubit. This file renames every qubit `q` by the pair
`(q, l)`, `l` the label of its most recent preparation (`none` before the first one), so that
every lifetime has its own name (`CSSTower.unfoldL`). The renaming changes neither the labels,
nor the bases, nor the record of a run.

It then shows when locations may be moved to the front of a program. Gottesman
(`arXiv:1310.2984v3`, Sections 6–7) prepares the ancilla pairs of the teleported gates by
separate circuits (the unencoding towers) whose outputs enter the computation; in a single
program on reused qubits these preparations sit in the middle. After the unfolding, a set `D` of
measurement-free locations that act only on lifetimes started by locations of `D`, untouched by
other locations before (`CSSTower.FreshOK`), commutes with every earlier location: the run of
the program is the run of the other locations from the point reached by the locations of `D`
alone (`CSSTower.run_unfoldL_hoist`).

## Main statements

* `CSSTower.unfoldL`, `CSSTower.run_unfoldL_r`, `CSSTower.Circuit.record_unfold`: the unfolding
  and the preservation of the record, for every fault pattern, tape and initial state.
* `CSSTower.nodup_unfoldL`, `CSSTower.prepFirst_unfoldL`: distinct labels and preparation before
  use are preserved.
* `CSSTower.run_hoist`: locations of `D` that commute with the earlier locations outside `D`
  (`CSSTower.HoistOK`) may be run first.
* `CSSTower.hoistOK_unfoldL`, `CSSTower.run_unfoldL_hoist`, `CSSTower.run_r_eq_filter`: after
  the unfolding, a set `D` of locations satisfying `CSSTower.FreshOK` may be run first; the record
  of the program is the record of the other locations run from the point reached by `D`.
* `CSSTower.freshOK_prep_append`, `CSSTower.freshOK_append_of_forall`,
  `CSSTower.freshOK_flatMap_of_forall`: `FreshOK` for preparations followed by locations on the
  prepared qubits, and for concatenations.
* `CSSTower.unfoldFrom_map_prep`, `CSSTower.unfoldFrom_of_noPrep`,
  `CSSTower.filter_unfoldFrom_flatMap`: computing the unfolding and its kept locations piece by
  piece.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 6–7.
-/

open Finset CSSLine

namespace CSSTower

/-! ### Renaming the qubits of a location -/

namespace Op

variable {Q L : Type}

/-- The location `op` acting on the qubits `(q, g q)`. -/
def tagged (g : Q → Option L) : Op Q → Op (Q × Option L)
  | prep q => prep (q, g q)
  | cnot a b h => cnot (a, g a) (b, g b) fun e => h (congrArg Prod.fst e)
  | meas q => meas (q, g q)
  | wait q => wait (q, g q)

theorem supp_tagged (g : Q → Option L) (op : Op Q) :
    (op.tagged g).supp = op.supp.map fun q => (q, g q) := by
  cases op <;> rfl

theorem noMeas_tagged {g : Q → Option L} {op : Op Q} : NoMeas (op.tagged g) ↔ NoMeas op := by
  cases op <;> exact Iff.rfl

end Op

/-! ### The unfolding -/

section Unfold

variable {Q L : Type} [DecidableEq Q]

/-- The labels of the current lifetimes after the location `op` labelled `l`: a preparation of
`q` starts the lifetime `l` of `q`. -/
def nextCur (cur : Q → Option L) (l : L) : Op Q → Q → Option L
  | .prep q => Function.update cur q (some l)
  | _ => cur

/-- The program `P` with every qubit `q` renamed by `(q, l)`, `l` the label of its most recent
preparation, the current lifetimes before `P` being `cur`. -/
def unfoldFrom (cur : Q → Option L) : List (L × Op Q) → List (L × Op (Q × Option L))
  | [] => []
  | x :: P => (x.1, x.2.tagged (nextCur cur x.1 x.2)) :: unfoldFrom (nextCur cur x.1 x.2) P

/-- The current lifetimes after the program `P`. -/
def curAfter (cur : Q → Option L) (P : List (L × Op Q)) : Q → Option L :=
  P.foldl (fun c x => nextCur c x.1 x.2) cur

/-- **The unfolding of a program**: every qubit `q` is renamed by `(q, l)`, `l` the label of its
most recent preparation (`none` before the first one). -/
def unfoldL (P : List (L × Op Q)) : List (L × Op (Q × Option L)) :=
  unfoldFrom (fun _ => none) P

@[simp]
theorem unfoldFrom_nil (cur : Q → Option L) : unfoldFrom cur ([] : List (L × Op Q)) = [] := rfl

@[simp]
theorem unfoldFrom_cons (cur : Q → Option L) (x : L × Op Q) (P : List (L × Op Q)) :
    unfoldFrom cur (x :: P) =
      (x.1, x.2.tagged (nextCur cur x.1 x.2)) :: unfoldFrom (nextCur cur x.1 x.2) P := rfl

theorem unfoldFrom_append (cur : Q → Option L) (A B : List (L × Op Q)) :
    unfoldFrom cur (A ++ B) = unfoldFrom cur A ++ unfoldFrom (curAfter cur A) B := by
  induction A generalizing cur with
  | nil => rfl
  | cons x A ih => simp [ih, curAfter]

theorem map_fst_unfoldFrom (cur : Q → Option L) (P : List (L × Op Q)) :
    (unfoldFrom cur P).map Prod.fst = P.map Prod.fst := by
  induction P generalizing cur with
  | nil => rfl
  | cons x P ih => simp [ih]

theorem map_fst_unfoldL (P : List (L × Op Q)) : (unfoldL P).map Prod.fst = P.map Prod.fst :=
  map_fst_unfoldFrom _ P

theorem nodup_unfoldL {P : List (L × Op Q)} (h : (P.map Prod.fst).Nodup) :
    ((unfoldL P).map Prod.fst).Nodup := by
  rwa [map_fst_unfoldL]

/-- **The locations of the unfolding**: every location of the unfolding of `P` is a location
of `P`, with the same label, on renamed qubits. -/
theorem mem_unfoldFrom {cur : Q → Option L} {P : List (L × Op Q)}
    {y : L × Op (Q × Option L)} (hy : y ∈ unfoldFrom cur P) :
    ∃ x ∈ P, ∃ g : Q → Option L, y = (x.1, x.2.tagged g) := by
  induction P generalizing cur with
  | nil => simp at hy
  | cons x P ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, _, rfl⟩
    · obtain ⟨x', hx', g, rfl⟩ := ih hy
      exact ⟨x', List.mem_cons_of_mem _ hx', g, rfl⟩

theorem mem_unfoldL {P : List (L × Op Q)} {y : L × Op (Q × Option L)} (hy : y ∈ unfoldL P) :
    ∃ x ∈ P, ∃ g : Q → Option L, y = (x.1, x.2.tagged g) :=
  mem_unfoldFrom hy

omit [DecidableEq Q] in
/-- A location reads the current lifetimes of its own qubits only. -/
theorem Op.tagged_congr {op : Op Q} {g g' : Q → Option L} (h : ∀ q ∈ op.supp, g q = g' q) :
    op.tagged g = op.tagged g' := by
  cases op <;> simp_all [Op.tagged, Op.supp]

/-- **A program without preparations** keeps the current lifetimes. -/
theorem unfoldFrom_of_noPrep {S : List (L × Op Q)} (h : ∀ x ∈ S, ∀ q, x.2 ≠ .prep q)
    (cur : Q → Option L) :
    unfoldFrom cur S = S.map (fun x => (x.1, x.2.tagged cur)) ∧ curAfter cur S = cur := by
  induction S with
  | nil => exact ⟨rfl, rfl⟩
  | cons x S ih =>
    have hx : nextCur cur x.1 x.2 = cur := by
      obtain ⟨l, op⟩ := x
      cases op with
      | prep q => exact absurd rfl (h _ List.mem_cons_self q)
      | _ => rfl
    obtain ⟨ih1, ih2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨?_, ?_⟩
    · rw [unfoldFrom_cons, hx, ih1, List.map_cons]
    · simp only [curAfter, List.foldl_cons] at ih2 ⊢
      rw [hx, ih2]

/-- A qubit not prepared by a program keeps its current lifetime. -/
theorem curAfter_of_notMem {P : List (L × Op Q)} {q : Q} (h : ∀ x ∈ P, x.2 ≠ .prep q)
    (cur : Q → Option L) : curAfter cur P q = cur q := by
  induction P generalizing cur with
  | nil => rfl
  | cons x P ih =>
    simp only [curAfter, List.foldl_cons] at ih ⊢
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q' =>
      have hq : q ≠ q' := fun e => h _ List.mem_cons_self (e ▸ rfl)
      simp [nextCur, Function.update_of_ne hq]
    | _ => rfl

/-- **The unfolding of preparations**: the preparation of `e a` labelled `lab a` starts the
lifetime `(e a, lab a)`. -/
theorem unfoldFrom_map_prep {α : Type} (lab : α → L) (e : α → Q) (l : List α)
    (cur : Q → Option L) :
    unfoldFrom cur (l.map fun a => (lab a, Op.prep (e a))) =
      l.map fun a => (lab a, Op.prep (e a, some (lab a))) := by
  induction l generalizing cur with
  | nil => rfl
  | cons a l ih => simp [ih, nextCur, Op.tagged]

/-- After the preparations of the distinct qubits `e a`, `a ∈ l`, the current lifetime of `e a`
is `lab a`. -/
theorem curAfter_map_prep {α : Type} (lab : α → L) {e : α → Q} (he : Function.Injective e)
    {l : List α} (hl : l.Nodup) (cur : Q → Option L) {a : α} (ha : a ∈ l) :
    curAfter cur (l.map fun a => (lab a, Op.prep (e a))) (e a) = some (lab a) := by
  induction l generalizing cur with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, curAfter, List.foldl_cons] at ih ⊢
    rcases List.mem_cons.1 ha with rfl | ha
    · have h := curAfter_of_notMem (P := l.map fun a => (lab a, Op.prep (e a))) (q := e a)
        (fun x hx he' => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
          simp only [Op.prep.injEq] at he'
          exact hl.1 (he he' ▸ hc)) (nextCur cur (lab a) (Op.prep (e a)))
      simp only [curAfter] at h
      rw [h]
      simp [nextCur]
    · exact ih hl.2 _ ha

/-! #### Deleting the locations of a set of labels -/

theorem filter_unfoldFrom_eq_nil (p : L → Bool) {P : List (L × Op Q)}
    (h : ∀ x ∈ P, p x.1 = false) (cur : Q → Option L) :
    (unfoldFrom cur P).filter (fun x => p x.1) = [] := by
  refine List.filter_eq_nil_iff.2 fun y hy => ?_
  obtain ⟨x, hx, g, rfl⟩ := mem_unfoldFrom hy
  simp [h x hx]

theorem filter_unfoldFrom_eq_self (p : L → Bool) {P : List (L × Op Q)}
    (h : ∀ x ∈ P, p x.1 = true) (cur : Q → Option L) :
    (unfoldFrom cur P).filter (fun x => p x.1) = unfoldFrom cur P := by
  refine List.filter_eq_self.2 fun y hy => ?_
  obtain ⟨x, hx, g, rfl⟩ := mem_unfoldFrom hy
  exact h x hx

theorem filter_unfoldFrom_append (p : L → Bool) (A B : List (L × Op Q)) (cur : Q → Option L) :
    (unfoldFrom cur (A ++ B)).filter (fun x => p x.1) =
      (unfoldFrom cur A).filter (fun x => p x.1) ++
        (unfoldFrom (curAfter cur A) B).filter (fun x => p x.1) := by
  rw [unfoldFrom_append, List.filter_append]

/-- **The kept locations of a flattened family**, when those of every member do not depend on
the current lifetimes before it. -/
theorem filter_unfoldFrom_flatMap {α : Type} (p : L → Bool) (f : α → List (L × Op Q))
    (g : α → List (L × Op (Q × Option L)))
    (h : ∀ a cur, (unfoldFrom cur (f a)).filter (fun x => p x.1) = g a) (l : List α)
    (cur : Q → Option L) :
    (unfoldFrom cur (l.flatMap f)).filter (fun x => p x.1) = l.flatMap g := by
  induction l generalizing cur with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, filter_unfoldFrom_append, h, ih, List.flatMap_cons]

/-! ### The run of the unfolding -/

/-- The state `s'` of the unfolded program reads as the state `s` of the program through the
current lifetimes `cur`. -/
def URel (cur : Q → Option L) (s' : PSt (Q × Option L) L) (s : PSt Q L) : Prop :=
  s'.r = s.r ∧ ∀ q, s'.v (q, cur q) = s.v q

variable [DecidableEq L]

theorem uRel_step {cur : Q → Option L} {s' : PSt (Q × Option L) L} {s : PSt Q L}
    (h : URel cur s' s) (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) :
    URel (nextCur cur l op) (step b l (op.tagged (nextCur cur l op)) f w s')
      (step b l op f w s) := by
  obtain ⟨hr, hv⟩ := h
  cases op with
  | prep q =>
    refine ⟨hr, fun q' => ?_⟩
    by_cases hq : q' = q
    · subst hq
      simp [step, nextCur, Op.tagged]
    · simp [step, nextCur, Op.tagged, hq, hv]
  | cnot a c hac =>
    refine ⟨by cases b <;> simp [step, nextCur, Op.tagged, hr], fun q' => ?_⟩
    cases b <;>
    · simp only [step, nextCur, Op.tagged, Bool.false_eq_true, ↓reduceIte, Function.update_apply,
        Prod.mk.injEq, hv]
      split_ifs <;> simp_all
  | meas q =>
    cases b
    · refine ⟨?_, fun q' => ?_⟩
      · simp [step, nextCur, Op.tagged, hr, hv]
      · simp only [step, nextCur, Op.tagged, Bool.false_eq_true, ↓reduceIte,
          Function.update_apply, Prod.mk.injEq, hv]
        split_ifs <;> simp_all
    · refine ⟨by simp [step, nextCur, Op.tagged, hr], fun q' => ?_⟩
      simp only [step, nextCur, Op.tagged, ↓reduceIte, Function.update_apply, Prod.mk.injEq, hv]
      split_ifs <;> simp_all
  | wait q =>
    refine ⟨hr, fun q' => ?_⟩
    simp only [step, nextCur, Op.tagged, Function.update_apply, Prod.mk.injEq, hv]
    split_ifs <;> simp_all

theorem uRel_run (β : L → Bool) (F : L → PF) (ω : L → Bool) (P : List (L × Op Q))
    {cur : Q → Option L} {s' : PSt (Q × Option L) L} {s : PSt Q L} (h : URel cur s' s) :
    URel (curAfter cur P) (run β (unfoldFrom cur P) F ω s') (run β P F ω s) := by
  induction P generalizing cur s' s with
  | nil => exact h
  | cons x P ih => exact ih (uRel_step h _ _ _ _ _)

/-- The state of the unfolded program in which every lifetime of `q` carries the bit of `q`. -/
def liftSt (s : PSt Q L) : PSt (Q × Option L) L :=
  ⟨fun n => s.v n.1, s.r⟩

omit [DecidableEq Q] [DecidableEq L] in
@[simp]
theorem liftSt_zero : liftSt (0 : PSt Q L) = 0 := rfl

omit [DecidableEq Q] [DecidableEq L] in
theorem uRel_liftSt (cur : Q → Option L) (s : PSt Q L) : URel cur (liftSt s) s :=
  ⟨rfl, fun _ => rfl⟩

/-- **The unfolding preserves the record** of a run, for every basis, fault pattern, tape and
initial state. -/
theorem run_unfoldL_r (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L → Bool)
    (s : PSt Q L) : (run β (unfoldL P) F ω (liftSt s)).r = (run β P F ω s).r :=
  (uRel_run β F ω P (uRel_liftSt _ s)).1

/-- **The unfolding preserves the bits of the qubits**: the bit of `q` after the program is the
bit of its last lifetime. -/
theorem run_unfoldL_v (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L → Bool)
    (s : PSt Q L) (q : Q) :
    (run β (unfoldL P) F ω (liftSt s)).v (q, curAfter (fun _ => none) P q) =
      (run β P F ω s).v q :=
  (uRel_run β F ω P (uRel_liftSt _ s)).2 q

/-! ### Preparation before use -/

omit [DecidableEq L] in
theorem prepFirst_unfoldFrom {S : Set Q} {P : List (L × Op Q)} (hP : PrepFirst S P)
    {cur : Q → Option L} {S' : Set (Q × Option L)} (hS : ∀ q ∈ S, (q, cur q) ∈ S') :
    PrepFirst S' (unfoldFrom cur P) := by
  induction P generalizing S cur S' with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q =>
      refine ih hP fun q' hq' => ?_
      by_cases h : q' = q
      · subst h
        simp [nextCur]
      · simp only [nextCur, Function.update_of_ne h]
        exact Set.mem_insert_of_mem _ (hS q' (Set.mem_of_mem_insert_of_ne hq' h))
    | cnot a b h => exact ⟨hS a hP.1, hS b hP.2.1, ih hP.2.2 hS⟩
    | meas q => exact ⟨hS q hP.1, ih hP.2 hS⟩
    | wait q => exact ih hP hS

omit [DecidableEq L] in
/-- **The unfolding preserves preparation before use.** -/
theorem prepFirst_unfoldL {P : List (L × Op Q)} (hP : PrepFirst (∅ : Set Q) P) :
    PrepFirst (∅ : Set (Q × Option L)) (unfoldL P) :=
  prepFirst_unfoldFrom hP fun _ h => h.elim

end Unfold

/-! ### The unfolded circuit -/

namespace Circuit

variable {Out : Type}

/-- **The unfolded circuit**: the circuit `C` on the lifetimes of its qubits
(`CSSTower.unfoldL`), with the same labels, bases and readout. -/
def unfold (C : Circuit Out) : Circuit Out where
  Q := C.Q × Option C.L
  L := C.L
  prog := unfoldL C.prog
  nodup := nodup_unfoldL C.nodup
  complete l := by
    rw [map_fst_unfoldL]
    exact C.complete l
  basis := C.basis
  readout := C.readout

/-- **The unfolded circuit has the record of the circuit**, for every fault pattern and tape. -/
theorem record_unfold (C : Circuit Out) (F : C.L → Fault) (ω : C.L → Bool) :
    C.unfold.record F ω = C.record F ω := by
  funext l
  exact if_congr Iff.rfl
    (congrFun (run_unfoldL_r (fun l => !C.basis l) C.prog (fun l => (F l).2) ω 0) l)
    (congrFun (run_unfoldL_r C.basis C.prog (fun l => (F l).1) ω 0) l)

/-- The unfolded circuit has the outcome of the circuit. -/
theorem outcome_unfold (C : Circuit Out) (F : C.L → Fault) (ω : C.L → Bool) :
    C.unfold.outcome F ω = C.outcome F ω := by
  simp only [outcome, record_unfold]
  rfl

end Circuit

/-! ### Moving locations to the front -/

section Hoist

variable {R L : Type} [DecidableEq R] [DecidableEq L]

/-- A location reads the bits of its own qubits only. -/
theorem step_v_local (b : Bool) (l : L) (op : Op R) (f : PF) (w : Bool) {s t : PSt R L}
    (hv : ∀ q ∈ op.supp, s.v q = t.v q) :
    ∀ z ∈ op.supp, (step b l op f w s).v z = (step b l op f w t).v z := by
  cases op <;> cases b <;> simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hv ⊢ <;> simp [step, Function.update_apply, hv]

/-- A location writes its record from the bits of its own qubits only. -/
theorem step_r_local (b : Bool) (l : L) (op : Op R) (f : PF) (w : Bool) {s t : PSt R L}
    (hv : ∀ q ∈ op.supp, s.v q = t.v q) (hr : s.r = t.r) :
    (step b l op f w s).r = (step b l op f w t).r := by
  cases op <;> cases b <;> simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hv <;> simp [step, hv, hr]

/-- **Two locations on disjoint qubits commute** when the first one is not a measurement (so
that it writes no record). -/
theorem step_comm_of_noMeas (b b' : Bool) (l l' : L) {op op' : Op R} (h : NoMeas op)
    (hd : op.supp.Disjoint op'.supp) (f f' : PF) (w w' : Bool) (s : PSt R L) :
    step b l op f w (step b' l' op' f' w' s) = step b' l' op' f' w' (step b l op f w s) := by
  have hA : ∀ q ∈ op.supp, (step b' l' op' f' w' s).v q = s.v q := fun q hq =>
    step_v_of_notMem (List.disjoint_left.1 hd hq)
  have hA' : ∀ q ∈ op'.supp, (step b l op f w s).v q = s.v q := fun q hq =>
    step_v_of_notMem (List.disjoint_right.1 hd hq)
  ext z
  · by_cases hz : z ∈ op.supp
    · rw [step_v_local b l op f w hA z hz,
        step_v_of_notMem (List.disjoint_left.1 hd hz)]
    · rw [step_v_of_notMem hz]
      by_cases hz' : z ∈ op'.supp
      · rw [step_v_local b' l' op' f' w' hA' z hz']
      · rw [step_v_of_notMem hz', step_v_of_notMem hz',
          step_v_of_notMem hz]
  · rw [step_r_of_noMeas b l h, step_r_local b' l' op' f' w' hA' (step_r_of_noMeas b l h f w s)]

/-- **The locations of `D` commute with the earlier locations outside `D`**: they are not
measurements, and every location outside `D` is on qubits disjoint from those of every later
location of `D`. -/
def HoistOK (D : L → Bool) : List (L × Op R) → Prop
  | [] => True
  | x :: U => (D x.1 = true → NoMeas x.2) ∧
      (D x.1 = false → ∀ y ∈ U, D y.1 = true → x.2.supp.Disjoint y.2.supp) ∧ HoistOK D U

omit [DecidableEq R] [DecidableEq L] in
/-- The locations of `D` in a `HoistOK` program are not measurements. -/
theorem noMeas_of_hoistOK {D : L → Bool} {U : List (L × Op R)} (h : HoistOK D U)
    {y : L × Op R} (hy : y ∈ U) (hD : D y.1 = true) : NoMeas y.2 := by
  induction U with
  | nil => simp at hy
  | cons x U ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1 hD
    · exact ih h.2.2 hy

theorem run_step_comm (β : L → Bool) (F : L → PF) (ω : L → Bool) {x : L × Op R}
    {U : List (L × Op R)} (h : ∀ y ∈ U, NoMeas y.2 ∧ y.2.supp.Disjoint x.2.supp)
    (s : PSt R L) :
    run β U F ω (step (β x.1) x.1 x.2 (F x.1) (ω x.1) s) =
      step (β x.1) x.1 x.2 (F x.1) (ω x.1) (run β U F ω s) := by
  induction U generalizing s with
  | nil => rfl
  | cons y U ih =>
    obtain ⟨hm, hd⟩ := h y List.mem_cons_self
    rw [run_cons, run_cons, step_comm_of_noMeas _ _ _ _ hm hd,
      ih fun z hz => h z (List.mem_cons_of_mem _ hz)]

/-- **Moving the locations of `D` to the front**: under `HoistOK D U`, the run of `U` is the run
of the locations outside `D` from the point reached by the locations of `D` alone. -/
theorem run_hoist (D : L → Bool) (β : L → Bool) (F : L → PF) (ω : L → Bool) :
    ∀ {U : List (L × Op R)}, HoistOK D U → ∀ s : PSt R L,
      run β U F ω s =
        run β (U.filter fun x => !D x.1) F ω (run β (U.filter fun x => D x.1) F ω s)
  | [], _, _ => rfl
  | x :: U, ⟨h1, h2, h3⟩, s => by
    cases hx : D x.1
    · have hc : ∀ y ∈ U.filter fun x => D x.1, NoMeas y.2 ∧ y.2.supp.Disjoint x.2.supp := by
        intro y hy
        have hy' := List.mem_filter.1 hy
        have hD : D y.1 = true := by simpa using hy'.2
        refine ⟨?_, (h2 hx y hy'.1 hD).symm⟩
        exact noMeas_of_hoistOK h3 hy'.1 hD
      rw [run_cons, run_hoist D β F ω h3, List.filter_cons, List.filter_cons]
      simp only [hx, Bool.not_false, ↓reduceIte, Bool.false_eq_true, run_cons]
      rw [run_step_comm β F ω hc]
    · rw [run_cons, run_hoist D β F ω h3, List.filter_cons, List.filter_cons]
      simp [hx]

/-! ### Locations on fresh lifetimes -/

/-- The fresh qubits after the location `op` labelled `l`: a preparation in `D` makes its qubit
fresh, a location outside `D` makes its qubits stale, the other locations of `D` change
nothing. -/
def nextFresh (D : L → Bool) (fr : R → Bool) (l : L) (op : Op R) : R → Bool :=
  if D l then
    match op with
    | .prep q => Function.update fr q true
    | _ => fr
  else fun q => fr q && !decide (q ∈ op.supp)

/-- **The locations of `D` act on fresh qubits**: from the fresh qubits `fr`, every location of
`D` in `P` is not a measurement and acts on qubits whose current lifetime was started by a
preparation of `D` with no location outside `D` on them since (or, initially, on qubits of
`fr`). -/
def FreshOK (D : L → Bool) (fr : R → Bool) : List (L × Op R) → Prop
  | [] => True
  | x :: P =>
    (D x.1 = true → NoMeas x.2 ∧ ∀ q ∈ x.2.supp, nextFresh D fr x.1 x.2 q = true) ∧
      FreshOK D (nextFresh D fr x.1 x.2) P

/-- The fresh qubits after a program. -/
def freshAfter (D : L → Bool) (fr : R → Bool) (P : List (L × Op R)) : R → Bool :=
  P.foldl (fun f x => nextFresh D f x.1 x.2) fr

omit [DecidableEq L] in
theorem freshOK_append (D : L → Bool) (fr : R → Bool) (A B : List (L × Op R)) :
    FreshOK D fr (A ++ B) ↔ FreshOK D fr A ∧ FreshOK D (freshAfter D fr A) B := by
  induction A generalizing fr with
  | nil => simp [FreshOK, freshAfter]
  | cons x A ih => simp only [List.cons_append, FreshOK, ih, freshAfter, List.foldl_cons, and_assoc]

omit [DecidableEq L] in
theorem nextFresh_mono (D : L → Bool) {fr fr' : R → Bool}
    (h : ∀ q, fr q = true → fr' q = true)
    (l : L) (op : Op R) (q : R) (hq : nextFresh D fr l op q = true) :
    nextFresh D fr' l op q = true := by
  unfold nextFresh at hq ⊢
  split_ifs at hq ⊢
  · cases op with
    | prep p =>
      by_cases hqp : q = p
      · subst hqp
        simp
      · simp only [Function.update_of_ne hqp] at hq ⊢
        exact h q hq
    | _ => exact h q hq
  · simp only [Bool.and_eq_true] at hq ⊢
    exact ⟨h q hq.1, hq.2⟩

omit [DecidableEq L] in
/-- More fresh qubits make `FreshOK` easier. -/
theorem freshOK_mono (D : L → Bool) {P : List (L × Op R)} :
    ∀ {fr fr' : R → Bool}, (∀ q, fr q = true → fr' q = true) → FreshOK D fr P →
      FreshOK D fr' P := by
  induction P with
  | nil => intros; trivial
  | cons x P ih =>
    intro fr fr' h hP
    refine ⟨fun hD => ⟨(hP.1 hD).1, fun q hq => nextFresh_mono D h _ _ q ((hP.1 hD).2 q hq)⟩,
      ih (nextFresh_mono D h x.1 x.2) hP.2⟩

omit [DecidableEq L] in
/-- A program without locations of `D` satisfies `FreshOK`. -/
theorem freshOK_of_forall (D : L → Bool) (fr : R → Bool) {P : List (L × Op R)}
    (h : ∀ x ∈ P, D x.1 = false) : FreshOK D fr P := by
  induction P generalizing fr with
  | nil => trivial
  | cons x P ih =>
    refine ⟨fun hD => by simp [h x List.mem_cons_self] at hD, ih _ fun y hy => ?_⟩
    exact h y (List.mem_cons_of_mem _ hy)

omit [DecidableEq L] in
/-- **`FreshOK` from every initial fresh set** (`FreshAll`) holds for a concatenation. -/
theorem freshOK_append_of_forall (D : L → Bool) {A B : List (L × Op R)}
    (hA : ∀ fr, FreshOK D fr A) (hB : ∀ fr, FreshOK D fr B) (fr : R → Bool) :
    FreshOK D fr (A ++ B) :=
  (freshOK_append D fr A B).2 ⟨hA fr, hB _⟩

omit [DecidableEq L] in
theorem freshOK_flatMap_of_forall (D : L → Bool) {α : Type} {l : List α}
    {f : α → List (L × Op R)} (h : ∀ a ∈ l, ∀ fr, FreshOK D fr (f a)) (fr : R → Bool) :
    FreshOK D fr (l.flatMap f) := by
  induction l generalizing fr with
  | nil => trivial
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact freshOK_append_of_forall D (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) fr

omit [DecidableEq L] in
/-- `FreshOK` with no fresh qubit initially gives `FreshOK` from every initial fresh set. -/
theorem freshOK_of_freshOK_false (D : L → Bool) {P : List (L × Op R)}
    (h : FreshOK D (fun _ => false) P) (fr : R → Bool) : FreshOK D fr P :=
  freshOK_mono D (fun _ h => by simp at h) h

omit [DecidableEq L] in
theorem freshAfter_of_prep (D : L → Bool) {A : List (L × Op R)}
    (hA : ∀ x ∈ A, D x.1 = true ∧ ∃ q, x.2 = .prep q) (fr : R → Bool) {q : R}
    (hq : fr q = true ∨ ∃ y ∈ A, y.2 = .prep q) : freshAfter D fr A q = true := by
  induction A generalizing fr with
  | nil =>
    rcases hq with hq | ⟨y, hy, -⟩
    · exact hq
    · simp at hy
  | cons x A ih =>
    obtain ⟨hD, q', hq'⟩ := hA x List.mem_cons_self
    obtain ⟨l, op⟩ := x
    simp only at hD hq'
    subst hq'
    simp only [freshAfter, List.foldl_cons] at ih ⊢
    refine ih (fun y hy => hA y (List.mem_cons_of_mem _ hy)) _ ?_
    simp only [nextFresh, hD, ↓reduceIte]
    rcases hq with hq | ⟨y, hy, hyq⟩
    · refine Or.inl ?_
      by_cases h : q = q'
      · subst h
        simp
      · simp [Function.update_of_ne h, hq]
    · rcases List.mem_cons.1 hy with rfl | hy
      · simp only [Op.prep.injEq] at hyq
        subst hyq
        exact Or.inl (by simp)
      · exact Or.inr ⟨y, hy, hyq⟩

omit [DecidableEq L] in
theorem nextFresh_of_noPrep (D : L → Bool) (fr : R → Bool) {l : L} {op : Op R}
    (hD : D l = true) (h : ∀ q, op ≠ .prep q) : nextFresh D fr l op = fr := by
  cases op with
  | prep q => exact absurd rfl (h q)
  | _ => simp [nextFresh, hD]

omit [DecidableEq L] in
/-- **Preparations followed by locations on the prepared qubits**, all in `D` and none a
measurement, satisfy `FreshOK` from every initial fresh set. -/
theorem freshOK_prep_append (D : L → Bool) {A B : List (L × Op R)}
    (hA : ∀ x ∈ A, D x.1 = true ∧ ∃ q, x.2 = .prep q)
    (hB : ∀ x ∈ B, D x.1 = true ∧ NoMeas x.2 ∧ (∀ q, x.2 ≠ .prep q) ∧
      ∀ q ∈ x.2.supp, ∃ y ∈ A, y.2 = .prep q) (fr : R → Bool) :
    FreshOK D fr (A ++ B) := by
  refine (freshOK_append D fr A B).2 ⟨?_, ?_⟩
  · clear hB
    induction A generalizing fr with
    | nil => trivial
    | cons x A ih =>
      obtain ⟨hD, q, hq⟩ := hA x List.mem_cons_self
      refine ⟨fun _ => ⟨by rw [hq]; trivial, fun q' hq' => ?_⟩,
        ih (fun y hy => hA y (List.mem_cons_of_mem _ hy)) _⟩
      obtain ⟨l, op⟩ := x
      simp only at hq hD hq' ⊢
      subst hq
      simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      simp [nextFresh, hD]
  · have hfr : ∀ q, (∃ y ∈ A, y.2 = .prep q) → freshAfter D fr A q = true :=
      fun q hq => freshAfter_of_prep D hA fr (Or.inr hq)
    generalize freshAfter D fr A = fr' at hfr
    induction B generalizing fr' with
    | nil => trivial
    | cons x B ih =>
      obtain ⟨hD, hm, hp, hs⟩ := hB x List.mem_cons_self
      rw [FreshOK, nextFresh_of_noPrep D fr' hD hp]
      exact ⟨fun _ => ⟨hm, fun q hq => hfr q (hs q hq)⟩,
        ih (fun y hy => hB y (List.mem_cons_of_mem _ hy)) fr' hfr⟩

end Hoist

/-! ### Moving fresh locations to the front of the unfolding -/

section UnfoldHoist

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (D : L → Bool)

omit [DecidableEq L] in
/-- **The lifetimes on which a location of `D` acts**: in the unfolding of `P` from the
current lifetimes `cur` and the fresh qubits `fr`, a location of `D` acts on lifetimes started
in `P`, or on the current lifetime of a fresh qubit. -/
theorem name_unfoldFrom {P : List (L × Op Q)} {cur : Q → Option L} {fr : Q → Bool}
    (hP : FreshOK D fr P) {y : L × Op (Q × Option L)} (hy : y ∈ unfoldFrom cur P)
    (hD : D y.1 = true) {n : Q × Option L} (hn : n ∈ y.2.supp) :
    (∃ l ∈ P.map Prod.fst, n.2 = some l) ∨ (fr n.1 = true ∧ n.2 = cur n.1) := by
  induction P generalizing cur fr with
  | nil => simp at hy
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [Op.supp_tagged, List.mem_map] at hn
      obtain ⟨q, hq, rfl⟩ := hn
      obtain ⟨-, hfr⟩ := hP.1 hD
      have hq' := hfr q hq
      simp only at hD
      cases op with
      | prep q' =>
        simp only [Op.supp, List.mem_singleton] at hq
        subst hq
        exact Or.inl ⟨l, List.mem_cons_self, by simp [nextCur]⟩
      | _ => exact Or.inr ⟨by simpa [nextFresh, hD] using hq', rfl⟩
    · rcases ih hP.2 hy with ⟨l', hl', he⟩ | ⟨hf, he⟩
      · exact Or.inl ⟨l', List.mem_cons_of_mem _ hl', he⟩
      · cases op with
        | prep q =>
          by_cases hq : n.1 = q
          · refine Or.inl ⟨l, List.mem_cons_self, ?_⟩
            rw [he, hq]
            simp [nextCur]
          · refine Or.inr ⟨?_, by simpa [nextCur, hq] using he⟩
            unfold nextFresh at hf
            split_ifs at hf <;> simp_all
        | _ =>
          refine Or.inr ⟨?_, by simpa [nextCur] using he⟩
          unfold nextFresh at hf
          split_ifs at hf <;> simp_all

omit [DecidableEq L] in
theorem hoistOK_unfoldFrom {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup)
    {cur : Q → Option L} (hcur : ∀ q l, cur q = some l → l ∉ P.map Prod.fst)
    {fr : Q → Bool}
    (hP : FreshOK D fr P) : HoistOK D (unfoldFrom cur P) := by
  induction P generalizing cur fr with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hcur' : ∀ q l', nextCur cur l op q = some l' → l' ∉ P.map Prod.fst := by
      intro q l' h
      cases op with
      | prep q' =>
        by_cases hq : q = q'
        · subst hq
          simp only [nextCur, Function.update_self, Option.some.injEq] at h
          exact h ▸ hnd.1
        · simp only [nextCur, Function.update_of_ne hq] at h
          exact fun hm => hcur q l' h (List.mem_cons_of_mem _ hm)
      | _ => exact fun hm => hcur q l' h (List.mem_cons_of_mem _ hm)
    refine ⟨fun hD => Op.noMeas_tagged.2 (hP.1 hD).1, fun hD y hy hDy => ?_,
      ih hnd.2 hcur' hP.2⟩
    rw [List.disjoint_left]
    intro n hnx hny
    simp only [Op.supp_tagged, List.mem_map] at hnx
    obtain ⟨q, hq, rfl⟩ := hnx
    rcases name_unfoldFrom D hP.2 hy hDy hny with ⟨l', hl', he⟩ | ⟨hf, -⟩
    · exact hcur' q l' he hl'
    · have hD' : D l = false := hD
      simp [nextFresh, hD', hq] at hf

omit [DecidableEq L] in
/-- **After the unfolding, the locations of `D` commute with the earlier locations outside `D`**
when `P` has distinct labels and `FreshOK D fr P` holds. -/
theorem hoistOK_unfoldL {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup) {fr : Q → Bool}
    (hP : FreshOK D fr P) : HoistOK D (unfoldL P) :=
  hoistOK_unfoldFrom D hnd (fun _ _ h => by simp at h) hP

/-- **Deleting fresh locations from the unfolding**: if the locations of `D` act on fresh
lifetimes (`FreshOK`), the run of the unfolding of `P` is the run of its locations outside `D`
from the point reached by its locations of `D` alone. -/
theorem run_unfoldL_hoist {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup) {fr : Q → Bool}
    (hP : FreshOK D fr P) (β : L → Bool) (F : L → PF) (ω : L → Bool)
    (s : PSt (Q × Option L) L) :
    run β (unfoldL P) F ω s = run β ((unfoldL P).filter fun x => !D x.1) F ω
      (run β ((unfoldL P).filter fun x => D x.1) F ω s) :=
  run_hoist D β F ω (hoistOK_unfoldL D hnd hP) s

omit [DecidableEq L] in
theorem noMeas_of_freshOK {P : List (L × Op Q)} {fr : Q → Bool} (hP : FreshOK D fr P)
    {x : L × Op Q} (hx : x ∈ P) (hD : D x.1 = true) : NoMeas x.2 := by
  induction P generalizing fr with
  | nil => simp at hx
  | cons y P ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (hP.1 hD).1
    · exact ih hP.2 hx

/-- The locations of `D` write no record. -/
theorem run_filter_r {P : List (L × Op Q)} {fr : Q → Bool} (hP : FreshOK D fr P)
    (β : L → Bool) (F : L → PF) (ω : L → Bool) (s : PSt (Q × Option L) L) :
    (run β ((unfoldL P).filter fun x => D x.1) F ω s).r = s.r := by
  refine run_r_of_noMeas β ((unfoldL P).filter fun x => D x.1) F ω (fun y hy q h => ?_) s
  obtain ⟨hy, hD⟩ := List.mem_filter.1 hy
  obtain ⟨x, hx, g, rfl⟩ := mem_unfoldL hy
  have hnm := Op.noMeas_tagged (g := g).2 (noMeas_of_freshOK D hP hx hD)
  change Op.tagged g x.2 = Op.meas q at h
  rw [h] at hnm
  exact hnm

/-- **The record of a program is the record of the unfolding with the fresh locations
deleted**, run from the point reached by them. -/
theorem run_r_eq_filter {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup) {fr : Q → Bool}
    (hP : FreshOK D fr P) (β : L → Bool) (F : L → PF) (ω : L → Bool) (s : PSt Q L) :
    (run β P F ω s).r = (run β ((unfoldL P).filter fun x => !D x.1) F ω
      (run β ((unfoldL P).filter fun x => D x.1) F ω (liftSt s))).r := by
  rw [← run_unfoldL_r, run_unfoldL_hoist D hnd hP]

end UnfoldHoist

end CSSTower
