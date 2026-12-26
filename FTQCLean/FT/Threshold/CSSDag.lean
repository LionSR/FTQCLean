/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.TapeAverage
import FTQCLean.FT.Threshold.PostSelectDag
import FTQCLean.FT.Tower.PauliLocality

/-!
# The CSS circuit at a fixed tape, on its wiring

At a fixed tape `ω` a CSS circuit of the shared model (`CSSTower.Circuit`) is deterministic. This
file writes it as a circuit on its wiring (`PSDag.Circuit` on `CSSTower.Circuit.wiring`), the form
in which the post-selected simulation of a whole circuit (`PSDag.PSFT`) is stated: the value on a
link is the pair of bits of its qubit in the two pictures right after the location it leaves, a
location acts on the values on its input links by one step of each picture, and its record is
the record of its picture. The readout reads the records of the measurements only.

The two noisy circuits agree: a realization of the circuit on the wiring, which lets a faulty
location put any values on its output links and produce any record, is a run of the CSS circuit
with faults at the same locations, and conversely. So each is a level reduction of the other with
the bad locations of a fault path being the fault path itself.

## Main definitions

* `CSSTower.Circuit.linkVal`: the value on a link in one picture.
* `CSSTower.Circuit.dagWith`: the circuit `C` with the faults `F` at the tape `ω` on its wiring;
  `CSSTower.Circuit.dagAt`: without faults.

## Main statements

* `CSSTower.Circuit.linkVal_spec`, `CSSTower.Circuit.run_r_eq`: **the run along the links**: the
  value on a link is the step of the location it leaves on the values on its input links, and so
  is the record of a location.
* `CSSTower.Circuit.outcome_dagWith`: the readout of the records of `dagWith F ω` is the outcome
  of `C` with the faults `F` and the tape `ω`.
* `CSSTower.Circuit.toAtTape`, `CSSTower.Circuit.ofAtTape`: level reductions in both directions
  between the noisy circuit on the wiring and the circuit at the tape `ω`
  (`CSSTower.Circuit.atTape`), with the identity on fault paths.
* `CSSTower.Circuit.toAverage`: averaged over the tape.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1 (the model of locations), Definition 14.2, Section 12.3; P. Aliferis,
D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5.
-/

open Finset

namespace CSSTower

/-- Whether a location is a measurement. -/
def Op.isMeas {Q : Type} : Op Q → Bool
  | .meas _ => true
  | _ => false

section Step

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- A location that is not a measurement keeps its record. -/
theorem step_r_of_isMeas_eq_false {b : Bool} {l : L} {op : Op Q} (h : op.isMeas = false)
    (f : PF) (w : Bool) (s : PSt Q L) : (step b l op f w s).r l = s.r l := by
  cases op <;> cases b <;> simp_all [step, Op.isMeas]

/-- **A location reads only the qubits of its support and its own record cell.** -/
theorem step_congr {b : Bool} {l : L} {op : Op Q} {s s' : PSt Q L}
    (hv : ∀ q ∈ op.supp, s.v q = s'.v q) (hr : s.r l = s'.r l) (f : PF) (w : Bool) :
    (∀ q ∈ op.supp, (step b l op f w s).v q = (step b l op f w s').v q) ∧
      (step b l op f w s).r l = (step b l op f w s').r l := by
  cases op with
  | prep q => cases b <;> simp_all [step, Op.supp]
  | cnot a c h =>
    have ha := hv a (by simp [Op.supp])
    have hc := hv c (by simp [Op.supp])
    cases b <;> simp_all [step, Op.supp, Function.update_apply]
  | meas q =>
    have hq := hv q (by simp [Op.supp])
    cases b <;> simp_all [step, Op.supp]
  | wait q => cases b <;> simp_all [step, Op.supp]

/-- **Any outputs and any record by a fault**: a fault of a location sets the bits of its qubits
to any values and, at a measurement recorded in this picture, its record to any value. -/
theorem exists_fault_of_isMeas (b : Bool) (l : L) (op : Op Q) (w : Bool) (s : PSt Q L)
    (t : Q → Bool) (ρ : Bool) : ∃ f : PF, (∀ q ∈ op.supp, (step b l op f w s).v q = t q) ∧
      ((op.isMeas && !b) = true → (step b l op f w s).r l = ρ) := by
  cases op with
  | prep q =>
    refine ⟨((t q + (if b then w else 0), 0), 0), ?_, by simp [Op.isMeas]⟩
    cases b
    · simp [step, Op.supp]
    · simp [step, Op.supp]
      grind
  | cnot a c h =>
    refine ⟨if b then ((t a + s.v a + s.v c, t c + s.v c), 0)
      else ((t a + s.v a, t c + s.v c + s.v a), 0), ?_, by simp [Op.isMeas]⟩
    cases b <;> simp [step, Op.supp, Function.update_apply, h] <;> grind
  | meas q =>
    refine ⟨if b then ((t q + s.v q + w, 0), 0) else ((t q + s.v q, 0), ρ + s.v q), ?_, ?_⟩
    · cases b <;> simp [step, Op.supp] <;> grind
    · cases b
      · simp [step]
        grind
      · simp [Op.isMeas]
  | wait q =>
    refine ⟨((t q + s.v q, 0), 0), ?_, by simp [Op.isMeas]⟩
    cases b <;> simp [step, Op.supp] <;> grind

end Step

/-- The time step of a location is the number of locations before it. -/
theorem lpos_append_cons {I L : Type} [DecidableEq L] {pre rest : List (L × I)} {j : L} {ins : I}
    (h : j ∉ pre.map Prod.fst) : BitTower.lpos (pre ++ (j, ins) :: rest) j = pre.length := by
  induction pre with
  | nil => simp [BitTower.lpos]
  | cons x pre ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [BitTower.lpos, Ne.symm h.1, ih h.2]

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The links of `C`** (`BitTower.Link`): the wire of a qubit from a location to the next
location acting on it. -/
abbrev Link : Type := BitTower.Link (skel C.prog)

/-- The location labelled `j`, as a program of one location. -/
def locProg (j : C.L) : List (C.L × Op C.Q) :=
  C.prog.filter fun x => x.1 = j

/-- Whether the location labelled `j` is a measurement. -/
def isMeasAt (j : C.L) : Bool :=
  (C.locProg j).any fun x => x.2.isMeas

/-- **The input of the location `j`** in one picture, from the values `y` on the links: the bit of
the qubit `q` is the sum of the values on the links of `q` into `j` (there is at most one, and
none at the first location on `q`), and the record is zero. -/
def inSt (j : C.L) (y : C.Link → Bool) : PSt C.Q C.L :=
  ⟨fun q => ∑ k ∈ univ.filter (fun k : C.Link => k.cons = j ∧ k.val.2 = q), y k, 0⟩

/-- The state of one picture right after the location `l`, with the bases `β`, the faults `G` and
the tape `ω`. -/
def after (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool) (l : C.L) : PSt C.Q C.L :=
  run β (C.prog.take (BitTower.lpos C.prog l + 1)) G ω 0

/-- **The value on a link** in one picture: the bit of its qubit right after the location that it
leaves. -/
def linkVal (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool) (k : C.Link) : Bool :=
  (C.after β G ω k.val.1).v k.val.2

/-- **The location `j` in one picture** on the values `y` on its input links. -/
def locSt (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool) (j : C.L) (y : C.Link → Bool) :
    PSt C.Q C.L :=
  run β (C.locProg j) G ω (C.inSt j y)

/-! ### The run along the links -/

variable {C}

/-- The label of a location occurs neither before nor after it. -/
theorem notMem_of_split {pre rest : List (C.L × Op C.Q)} {j : C.L} {op : Op C.Q}
    (h : C.prog = pre ++ (j, op) :: rest) : j ∉ pre.map Prod.fst ∧ j ∉ rest.map Prod.fst := by
  have hnd := C.nodup
  rw [h, List.map_append, List.nodup_append] at hnd
  refine ⟨fun hj => hnd.2.2 j hj j (by simp) rfl, fun hj => ?_⟩
  have := hnd.2.1
  simp only [List.map_cons, List.nodup_cons] at this
  exact this.1 hj

variable (C) in
/-- Every label is the label of one location of the program. -/
theorem exists_split (j : C.L) : ∃ pre op rest, C.prog = pre ++ (j, op) :: rest := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (C.complete j)
  obtain ⟨pre, rest, h⟩ := List.mem_iff_append.mp hx
  exact ⟨pre, x.2, rest, h⟩

/-- The location labelled `j` is the one location of the program with this label. -/
theorem locProg_eq {pre rest : List (C.L × Op C.Q)} {j : C.L} {op : Op C.Q}
    (h : C.prog = pre ++ (j, op) :: rest) : C.locProg j = [(j, op)] := by
  obtain ⟨h1, h2⟩ := notMem_of_split h
  have e1 : pre.filter (fun x => decide (x.1 = j)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx hj => h1 (List.mem_map.mpr ⟨x, hx, of_decide_eq_true hj⟩)
  have e2 : rest.filter (fun x => decide (x.1 = j)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx hj => h2 (List.mem_map.mpr ⟨x, hx, of_decide_eq_true hj⟩)
  rw [locProg, h, List.filter_append, List.filter_cons, e1, e2]
  simp

/-- `CSSTower.Circuit.isMeasAt` reads the location of the label. -/
theorem isMeasAt_eq {pre rest : List (C.L × Op C.Q)} {j : C.L} {op : Op C.Q}
    (h : C.prog = pre ++ (j, op) :: rest) : C.isMeasAt j = op.isMeas := by
  simp [isMeasAt, locProg_eq h]

/-- The location `j` on its input links is one step of its location. -/
theorem locSt_eq {pre rest : List (C.L × Op C.Q)} {j : C.L} {op : Op C.Q}
    (h : C.prog = pre ++ (j, op) :: rest) (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool)
    (y : C.Link → Bool) : C.locSt β G ω j y = step (β j) j op (G j) (ω j) (C.inSt j y) := by
  simp [locSt, locProg_eq h]

/-- The state right after a location is its step on the state of the run before it. -/
theorem after_eq {pre rest : List (C.L × Op C.Q)} {j : C.L} {op : Op C.Q}
    (h : C.prog = pre ++ (j, op) :: rest) (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool) :
    C.after β G ω j = step (β j) j op (G j) (ω j) (run β pre G ω 0) := by
  have hpos : BitTower.lpos C.prog j = pre.length := by
    rw [h]
    exact lpos_append_cons (notMem_of_split h).1
  rw [after, hpos, h, List.take_length_add_append, run_append]
  rfl

/-- The location `j` reads the values on its input links only. -/
theorem inSt_congr {j : C.L} {y y' : C.Link → Bool} (h : ∀ k : C.Link, k.cons = j → y k = y' k) :
    C.inSt j y = C.inSt j y' := by
  simp only [inSt, PSt.mk.injEq, and_true]
  funext q
  exact sum_congr rfl fun k hk => h k (mem_filter.mp hk).2.1

/-- The location `j` reads the faults at `j` only. -/
theorem locSt_congr {β : C.L → Bool} {G G' : C.L → PF} {ω : C.L → Bool} {j : C.L}
    (h : G j = G' j) (y : C.Link → Bool) : C.locSt β G ω j y = C.locSt β G' ω j y := by
  refine run_congr (fun x hx => ⟨rfl, ?_, rfl⟩) _
  rw [of_decide_eq_true (List.mem_filter.mp hx).2]
  exact h

/-- **The invariant of the run along the links**: before the locations `rest`, the bit of a qubit
whose next location is `j` is its value on the input links of `j`. -/
theorem run_v_eq_inSt (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool)
    (pre : List (C.L × Op C.Q)) : ∀ rest, pre ++ rest = C.prog → ∀ q j,
      BitTower.firstUse (skel rest) q = some j →
        (run β pre G ω 0).v q = (C.inSt j (C.linkVal β G ω)).v q := by
  induction pre using List.reverseRecOn with
  | nil =>
    intro rest h q j hj
    simp only [List.nil_append] at h
    subst h
    refine (sum_eq_zero fun k hk => ?_).symm
    obtain ⟨hc, hq⟩ := (mem_filter.mp hk).2
    have h1 := BitTower.lpos_lt_of_nextUse C.nodup_skel k.nextUse_eq
    have h2 := BitTower.lpos_firstUse_le C.nodup_skel hj (hq ▸ k.property.1)
    rw [hc] at h1
    omega
  | append_singleton pre x ih =>
    intro rest h q j hj
    obtain ⟨l, op⟩ := x
    have hsplit : C.prog = pre ++ (l, op) :: rest := by rw [← h]; simp
    have hl := (notMem_of_split hsplit).1
    rw [run_append, run_cons, run_nil]
    by_cases hq : q ∈ op.supp
    · have hl' : l ∉ (skel pre).map Prod.fst := by rwa [map_fst_skel]
      have hsk : skel C.prog = skel pre ++ (l, op.toBit) :: skel rest := by
        rw [hsplit, skel_append, skel_cons]
      have hnext : BitTower.nextUse (skel C.prog) l q = some j := by
        rw [hsk, BitTower.nextUse_append _ hl', hj]
      have hout : q ∈ BitTower.outs (skel C.prog) l := by
        rw [hsk, BitTower.outs_append _ hl', Op.hasSupp_toBit]
        exact hq
      set k₀ : C.Link := ⟨(l, q), hout, by rw [hnext]; rfl⟩
      have hk₀ : k₀.cons = j := Option.some_injective _ (k₀.nextUse_eq.symm.trans hnext)
      have hfil : univ.filter (fun k : C.Link => k.cons = j ∧ k.val.2 = q) = {k₀} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨hc, hkq⟩
          exact BitTower.link_eq_of_cons_eq C.nodup_skel hkq (hc.trans hk₀.symm)
        · rintro rfl
          exact ⟨hk₀, rfl⟩
      simp only [inSt, hfil, sum_singleton, linkVal, k₀, after_eq hsplit]
    · have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
        rw [skel_cons, BitTower.firstUse_cons, Op.hasSupp_toBit, ite_eq_right hq]
        exact hj
      rw [step_v_of_notMem hq]
      exact ih ((l, op) :: rest) (by rw [← h]; simp) q j hfu

/-- Before a location, its record cell is zero. -/
theorem run_pre_r {pre rest : List (C.L × Op C.Q)} {j : C.L} {op : Op C.Q}
    (h : C.prog = pre ++ (j, op) :: rest) (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool) :
    (run β pre G ω 0).r j = 0 :=
  run_r_of_notMem (β := β) (F := G) (ω := ω) (notMem_of_split h).1 0

/-- The step of a location on the state of the run before it is its step on its input links. -/
theorem step_run_pre {pre rest : List (C.L × Op C.Q)} {j : C.L} {op : Op C.Q}
    (h : C.prog = pre ++ (j, op) :: rest) (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool) :
    (∀ q ∈ op.supp, (step (β j) j op (G j) (ω j) (run β pre G ω 0)).v q =
      (C.locSt β G ω j (C.linkVal β G ω)).v q) ∧
      (step (β j) j op (G j) (ω j) (run β pre G ω 0)).r j =
        (C.locSt β G ω j (C.linkVal β G ω)).r j := by
  rw [locSt_eq h]
  refine step_congr (fun q hq => run_v_eq_inSt β G ω pre _ h.symm q j ?_) ?_ _ _
  · rw [skel_cons, BitTower.firstUse_cons, Op.hasSupp_toBit, ite_eq_left hq]
  · rw [run_pre_r h]
    rfl

/-- **The value on a link is the step of the location it leaves** on the values on the input
links of that location. -/
theorem linkVal_spec (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool) (k : C.Link) :
    C.linkVal β G ω k = (C.locSt β G ω k.val.1 (C.linkVal β G ω)).v k.val.2 := by
  obtain ⟨x, hx, h1, h2⟩ := exists_mem_of_isLink k.property
  obtain ⟨pre, rest, h⟩ := List.mem_iff_append.mp hx
  obtain ⟨l, op⟩ := x
  simp only at h1 h2
  subst h1
  rw [linkVal, after_eq h]
  exact (step_run_pre h β G ω).1 _ h2

/-- **The record of a location is its step** on the values on its input links. -/
theorem run_r_eq (β : C.L → Bool) (G : C.L → PF) (ω : C.L → Bool) (j : C.L) :
    (run β C.prog G ω 0).r j = (C.locSt β G ω j (C.linkVal β G ω)).r j := by
  obtain ⟨pre, op, rest, h⟩ := C.exists_split j
  rw [h, run_append, run_cons, run_r_of_notMem (β := β) (F := G) (ω := ω) (notMem_of_split h).2]
  exact (step_run_pre h β G ω).2

/-! ### The circuit on the wiring -/

variable (C)

/-- **The CSS circuit `C` with the faults `F` at the tape `ω`, on its wiring**: the value on a
link is the pair of bits of its qubit in the X and Z pictures, a location acts on the values on
its input links by its step in each picture, its record is the record of the picture in which it
is read, and the readout reads the records of the measurements. -/
def dagWith (F : C.L → Fault) (ω : C.L → Bool) : PSDag.Circuit C.wiring (Bool × Bool) Bool Out where
  act j x k := ((C.locSt C.basis (fun l => (F l).1) ω j fun k => (x k).1).v k.val.2,
    (C.locSt (fun l => !C.basis l) (fun l => (F l).2) ω j fun k => (x k).2).v k.val.2)
  act_congr j x x' h k := by
    simp only [locSt, inSt_congr (j := j) (y := fun k => (x k).1) (y' := fun k => (x' k).1)
      fun k hk => by rw [h k hk], inSt_congr (j := j) (y := fun k => (x k).2)
        (y' := fun k => (x' k).2) fun k hk => by rw [h k hk]]
  res j x := if C.basis j then
      (C.locSt (fun l => !C.basis l) (fun l => (F l).2) ω j fun k => (x k).2).r j
    else (C.locSt C.basis (fun l => (F l).1) ω j fun k => (x k).1).r j
  res_congr j x x' h := by
    simp only [locSt, inSt_congr (j := j) (y := fun k => (x k).1) (y' := fun k => (x' k).1)
      fun k hk => by rw [h k hk], inSt_congr (j := j) (y := fun k => (x k).2)
        (y' := fun k => (x' k).2) fun k hk => by rw [h k hk]]
  readout r := C.readout fun l => C.isMeasAt l && r l
  ideal k := (C.linkVal C.basis (fun l => (F l).1) ω k,
    C.linkVal (fun l => !C.basis l) (fun l => (F l).2) ω k)
  ideal_spec k := Prod.ext (linkVal_spec _ _ ω k) (linkVal_spec _ _ ω k)

/-- **The CSS circuit `C` at the tape `ω`, on its wiring**: without faults. -/
def dagAt (ω : C.L → Bool) : PSDag.Circuit C.wiring (Bool × Bool) Bool Out :=
  C.dagWith 0 ω

variable {C}

/-- The location `j` of `dagWith F ω` reads the fault at `j` only. -/
theorem dagWith_act_congr {F F' : C.L → Fault} (ω : C.L → Bool) {j : C.L} (h : F j = F' j) :
    (C.dagWith F ω).act j = (C.dagWith F' ω).act j := by
  have h1 : C.locSt C.basis (fun l => (F l).1) ω j = C.locSt C.basis (fun l => (F' l).1) ω j :=
    funext (locSt_congr (by simp only [h]))
  have h2 : C.locSt (fun l => !C.basis l) (fun l => (F l).2) ω j =
      C.locSt (fun l => !C.basis l) (fun l => (F' l).2) ω j :=
    funext (locSt_congr (by simp only [h]))
  simp only [dagWith, h1, h2]

/-- The record of the location `j` of `dagWith F ω` reads the fault at `j` only. -/
theorem dagWith_res_congr {F F' : C.L → Fault} (ω : C.L → Bool) {j : C.L} (h : F j = F' j) :
    (C.dagWith F ω).res j = (C.dagWith F' ω).res j := by
  have h1 : C.locSt C.basis (fun l => (F l).1) ω j = C.locSt C.basis (fun l => (F' l).1) ω j :=
    funext (locSt_congr (by simp only [h]))
  have h2 : C.locSt (fun l => !C.basis l) (fun l => (F l).2) ω j =
      C.locSt (fun l => !C.basis l) (fun l => (F' l).2) ω j :=
    funext (locSt_congr (by simp only [h]))
  simp only [dagWith, h1, h2]

/-- **The records of the ideal run of `dagWith F ω` are the records of `C`** with the faults `F`
and the tape `ω`. -/
theorem res_dagWith_ideal (F : C.L → Fault) (ω : C.L → Bool) (j : C.L) :
    (C.dagWith F ω).res j (C.dagWith F ω).ideal = C.record F ω j := by
  change ite _ _ _ = ite _ _ _
  rw [zRun, xRun, run_r_eq, run_r_eq]
  rfl

/-- A location that is not a measurement records nothing. -/
theorem record_eq_false (F : C.L → Fault) (ω : C.L → Bool) {j : C.L} (h : C.isMeasAt j = false) :
    C.record F ω j = false := by
  obtain ⟨pre, op, rest, hs⟩ := C.exists_split j
  rw [isMeasAt_eq hs] at h
  simp only [record, zRun, xRun, run_r_eq, locSt_eq hs, step_r_of_isMeas_eq_false h]
  split <;> rfl

/-- **The readout of `dagWith F ω` is the outcome of `C`** with the faults `F` and the tape `ω`. -/
theorem outcome_dagWith (F : C.L → Fault) (ω : C.L → Bool) :
    (C.dagWith F ω).readout (fun j => (C.dagWith F ω).res j (C.dagWith F ω).ideal) =
      C.outcome F ω := by
  change C.readout _ = C.readout _
  congr 1
  funext l
  change (C.isMeasAt l && (C.dagWith F ω).res l (C.dagWith F ω).ideal) = _
  rw [res_dagWith_ideal]
  cases h : C.isMeasAt l
  · rw [record_eq_false F ω h]
    rfl
  · rfl

/-- **A fault sets the outputs and the record of a location**: for any values `x` on the links
and any record `ρ`, a fault at `j` makes the location `j` put the values `x` on its output links
and, at a measurement, produce the record `ρ`. -/
theorem exists_fault_at (ω : C.L → Bool) (j : C.L) (x : C.Link → Bool × Bool) (ρ : Bool) :
    ∃ f : Fault, ∀ F : C.L → Fault, F j = f →
      (∀ k : C.Link, k.val.1 = j → (C.dagWith F ω).act j x k = x k) ∧
        (C.isMeasAt j = true → (C.dagWith F ω).res j x = ρ) := by
  obtain ⟨pre, op, rest, hs⟩ := C.exists_split j
  have hl : j ∉ (skel pre).map Prod.fst := by rw [map_fst_skel]; exact (notMem_of_split hs).1
  have hout : BitTower.outs (skel C.prog) j = op.supp := by
    rw [hs, skel_append, skel_cons, BitTower.outs_append _ hl, Op.hasSupp_toBit]
  let t : Bool → C.Q → Bool := fun p q =>
    if h : BitTower.IsLink (skel C.prog) (j, q) then
      (if p then (x ⟨(j, q), h⟩).1 else (x ⟨(j, q), h⟩).2) else false
  obtain ⟨fX, hX, hXr⟩ := exists_fault_of_isMeas (C.basis j) j op (ω j) (C.inSt j fun k => (x k).1)
    (t true) ρ
  obtain ⟨fZ, hZ, hZr⟩ := exists_fault_of_isMeas (!C.basis j) j op (ω j) (C.inSt j fun k => (x k).2)
    (t false) ρ
  refine ⟨(fX, fZ), fun F hF => ⟨fun k hk => ?_, fun hm => ?_⟩⟩
  · obtain ⟨⟨l, q⟩, hkp⟩ := k
    simp only at hk
    subst hk
    have hq : q ∈ op.supp := hout ▸ hkp.1
    change (_, _) = _
    rw [locSt_eq hs, locSt_eq hs, hF, hX _ hq, hZ _ hq]
    simp [t, hkp]
  · rw [isMeasAt_eq hs] at hm
    change ite _ _ _ = _
    rw [locSt_eq hs, locSt_eq hs, hF]
    cases hb : C.basis j
    · simpa [hb] using hXr (by simp [hm, hb])
    · simpa [hb] using hZr (by simp [hm, hb])

/-! ### The noisy circuits -/

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit on the wiring is simulated by the circuit at the tape `ω`**: a
realization on the wiring with faults at `Φ` is a run of `C` with faults at `Φ`, with the same
outcome. -/
noncomputable def toAtTape (ω : C.L → Bool) :
    LevelReduction (C.dagAt ω).toNoisy (C.atTape ω) where
  bad Φ := Φ
  malignant l := {{l}}
  sim {Φ} r := by
    choose f hf using fun j => exists_fault_at (C := C) ω j r.val.1 (r.val.2 j)
    classical
    let F : C.L → Fault := fun j => if j ∈ Φ then f j else 0
    have hF : ∀ j ∉ Φ, F j = (0 : C.L → Fault) j := fun j hj => by simp [F, hj]
    have hx : r.val.1 = (C.dagWith F ω).ideal := by
      refine (C.dagWith F ω).eq_ideal fun k => ?_
      by_cases hk : k.val.1 ∈ Φ
      · exact ((hf k.val.1 F (by simp [F, hk])).1 k rfl).symm
      · rw [r.property.1 k hk]
        exact congrFun (congrFun (dagWith_act_congr ω (hF _ hk)).symm _) _
    refine ⟨⟨F, fun l hl => by simp [F, hl]⟩, ?_⟩
    change PostSelect.dirac (C.outcome F ω) = PostSelect.dirac (C.readout _)
    rw [← outcome_dagWith, ← hx]
    change PostSelect.dirac (C.readout _) = PostSelect.dirac (C.readout _)
    congr 2
    funext l
    change (C.isMeasAt l && (C.dagWith F ω).res l r.val.1) = (C.isMeasAt l && r.val.2 l)
    cases hm : C.isMeasAt l
    · rfl
    · simp only [Bool.true_and]
      by_cases hl : l ∈ Φ
      · exact (hf l F (by simp [F, hl])).2 hm
      · rw [r.property.2 l hl]
        exact congrFun (dagWith_res_congr ω (hF _ hl)) _
  exists_disjoint_witness Φ := ⟨fun l => {l}, fun l hl => ⟨mem_singleton_self _,
    singleton_subset_iff.mpr hl⟩, fun _ _ _ _ h => disjoint_singleton.mpr h⟩

/-- **The circuit at the tape `ω` is simulated by the noisy circuit on the wiring**: a run of `C`
with faults at `Φ` is a realization on the wiring with faults at `Φ`, with the same outcome. -/
noncomputable def ofAtTape (ω : C.L → Bool) :
    LevelReduction (C.atTape ω) (C.dagAt ω).toNoisy where
  bad Φ := Φ
  malignant l := {{l}}
  sim {Φ} F := by
    obtain ⟨G, hG⟩ := F
    refine ⟨⟨((C.dagWith G ω).ideal, fun j => (C.dagWith G ω).res j (C.dagWith G ω).ideal),
      fun k hk => ?_, fun j hj => ?_⟩, ?_⟩
    · change (C.dagWith G ω).ideal k = (C.dagAt ω).act k.val.1 (C.dagWith G ω).ideal k
      rw [(C.dagWith G ω).ideal_spec k]
      exact congrFun (congrFun (dagWith_act_congr ω (hG _ hk)) _) _
    · exact congrFun (dagWith_res_congr ω (hG _ hj)) _
    · change PostSelect.dirac (C.readout _) = PostSelect.dirac (C.outcome G ω)
      rw [← outcome_dagWith]
      rfl
  exists_disjoint_witness Φ := ⟨fun l => {l}, fun l hl => ⟨mem_singleton_self _,
    singleton_subset_iff.mpr hl⟩, fun _ _ _ _ h => disjoint_singleton.mpr h⟩

/-- **Averaged over the tape**: the average of the noisy circuits on the wiring is simulated by
the average of the circuits at fixed tapes (`NoisyCircuit.average`, `LevelReduction.average`). -/
noncomputable def toAverage :
    LevelReduction (NoisyCircuit.average fun ω => (C.dagAt ω).toNoisy)
      (NoisyCircuit.average C.atTape) :=
  LevelReduction.average (fun ω => toAtTape ω) 0 fun _ => rfl

end Circuit

end CSSTower
