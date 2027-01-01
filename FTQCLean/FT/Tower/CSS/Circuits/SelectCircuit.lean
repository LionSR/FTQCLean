/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.PauliLocality

/-!
# CSS circuits with selected attempts

Verified ancillas are prepared in several attempts, and the first attempt whose verification
accepts is used (Aliferis, Gottesman and Preskill, §8.3; Gottesman, §12.3). The choice is made
on the records, at every level of the concatenation, so the circuits of the tower carry it. This
file extends the shared CSS circuit (`CSSTower.Circuit`) by such choices, without new locations:

* `CSSTower.Select`: a choice among `N + 1` attempts. Each attempt is a block of qubits; its
  acceptance is a function of the records of the verification (`CSSTower.Select.checks`), such
  as the vanishing of the syndrome and parity of a measured verifier block, or, one level up, a
  function of decoded records. The rule (`CSSTower.Select.choice`) takes the first accepted
  attempt, and the last attempt when none is; it reads only those records
  (`CSSTower.Select.choice_congr`). The chosen block is moved to the slot of its consumers
  (`CSSTower.Select.move`). The move is noiseless classical routing: it is not a location, and
  the noise of the routing is that of the locations acting on the slot afterwards.
* `CSSTower.SelectCircuit`: a CSS circuit with choices made after given locations. The run steps
  both pictures together (`CSSTower.SelectCircuit.run`), since a choice reads the records of both.
  The outcome law under the uniform tape gives the noisy circuit
  (`CSSTower.SelectCircuit.noisy`). Its fault paths are sets of locations only: a choice is
  never faulty.
* **The semantics at fixed choices** (`CSSTower.SelectCircuit.runWith`): every choice is given in
  advance. It is additive in the faults and the tape (`CSSTower.SelectCircuit.runWith_add`).
* **The decoded semantics** (`CSSTower.SelectCircuit.choicesOn`): the choices are made on a given
  record `r`, such as the records decoded from a simulation. When the checks of every choice are
  recorded before it (`CSSTower.SelectCircuit.ChecksBefore`), the run is the run at the choices
  made on its own records (`CSSTower.SelectCircuit.run_eq_runWith`), and also at the choices made
  on any record that the run at those choices reproduces on the checks
  (`CSSTower.SelectCircuit.run_eq_runWith_of_fix`).
* `CSSTower.Circuit.toSelect`: a plain circuit is the one without choices; its runs, outcomes and
  noisy circuit are those of the plain circuit (`CSSTower.Circuit.outcome_toSelect`,
  `CSSTower.Circuit.noisy_toSelect_out`).

## Main statements

* `CSSTower.Select.choice_congr`: the choice reads only the verification records.
* `CSSTower.SelectCircuit.runWith_add`, `CSSTower.SelectCircuit.recordWith_add`: additivity at
  fixed choices.
* `CSSTower.SelectCircuit.run_eq_runWith`, `CSSTower.SelectCircuit.run_eq_runWith_of_fix`: the
  decoded semantics.
* `CSSTower.Circuit.run_toSelect`, `CSSTower.Circuit.outcome_toSelect`,
  `CSSTower.Circuit.noisy_toSelect_out`: a circuit without choices is the plain circuit.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 12.3, Section 14.3.
-/

namespace CSSTower

/-! ### A choice among attempts -/

/-- **A choice among `N + 1` attempts** at preparing one block: the qubits of the block of each
attempt, the records read by the verification, the acceptance of each attempt as a function of
these records, and the qubits of the slot that the chosen block fills. -/
structure Select (Q L : Type) where
  /-- The number of attempts, less one. -/
  N : ℕ
  /-- The qubits of the block of each attempt, in the order of the slot. -/
  blk : Fin (N + 1) → List Q
  /-- The records read by the verification. -/
  checks : List L
  /-- The acceptance of an attempt on the records. -/
  acc : Fin (N + 1) → (L → Bool) → Bool
  /-- Acceptance reads only the records of the verification. -/
  acc_congr : ∀ i (r r' : L → Bool), (∀ l ∈ checks, r l = r' l) → acc i r = acc i r'
  /-- The qubits that receive the chosen block. -/
  slot : List Q

namespace Select

variable {Q L : Type} (g : Select Q L)

/-- **The rule of the choice**: the first accepted attempt, and the last attempt when none is. -/
def choice (r : L → Bool) : Fin (g.N + 1) :=
  ((List.finRange (g.N + 1)).find? fun i => g.acc i r).getD (Fin.last g.N)

/-- **The choice reads only the verification records.** -/
theorem choice_congr {r r' : L → Bool} (h : ∀ l ∈ g.checks, r l = r' l) :
    g.choice r = g.choice r' := by
  have ha : (fun i => g.acc i r) = fun i => g.acc i r' := funext fun i => g.acc_congr i r r' h
  simp only [choice, ha]

/-- The chosen attempt is accepted, unless no attempt is. -/
theorem acc_choice {r : L → Bool} (h : ∃ i, g.acc i r = true) :
    g.acc (g.choice r) r = true := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, (List.finRange (g.N + 1)).find? (fun i => g.acc i r) = some j := by
    cases hf : (List.finRange (g.N + 1)).find? (fun i => g.acc i r) with
    | none =>
      exact absurd hi (by simpa using List.find?_eq_none.mp hf i (List.mem_finRange i))
    | some j => exact ⟨j, rfl⟩
  rw [choice, hj, Option.getD_some]
  have h' := List.find?_some hj
  simpa using h'

/-- The values after copying, for every pair `(a, b)` of `ps` in turn, the value of `b` in
`src` to `a`. -/
def moveV {α : Type} [DecidableEq Q] (ps : List (Q × Q)) (src v : Q → α) : Q → α :=
  ps.foldl (fun v x => Function.update v x.1 (src x.2)) v

/-- Copying is additive. -/
theorem moveV_add {α : Type} [Add α] [DecidableEq Q] (ps : List (Q × Q)) (a b u w : Q → α) :
    moveV ps (a + b) (u + w) = moveV ps a u + moveV ps b w := by
  induction ps generalizing u w with
  | nil => rfl
  | cons x ps ih =>
    have h : Function.update (u + w) x.1 ((a + b) x.2) =
        Function.update u x.1 (a x.2) + Function.update w x.1 (b x.2) := by
      funext y
      by_cases hy : y = x.1
      · subst hy
        simp
      · simp [hy]
    simp only [moveV, List.foldl_cons] at ih ⊢
    rw [h]
    exact ih _ _

/-- **The move of the attempt `i` to the slot**: every qubit of the slot takes the bit of the
qubit of the block of `i` at its position; the records are kept. -/
def move [DecidableEq Q] (i : Fin (g.N + 1)) (s : PSt Q L) : PSt Q L :=
  ⟨moveV (g.slot.zip (g.blk i)) s.v s.v, s.r⟩

/-- The move is additive. -/
theorem move_add [DecidableEq Q] (i : Fin (g.N + 1)) (s t : PSt Q L) :
    g.move i (s + t) = g.move i s + g.move i t := by
  ext x
  · exact congrFun (moveV_add _ s.v t.v s.v t.v) x
  · rfl

end Select

/-! ### Circuits with choices -/

/-- **A CSS circuit with selected attempts**: a CSS circuit (`CSSTower.Circuit`) with, after
every location, a list of choices among attempts made on the records so far. -/
structure SelectCircuit (Out : Type) extends Circuit Out where
  /-- The choices made right after a location, in order. -/
  sel : L → List (Select Q L)

/-- **Fixed choices**: an attempt for every choice. -/
abbrev Choice (Q L : Type) : Type :=
  (g : Select Q L) → Fin (g.N + 1)

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out)

/-- The record of a pair of picture states: a `Z` measurement from the X picture, an `X`
measurement from the Z picture. -/
def recOf (st : PSt C.Q C.L × PSt C.Q C.L) (l : C.L) : Bool :=
  if C.basis l then st.2.r l else st.1.r l

/-- The move of the attempt `i` of the choice `g`, in both pictures. -/
def moveBoth (g : Select C.Q C.L) (i : Fin (g.N + 1)) (st : PSt C.Q C.L × PSt C.Q C.L) :
    PSt C.Q C.L × PSt C.Q C.L :=
  (g.move i st.1, g.move i st.2)

/-- A choice made on the records of both pictures, and its move in both. -/
def choose (st : PSt C.Q C.L × PSt C.Q C.L) (g : Select C.Q C.L) :
    PSt C.Q C.L × PSt C.Q C.L :=
  C.moveBoth g (g.choice (C.recOf st)) st

/-- One location in both pictures, with the faults `F` and the tape `ω`. -/
def stepPair (F : C.L → Fault) (ω : C.L → Bool) (st : PSt C.Q C.L × PSt C.Q C.L)
    (x : C.L × Op C.Q) : PSt C.Q C.L × PSt C.Q C.L :=
  (step (C.basis x.1) x.1 x.2 (F x.1).1 (ω x.1) st.1,
    step (!C.basis x.1) x.1 x.2 (F x.1).2 (ω x.1) st.2)

/-- **One location in both pictures**, followed by the choices made after it. -/
def stepBoth (F : C.L → Fault) (ω : C.L → Bool) (st : PSt C.Q C.L × PSt C.Q C.L)
    (x : C.L × Op C.Q) : PSt C.Q C.L × PSt C.Q C.L :=
  (C.sel x.1).foldl C.choose (C.stepPair F ω st x)

/-- One location in both pictures, followed by the moves of the fixed choices `c`. -/
def stepWith (c : Choice C.Q C.L) (F : C.L → Fault) (ω : C.L → Bool)
    (st : PSt C.Q C.L × PSt C.Q C.L) (x : C.L × Op C.Q) : PSt C.Q C.L × PSt C.Q C.L :=
  (C.sel x.1).foldl (fun st g => C.moveBoth g (c g) st) (C.stepPair F ω st x)

/-- **The run** with the faults `F` and the tape `ω`, in both pictures, from the zero states. -/
def run (F : C.L → Fault) (ω : C.L → Bool) : PSt C.Q C.L × PSt C.Q C.L :=
  C.prog.foldl (C.stepBoth F ω) (0, 0)

/-- **The run at the fixed choices `c`.** -/
def runWith (c : Choice C.Q C.L) (F : C.L → Fault) (ω : C.L → Bool) :
    PSt C.Q C.L × PSt C.Q C.L :=
  C.prog.foldl (C.stepWith c F ω) (0, 0)

/-- **The record** of a run. -/
def record (F : C.L → Fault) (ω : C.L → Bool) : C.L → Bool :=
  C.recOf (C.run F ω)

/-- The record of the run at the fixed choices `c`. -/
def recordWith (c : Choice C.Q C.L) (F : C.L → Fault) (ω : C.L → Bool) : C.L → Bool :=
  C.recOf (C.runWith c F ω)

/-- **The outcome** of a run. -/
def outcome (F : C.L → Fault) (ω : C.L → Bool) : Out :=
  C.readout (C.record F ω)

/-- The outcome of the run at the fixed choices `c`. -/
def outcomeWith (c : Choice C.Q C.L) (F : C.L → Fault) (ω : C.L → Bool) : Out :=
  C.readout (C.recordWith c F ω)

/-- **The choices made on the record `r`**, such as a record decoded from a simulation. -/
def choicesOn (r : C.L → Bool) : Choice C.Q C.L :=
  fun g => g.choice r

/-! ### Additivity at fixed choices -/


theorem zero_add_zero : (0 : PSt C.Q C.L) + 0 = 0 := by
  ext <;> simp [PSt.add_v, PSt.add_r]

theorem moveBoth_add (g : Select C.Q C.L) (i : Fin (g.N + 1))
    (st st' : PSt C.Q C.L × PSt C.Q C.L) :
    C.moveBoth g i (st + st') = C.moveBoth g i st + C.moveBoth g i st' :=
  Prod.ext (g.move_add i _ _) (g.move_add i _ _)

theorem stepPair_add (F F' : C.L → Fault) (ω ω' : C.L → Bool)
    (st st' : PSt C.Q C.L × PSt C.Q C.L) (x : C.L × Op C.Q) :
    C.stepPair (F + F') (ω + ω') (st + st') x = C.stepPair F ω st x + C.stepPair F' ω' st' x :=
  Prod.ext (step_add _ _ _ _ _ _ _ _ _) (step_add _ _ _ _ _ _ _ _ _)

theorem foldl_moveBoth_add (c : Choice C.Q C.L) (gs : List (Select C.Q C.L))
    (st st' : PSt C.Q C.L × PSt C.Q C.L) :
    gs.foldl (fun st g => C.moveBoth g (c g) st) (st + st') =
      gs.foldl (fun st g => C.moveBoth g (c g) st) st +
        gs.foldl (fun st g => C.moveBoth g (c g) st) st' := by
  induction gs generalizing st st' with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [moveBoth_add]
    exact ih _ _

theorem foldl_stepWith_add (c : Choice C.Q C.L) (F F' : C.L → Fault) (ω ω' : C.L → Bool)
    (P : List (C.L × Op C.Q)) (st st' : PSt C.Q C.L × PSt C.Q C.L) :
    P.foldl (C.stepWith c (F + F') (ω + ω')) (st + st') =
      P.foldl (C.stepWith c F ω) st + P.foldl (C.stepWith c F' ω') st' := by
  induction P generalizing st st' with
  | nil => rfl
  | cons x P ih =>
    simp only [List.foldl_cons, stepWith]
    rw [stepPair_add, foldl_moveBoth_add]
    exact ih _ _

/-- **At fixed choices the run is additive** in the faults and the tape. -/
theorem runWith_add (c : Choice C.Q C.L) (F F' : C.L → Fault) (ω ω' : C.L → Bool) :
    C.runWith c (F + F') (ω + ω') = C.runWith c F ω + C.runWith c F' ω' := by
  have h : ((0 : PSt C.Q C.L), (0 : PSt C.Q C.L)) = (0, 0) + (0, 0) :=
    Prod.ext (C.zero_add_zero).symm (C.zero_add_zero).symm
  rw [runWith, h, foldl_stepWith_add]
  rfl

/-- **At fixed choices the record is additive** in the faults and the tape. -/
theorem recordWith_add (c : Choice C.Q C.L) (F F' : C.L → Fault) (ω ω' : C.L → Bool) :
    C.recordWith c (F + F') (ω + ω') = C.recordWith c F ω + C.recordWith c F' ω' := by
  funext l
  simp only [recordWith, recOf, runWith_add, Prod.fst_add, Prod.snd_add, PSt.add_r,
    Pi.add_apply]
  split <;> rfl

/-! ### The decoded semantics -/

/-- **The checks of every choice are recorded before it**: at or before the location after which
it is made. -/
def ChecksBefore : Prop :=
  ∀ pre x rest, C.prog = pre ++ x :: rest → ∀ g ∈ C.sel x.1, ∀ l ∈ g.checks,
    l ∈ (pre ++ [x]).map Prod.fst

/-- A move keeps the records. -/
theorem recOf_moveBoth (g : Select C.Q C.L) (i : Fin (g.N + 1))
    (st : PSt C.Q C.L × PSt C.Q C.L) : C.recOf (C.moveBoth g i st) = C.recOf st :=
  rfl

/-- Moves keep the records. -/
theorem recOf_foldl_moveBoth (h : (g : Select C.Q C.L) → PSt C.Q C.L × PSt C.Q C.L →
    Fin (g.N + 1)) (gs : List (Select C.Q C.L)) (st : PSt C.Q C.L × PSt C.Q C.L) :
    C.recOf (gs.foldl (fun st g => C.moveBoth g (h g st) st) st) = C.recOf st := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    rfl

/-- Choices made on records that give the fixed choices `c` are the moves of `c`. -/
theorem foldl_choose_eq (c : Choice C.Q C.L) (gs : List (Select C.Q C.L))
    (st : PSt C.Q C.L × PSt C.Q C.L) (h : ∀ g ∈ gs, g.choice (C.recOf st) = c g) :
    gs.foldl C.choose st = gs.foldl (fun st g => C.moveBoth g (c g) st) st := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hg : C.choose st g = C.moveBoth g (c g) st := by
      rw [choose, h g List.mem_cons_self]
    rw [hg]
    exact ih _ fun g' hg' => by
      rw [recOf_moveBoth]
      exact h g' (List.mem_cons_of_mem _ hg')

/-- A location keeps the records of the other labels. -/
theorem recOf_stepPair_of_ne (F : C.L → Fault) (ω : C.L → Bool)
    (st : PSt C.Q C.L × PSt C.Q C.L) (x : C.L × Op C.Q) {l : C.L} (hl : l ≠ x.1) :
    C.recOf (C.stepPair F ω st x) l = C.recOf st l := by
  simp only [recOf, stepPair, step_r_of_ne hl]

/-- Locations keep the records of the labels they do not carry. -/
theorem recOf_foldl_stepWith_of_notMem (c : Choice C.Q C.L) (F : C.L → Fault)
    (ω : C.L → Bool) (P : List (C.L × Op C.Q)) (st : PSt C.Q C.L × PSt C.Q C.L) {l : C.L}
    (hl : l ∉ P.map Prod.fst) : C.recOf (P.foldl (C.stepWith c F ω) st) l = C.recOf st l := by
  induction P generalizing st with
  | nil => rfl
  | cons x P ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.foldl_cons]
    rw [ih _ hl.2, stepWith, recOf_foldl_moveBoth C (fun g _ => c g),
      recOf_stepPair_of_ne C F ω st x hl.1]

/-- Locations keep the records of the labels they do not carry. -/
theorem recOf_foldl_stepBoth_of_notMem (F : C.L → Fault) (ω : C.L → Bool)
    (P : List (C.L × Op C.Q)) (st : PSt C.Q C.L × PSt C.Q C.L) {l : C.L}
    (hl : l ∉ P.map Prod.fst) : C.recOf (P.foldl (C.stepBoth F ω) st) l = C.recOf st l := by
  induction P generalizing st with
  | nil => rfl
  | cons x P ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.foldl_cons]
    rw [ih _ hl.2, stepBoth]
    have h := C.recOf_foldl_moveBoth (fun g st => g.choice (C.recOf st)) (C.sel x.1)
      (C.stepPair F ω st x)
    exact (congrFun h l).trans (recOf_stepPair_of_ne C F ω st x hl.1)

/-- The two semantics agree on a program when, at every choice, the records of the run so far
give the fixed choice (read on the run at fixed choices). -/
theorem foldl_stepBoth_eq_of_with (c : Choice C.Q C.L) (F : C.L → Fault) (ω : C.L → Bool)
    (P : List (C.L × Op C.Q)) (st : PSt C.Q C.L × PSt C.Q C.L)
    (hc : ∀ (pre : List (C.L × Op C.Q)) (x : C.L × Op C.Q) (rest : List (C.L × Op C.Q)),
      P = pre ++ x :: rest → ∀ g ∈ C.sel x.1,
        g.choice (C.recOf (C.stepPair F ω (pre.foldl (C.stepWith c F ω) st) x)) = c g) :
    P.foldl (C.stepBoth F ω) st = P.foldl (C.stepWith c F ω) st := by
  induction P generalizing st with
  | nil => rfl
  | cons x P ih =>
    have hx : C.stepBoth F ω st x = C.stepWith c F ω st x := by
      unfold stepBoth stepWith
      exact C.foldl_choose_eq c (C.sel x.1) (C.stepPair F ω st x) fun g hg => hc [] x P rfl g hg
    rw [List.foldl_cons, List.foldl_cons, hx]
    refine ih _ fun pre y rest h g hg => ?_
    have := hc (x :: pre) y rest (by rw [h, List.cons_append]) g hg
    rwa [List.foldl_cons] at this

/-- The two semantics agree on a program when, at every choice, the records of the run so far
give the fixed choice (read on the run with choices). -/
theorem foldl_stepBoth_eq_of_both (c : Choice C.Q C.L) (F : C.L → Fault) (ω : C.L → Bool)
    (P : List (C.L × Op C.Q)) (st : PSt C.Q C.L × PSt C.Q C.L)
    (hc : ∀ (pre : List (C.L × Op C.Q)) (x : C.L × Op C.Q) (rest : List (C.L × Op C.Q)),
      P = pre ++ x :: rest → ∀ g ∈ C.sel x.1,
        g.choice (C.recOf (C.stepPair F ω (pre.foldl (C.stepBoth F ω) st) x)) = c g) :
    P.foldl (C.stepBoth F ω) st = P.foldl (C.stepWith c F ω) st := by
  induction P generalizing st with
  | nil => rfl
  | cons x P ih =>
    have hx : C.stepBoth F ω st x = C.stepWith c F ω st x := by
      unfold stepBoth stepWith
      exact C.foldl_choose_eq c (C.sel x.1) (C.stepPair F ω st x) fun g hg => hc [] x P rfl g hg
    rw [List.foldl_cons, List.foldl_cons, hx]
    refine ih _ fun pre y rest h g hg => ?_
    have := hc (x :: pre) y rest (by rw [h, List.cons_append]) g hg
    rwa [List.foldl_cons, hx] at this

/-- The labels before a location and the location itself do not occur after it. -/
theorem notMem_rest {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q}
    (h : C.prog = pre ++ x :: rest) {l : C.L} (hl : l ∈ (pre ++ [x]).map Prod.fst) :
    l ∉ rest.map Prod.fst := by
  have hnd := C.nodup
  rw [h, show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp, List.map_append,
    List.nodup_append] at hnd
  exact fun hr => hnd.2.2 l hl l hr rfl

/-- **The run is the run at the choices made on its own records**, when the checks of every
choice are recorded before it. -/
theorem run_eq_runWith (hC : C.ChecksBefore) (F : C.L → Fault) (ω : C.L → Bool) :
    C.run F ω = C.runWith (C.choicesOn (C.record F ω)) F ω := by
  refine C.foldl_stepBoth_eq_of_both _ F ω _ _ fun pre x rest h g hg => ?_
  refine g.choice_congr fun l hl => ?_
  have hpre := C.recOf_foldl_moveBoth (fun g st => g.choice (C.recOf st)) (C.sel x.1)
    (C.stepPair F ω (pre.foldl (C.stepBoth F ω) (0, 0)) x)
  have hfin := C.recOf_foldl_stepBoth_of_notMem F ω rest
    (C.stepBoth F ω (pre.foldl (C.stepBoth F ω) (0, 0)) x)
    (C.notMem_rest h (hC pre x rest h g hg l hl))
  rw [record, run, h, List.foldl_append, List.foldl_cons, hfin]
  exact (congrFun hpre l).symm

/-- **The decoded semantics**: when the checks of every choice are recorded before it, the run is
the run at the choices made on any record `r` that the run at those choices reproduces on the
checks. -/
theorem run_eq_runWith_of_fix (hC : C.ChecksBefore) (F : C.L → Fault) (ω : C.L → Bool)
    (r : C.L → Bool)
    (hr : ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1, ∀ l ∈ g.checks, C.recordWith (C.choicesOn r) F ω l = r l) :
    C.run F ω = C.runWith (C.choicesOn r) F ω := by
  refine C.foldl_stepBoth_eq_of_with _ F ω _ _ fun pre x rest h g hg => ?_
  refine g.choice_congr fun l hl => ?_
  have hx : x ∈ C.prog := by rw [h]; simp
  have hpre := C.recOf_foldl_moveBoth (fun g _ => C.choicesOn r g) (C.sel x.1)
    (C.stepPair F ω (pre.foldl (C.stepWith (C.choicesOn r) F ω) (0, 0)) x)
  have hfin := C.recOf_foldl_stepWith_of_notMem (C.choicesOn r) F ω rest
    (C.stepWith (C.choicesOn r) F ω (pre.foldl (C.stepWith (C.choicesOn r) F ω) (0, 0)) x)
    (C.notMem_rest h (hC pre x rest h g hg l hl))
  rw [← hr x hx g hg l hl, recordWith, runWith, h, List.foldl_append, List.foldl_cons, hfin]
  exact (congrFun hpre l).symm

/-- The outcome is the outcome at the choices made on its own records. -/
theorem outcome_eq_outcomeWith (hC : C.ChecksBefore) (F : C.L → Fault) (ω : C.L → Bool) :
    C.outcome F ω = C.outcomeWith (C.choicesOn (C.record F ω)) F ω := by
  unfold outcome outcomeWith recordWith
  rw [← run_eq_runWith C hC]
  rfl

/-! ### The noisy circuit -/

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit with selected attempts**: a realization confined to the fault path `Φ` is
a fixed fault at every location of `Φ`; its outcome distribution is the law of the outcome under
the uniform tape. The choices are not locations: they are never faulty. -/
noncomputable def noisy : NoisyCircuit C.L Out where
  Real Φ := {F : C.L → Fault // ∀ l, l ∉ Φ → F l = 0}
  out F := lawOf (C.outcome F.val)
  ideal := lawOf (C.outcome 0)
  isProbDist_out _ := isProbDist_lawOf _
  isProbDist_ideal := isProbDist_lawOf _
  out_empty F := by
    have : F.val = 0 := funext fun l => F.property l (Finset.notMem_empty l)
    change lawOf (C.outcome F.val) = _
    rw [this]

theorem noisy_out {Φ : Finset C.L} (F : C.noisy.Real Φ) :
    C.noisy.out F = lawOf (C.outcome F.val) := rfl

end SelectCircuit

/-! ### A circuit without choices -/

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **A plain circuit as a circuit with selected attempts**: no choices. -/
def toSelect : SelectCircuit Out :=
  { C with sel := fun _ => [] }

/-- Without choices the run is the pair of the runs of the two pictures. -/
theorem run_toSelect (F : C.L → Fault) (ω : C.L → Bool) :
    C.toSelect.run F ω = (C.xRun F ω, C.zRun F ω) := by
  suffices h : ∀ (P : List (C.L × Op C.Q)) (s t : PSt C.Q C.L),
      P.foldl (C.toSelect.stepBoth F ω) (s, t) =
        (CSSTower.run C.basis P (fun l => (F l).1) ω s,
          CSSTower.run (fun l => !C.basis l) P (fun l => (F l).2) ω t) from h C.prog 0 0
  intro P
  induction P with
  | nil => intro s t; rfl
  | cons x P ih =>
    intro s t
    exact ih _ _

/-- **Without choices the outcome is that of the plain circuit.** -/
theorem outcome_toSelect (F : C.L → Fault) (ω : C.L → Bool) :
    C.toSelect.outcome F ω = C.outcome F ω := by
  simp only [SelectCircuit.outcome, SelectCircuit.record, run_toSelect]
  rfl

/-- A circuit without choices has its checks before its choices. -/
theorem checksBefore_toSelect : C.toSelect.ChecksBefore :=
  fun _ _ _ _ _ hg => absurd hg List.not_mem_nil

/-- **Without choices the noisy circuit is that of the plain circuit**, realization by
realization. -/
theorem noisy_toSelect_out [Fintype Out] [DecidableEq Out] {Φ : Finset C.L}
    (F : C.toSelect.noisy.Real Φ) : C.toSelect.noisy.out F = (noisy C).out F := by
  change lawOf (C.toSelect.outcome F.val) = lawOf (C.outcome F.val)
  congr 1
  funext ω
  exact outcome_toSelect C F.val ω

end Circuit

end CSSTower
