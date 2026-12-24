/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PauliCircuit

/-!
# CSS circuits with selected attempts

Verified ancillas are prepared in several attempts, and the first attempt whose verification
accepts is used (Aliferis, Gottesman and Preskill, §8.3; Gottesman, §12.3). The choice is made
on the records, at every level of the concatenation, so the circuits of the tower carry it. This
file extends the shared CSS circuit (`CSSTower.Circuit`) by such choices, without new locations:

* `CSSTower.Select`: a choice among `N + 1` attempts. Each attempt is a block of qubits with its
  verification records. The rule (`CSSTower.Select.choice`) takes the first attempt whose records
  are all zero, and the last attempt when none is; it reads only those records
  (`CSSTower.Select.choice_congr`). The chosen block is moved to the slot of its consumers
  (`CSSTower.Select.move`).
* `CSSTower.SelectCircuit`: a CSS circuit with choices made after given locations. The run steps
  both pictures together (`CSSTower.SelectCircuit.run`), since a choice reads the records of both.
  The outcome law under the uniform tape gives the noisy circuit
  (`CSSTower.SelectCircuit.noisy`).
* `CSSTower.Circuit.toSelect`: a plain circuit is the one without choices; its runs, outcomes and
  noisy circuit are those of the plain circuit (`CSSTower.Circuit.outcome_toSelect`,
  `CSSTower.Circuit.noisy_toSelect_out`).

## Main statements

* `CSSTower.Select.choice_congr`: the choice reads only the verification records.
* `CSSTower.Circuit.run_toSelect`, `CSSTower.Circuit.outcome_toSelect`,
  `CSSTower.Circuit.noisy_toSelect_out`: a circuit without choices is the plain circuit.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 12.3, Section 14.3.
-/

namespace CSSTower

/-! ### A choice among attempts -/

/-- **A choice among `N + 1` attempts** at preparing one block: the qubits of the block of each
attempt, the verification records of each attempt (it is accepted when all of them are zero),
and the qubits of the slot that the chosen block fills. -/
structure Select (Q L : Type) where
  /-- The number of attempts, less one. -/
  N : ℕ
  /-- The qubits of the block of each attempt, in the order of the slot. -/
  blk : Fin (N + 1) → List Q
  /-- The verification records of each attempt. -/
  checks : Fin (N + 1) → List L
  /-- The qubits that receive the chosen block. -/
  slot : List Q

namespace Select

variable {Q L : Type} (g : Select Q L)

/-- Whether the attempt `i` is accepted on the records `r`: all its verification records are
zero. -/
def accepts (r : L → Bool) (i : Fin (g.N + 1)) : Bool :=
  (g.checks i).all fun l => !r l

/-- **The rule of the choice**: the first accepted attempt, and the last attempt when none is. -/
def choice (r : L → Bool) : Fin (g.N + 1) :=
  ((List.finRange (g.N + 1)).find? (g.accepts r)).getD (Fin.last g.N)

/-- **The choice reads only the verification records.** -/
theorem choice_congr {r r' : L → Bool} (h : ∀ i, ∀ l ∈ g.checks i, r l = r' l) :
    g.choice r = g.choice r' := by
  have ha : g.accepts r = g.accepts r' := funext fun i => by
    unfold accepts
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun l hl => by rw [h i l hl]
  rw [choice, choice, ha]

/-- The chosen attempt is accepted, unless no attempt is. -/
theorem accepts_choice {r : L → Bool} (h : ∃ i, g.accepts r i = true) :
    g.accepts r (g.choice r) = true := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, (List.finRange (g.N + 1)).find? (g.accepts r) = some j := by
    cases hf : (List.finRange (g.N + 1)).find? (g.accepts r) with
    | none =>
      exact absurd hi (by simpa using List.find?_eq_none.mp hf i (List.mem_finRange i))
    | some j => exact ⟨j, rfl⟩
  rw [choice, hj, Option.getD_some]
  exact List.find?_some hj

/-- **The move of the attempt `i` to the slot**: every qubit of the slot takes the bit of the
qubit of the block of `i` at its position; the records are kept. -/
def move [DecidableEq Q] (i : Fin (g.N + 1)) (s : PSt Q L) : PSt Q L :=
  ⟨((g.slot.zip (g.blk i)).foldl (fun v x => Function.update v x.1 (s.v x.2)) s.v), s.r⟩

end Select

/-! ### Circuits with choices -/

/-- **A CSS circuit with selected attempts**: a CSS circuit (`CSSTower.Circuit`) with, after
every location, a list of choices among attempts made on the records so far. -/
structure SelectCircuit (Out : Type) extends Circuit Out where
  /-- The choices made right after a location, in order. -/
  sel : L → List (Select Q L)

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out)

/-- The record of a pair of picture states: a `Z` measurement from the X picture, an `X`
measurement from the Z picture. -/
def recOf (st : PSt C.Q C.L × PSt C.Q C.L) (l : C.L) : Bool :=
  if C.basis l then st.2.r l else st.1.r l

/-- A choice made on the records of both pictures, and its move in both. -/
def choose (st : PSt C.Q C.L × PSt C.Q C.L) (g : Select C.Q C.L) :
    PSt C.Q C.L × PSt C.Q C.L :=
  (g.move (g.choice (C.recOf st)) st.1, g.move (g.choice (C.recOf st)) st.2)

/-- **One location in both pictures**, with the fault `f` and the tape bit `w`, followed by the
choices made after it. -/
def stepBoth (F : C.L → Fault) (ω : C.L → Bool) (st : PSt C.Q C.L × PSt C.Q C.L)
    (x : C.L × Op C.Q) : PSt C.Q C.L × PSt C.Q C.L :=
  (C.sel x.1).foldl C.choose
    (step (C.basis x.1) x.1 x.2 (F x.1).1 (ω x.1) st.1,
      step (!C.basis x.1) x.1 x.2 (F x.1).2 (ω x.1) st.2)

/-- **The run** with the faults `F` and the tape `ω`, in both pictures, from the zero states. -/
def run (F : C.L → Fault) (ω : C.L → Bool) : PSt C.Q C.L × PSt C.Q C.L :=
  C.prog.foldl (C.stepBoth F ω) (0, 0)

/-- **The record** of a run. -/
def record (F : C.L → Fault) (ω : C.L → Bool) : C.L → Bool :=
  C.recOf (C.run F ω)

/-- **The outcome** of a run. -/
def outcome (F : C.L → Fault) (ω : C.L → Bool) : Out :=
  C.readout (C.record F ω)

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit with selected attempts**: a realization confined to the fault path `Φ` is
a fixed fault at every location of `Φ`; its outcome distribution is the law of the outcome under
the uniform tape. -/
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
