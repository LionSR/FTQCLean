/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.SelectCircuit

/-!
# The wiring of a circuit with selected attempts

In the simulation of Aliferis, Gottesman and Preskill the accepted attempt of a verified ancilla
rests while its verifier is measured, before it is used; this rest is its **switch**. The exRec of
the switch has as leading EC gadgets the trailing EC gadgets of all the attempts: the attempt used
is the one chosen on the records, so the exRec covers all of them (the switch exRec of
`FT/Threshold/AGP/Malignant/SwitchCount`). This file gives the wiring (`DagExRec.Wiring`) of a
circuit with selected attempts (`CSSTower.SelectCircuit`) in which the exRecs are these.

## The shape of a choice

A circuit is *switched* (`CSSTower.SelectCircuit.IsSwitched`) when, for every choice made after a
location `l`:

* the next use after `l` of a qubit of an attempt is a wait on it, its **placeholder**, and the
  qubit is not used after it;
* the next use after `l` of a qubit of the slot is a wait on it, its **switch**.

In the fault-tolerant simulation the placeholder gives the attempt a trailing EC gadget, which
then acts before the move, and the switch is the rest of the verified ancilla in AGP's gadgets
(`AGP.Compile.siteLoc_ec_switch`). A placeholder acts on a discarded qubit: it is harmless
overhead.

## The wiring

The links are those of the circuit (`BitTower.Link (skel C.prog)`), so that the EC gadgets of the
simulation sit on them as for a circuit without choices. A link leaves the location before it, as
before, but it enters the next use of its qubit in the skeleton in which a switch also acts on the
qubits of the attempts at its position, and a placeholder acts on nothing
(`CSSTower.SelectCircuit.skelS`): the link of a qubit of an attempt into its placeholder enters
the switch instead (`CSSTower.SelectCircuit.wiringS`). The move itself is noiseless routing and
not a location: the noisy semantics (`CSSTower.SelectCircuit.noisy`) have the locations of the
circuit only. Without choices the wiring is that of the circuit
(`CSSTower.Circuit.wiringS_toSelect`).

## Main definitions

* `CSSTower.SelectCircuit.IsSwitched`: choices followed by placeholders and switches.
* `CSSTower.SelectCircuit.routedIn`, `CSSTower.SelectCircuit.isPlaceholder`,
  `CSSTower.SelectCircuit.skelS`: the skeleton of the switches.
* `CSSTower.SelectCircuit.wiringS`: the wiring.

## Main statements

* `BitTower.nextUse_map_eq`, `BitTower.lpos_map`: next uses depend only on the supports, and time
  steps only on the labels.
* `CSSTower.Circuit.consS_toSelect`, `CSSTower.Circuit.wiringS_toSelect`: without choices the
  wiring is that of the circuit.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 14.2, 14.3, Procedure 14.1.
-/

namespace BitTower

open HasSupp

/-- **A list of bits as a location**: it acts on the bits of the list. -/
instance {Q : Type} : HasSupp (List Q) Q :=
  ⟨id⟩

theorem supp_list {Q : Type} (qs : List Q) : supp qs = qs :=
  rfl

section Map

variable {I J Q L α : Type} [HasSupp I Q] [HasSupp J Q] [DecidableEq Q] [DecidableEq L]

omit [DecidableEq L] in
/-- **The first use of a bit depends only on the labels and supports.** -/
theorem firstUse_map_eq (P : List (L × α)) (f : α → I) (g : α → J)
    (h : ∀ a, supp (f a) = supp (g a)) (q : Q) :
    firstUse (P.map fun x => (x.1, f x.2)) q = firstUse (P.map fun x => (x.1, g x.2)) q := by
  induction P with
  | nil => rfl
  | cons x P ih => simp only [List.map_cons, firstUse_cons, h, ih]

/-- **The next use of a bit depends only on the labels and supports.** -/
theorem nextUse_map_eq (P : List (L × α)) (f : α → I) (g : α → J)
    (h : ∀ a, supp (f a) = supp (g a)) (l : L) (q : Q) :
    nextUse (P.map fun x => (x.1, f x.2)) l q = nextUse (P.map fun x => (x.1, g x.2)) l q := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    simp only [List.map_cons, nextUse, ih, firstUse_map_eq P f g h]

omit [HasSupp I Q] [DecidableEq Q] in
/-- **The time step of a location depends only on the labels.** -/
theorem lpos_map {β : Type} (P : List (L × α)) (f : L × α → β) (l : L) :
    lpos (P.map fun x => (x.1, f x)) l = lpos P l := by
  induction P with
  | nil => rfl
  | cons x P ih => simp only [List.map_cons, lpos, ih]

end Map

end BitTower

namespace CSSTower

open BitTower

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out)

/-! ### Switched choices -/

/-- **Choices followed by placeholders and switches** (in AGP's gadgets the switch is the rest of
the verified ancilla, `AGP.Compile.siteLoc_ec_switch`): for every choice made after a location
`l`, the attempts have the length of the slot, the slot and the attempts have distinct qubits, the
next use after `l` of a qubit of an attempt is a wait on it after which it is not used (its
placeholder), and the next use after `l` of a qubit of the slot is a wait on it (its switch). -/
def IsSwitched : Prop :=
  ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1,
    (∀ i, (g.blk i).length = g.slot.length) ∧
    (g.slot ++ (List.finRange (g.N + 1)).flatMap g.blk).Nodup ∧
    (∀ i, ∀ a ∈ g.blk i, ∃ j, nextUse (skel C.prog) x.1 a = some j ∧ (j, Op.wait a) ∈ C.prog ∧
      nextUse (skel C.prog) j a = none) ∧
    (∀ s ∈ g.slot, ∃ j, nextUse (skel C.prog) x.1 s = some j ∧ (j, Op.wait s) ∈ C.prog)

/-! ### The skeleton of the switches -/

/-- **The qubits of the attempts routed into the location `j`**: for every choice made after a
location `l` and every qubit `s` of its slot whose next use after `l` is `j`, the qubits at the
position of `s` in all the attempts. -/
def routedIn (j : C.L) : List C.Q :=
  C.prog.flatMap fun x => (C.sel x.1).flatMap fun g =>
    (List.finRange (g.N + 1)).flatMap fun i =>
      ((g.slot.zip (g.blk i)).filter fun p => nextUse (skel C.prog) x.1 p.1 = some j).map
        Prod.snd

/-- **Whether the location `j` is a placeholder**: the next use, after a choice, of a qubit of
one of its attempts. -/
def isPlaceholder (j : C.L) : Bool :=
  C.prog.any fun x => (C.sel x.1).any fun g => (List.finRange (g.N + 1)).any fun i =>
    (g.blk i).any fun a => nextUse (skel C.prog) x.1 a = some j

/-- The qubits of a location in the skeleton of the switches: none for a placeholder; those of
its operation and those of the attempts routed into it otherwise. -/
def suppS (x : C.L × Op C.Q) : List C.Q :=
  if C.isPlaceholder x.1 then [] else x.2.supp ++ C.routedIn x.1

/-- **The skeleton of the switches**: the locations of `C` in order, a switch also acting on the
qubits of the attempts at its position, and a placeholder on nothing. -/
def skelS : List (C.L × List C.Q) :=
  C.prog.map fun x => (x.1, C.suppS x)

theorem map_fst_skelS : C.skelS.map Prod.fst = C.prog.map Prod.fst := by
  simp [skelS, Function.comp_def]

theorem nodup_skelS : (C.skelS.map Prod.fst).Nodup := by
  rw [map_fst_skelS]
  exact C.nodup

/-- The time step of a location in the skeleton of the switches is its time step in `C`. -/
theorem lpos_skelS (l : C.L) : lpos C.skelS l = lpos (skel C.prog) l := by
  have h1 : lpos C.skelS l = lpos C.prog l := lpos_map C.prog (fun x => C.suppS x) l
  have h2 : lpos (skel C.prog) l = lpos C.prog l := lpos_map C.prog (fun x => x.2.toBit) l
  rw [h1, h2]

/-- The links of `C`. -/
abbrev Link : Type := BitTower.Link (skel C.prog)

/-- **The location a link enters**: the next use of its qubit in the skeleton of the switches
(the location it enters in `C` if there is none). -/
def consS (k : C.Link) : C.L :=
  (nextUse C.skelS k.val.1 k.val.2).getD k.cons

/-- A link goes forward in time in the wiring of the switches. -/
theorem lpos_lt_consS (k : C.Link) :
    lpos (skel C.prog) k.val.1 < lpos (skel C.prog) (C.consS k) := by
  unfold consS
  cases h : nextUse C.skelS k.val.1 k.val.2 with
  | none => exact lpos_lt_of_nextUse C.toCircuit.nodup_skel k.nextUse_eq
  | some j =>
    have := lpos_lt_of_nextUse C.nodup_skelS h
    rwa [lpos_skelS, lpos_skelS] at this

/-- **The wiring of a circuit with selected attempts** (`DagExRec.Wiring`): the links of `C`,
each from the location before it to the next use of its qubit in the skeleton of the switches. The
link of a qubit of an attempt into its placeholder enters the switch of its position instead. -/
def wiringS : DagExRec.Wiring C.L C.Link where
  prod k := k.val.1
  cons := C.consS
  rk := lpos (skel C.prog)
  rk_lt := C.lpos_lt_consS
  depth := (skel C.prog).length + 1
  rk_lt_depth j := Nat.lt_succ_of_le (lpos_le_length _ j)

@[simp]
theorem wiringS_prod (k : C.Link) : C.wiringS.prod k = k.val.1 :=
  rfl

@[simp]
theorem wiringS_cons (k : C.Link) : C.wiringS.cons k = C.consS k :=
  rfl

/-- A location that is not a placeholder acts in the skeleton of the switches on the qubits of
its operation. -/
theorem subset_suppS {x : C.L × Op C.Q} (hx : C.isPlaceholder x.1 = false) :
    x.2.supp ⊆ C.suppS x := by
  intro q hq
  simp [suppS, hx, hq]

end SelectCircuit

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- Without choices no attempt is routed. -/
theorem routedIn_toSelect (j : C.L) : C.toSelect.routedIn j = [] := by
  simp [SelectCircuit.routedIn, toSelect]

/-- Without choices there is no placeholder. -/
theorem isPlaceholder_toSelect (j : C.L) : C.toSelect.isPlaceholder j = false := by
  simp [SelectCircuit.isPlaceholder, toSelect]

/-- Without choices the circuit is switched. -/
theorem isSwitched_toSelect : C.toSelect.IsSwitched := by
  intro x _ g hg
  cases hg

/-- **Without choices the skeleton of the switches is that of the circuit**: every location acts
on the qubits of its operation. -/
theorem skelS_toSelect :
    C.toSelect.skelS = C.toSelect.prog.map fun x => (x.1, x.2.supp) := by
  refine List.map_congr_left fun x _ => ?_
  have h1 := C.isPlaceholder_toSelect x.1
  have h2 := C.routedIn_toSelect x.1
  simp only [SelectCircuit.suppS, h1, h2, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- Without choices a link enters the location it enters in the circuit. -/
theorem consS_toSelect (k : C.toSelect.Link) : C.toSelect.consS k = k.cons := by
  have h : nextUse C.toSelect.skelS k.val.1 k.val.2 = some k.cons := by
    rw [skelS_toSelect, ← k.nextUse_eq]
    exact nextUse_map_eq C.prog (fun op => op.supp) (fun op => op.toBit)
      (fun op => (Op.supp_toBit op).symm) _ _
  simp [SelectCircuit.consS, h]

/-- **Without choices the wiring is that of the circuit.** -/
theorem wiringS_toSelect :
    (C.toSelect.wiringS : DagExRec.Wiring C.L (BitTower.Link (skel C.prog))) = C.wiring := by
  unfold SelectCircuit.wiringS
  congr 1
  funext k
  exact C.consS_toSelect k

end Circuit

end CSSTower
