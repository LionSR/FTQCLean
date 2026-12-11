/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MultiBlockSimulation

/-!
# Bit circuits: a circuit model of elementary locations for concatenation

The multi-level threshold theorem (Gottesman, Theorem 10.4 and Theorem 14.7, with the tower of
Definition 14.9) needs a class of circuits that is closed under the fault-tolerant simulation
`C ↦ FT(C)` of Definition 10.6: the locations of `FT(C)` must again be elementary locations of a
circuit of the same kind, so that `FT(FT(C))` can be formed. The Pauli-frame gadgets of
`FTQCLean.FT.FrameGadgets` and `FTQCLean.FT.ExRec` are abstract (an output frame and a set of
faulty locations per branch), so they supply one level only. This file defines a concrete class
of circuits of elementary locations, with its noise model, for which the concatenated simulation
of `FTQCLean.FT.Tower.Repetition` is again a circuit of the class.

## The model (the bit-flip model)

* **Locations.** A circuit acts on bits `Q` (qubits in the computational basis) and a perfectly
  reliable classical register `K`. Its elementary locations (`BitTower.Instr`) are: one-bit gates
  whose output may depend on the classical register (preparation of `|0⟩`, `X`, wait, classically
  controlled `X`, …: `Instr.prep`, `Instr.xGate`, `Instr.wait`, `Instr.ctrlX`), two-bit gates on
  two distinct bits (`Instr.cnot`, `Instr.swap`, and any map of two bits, such as `NAND`), and a
  non-destructive `Z` measurement into a register cell. A circuit is a list of locations with
  pairwise distinct labels of a finite type `L`, every label occurring (`BitTower.BitCircuit`).
  Classical processing (the controls, and the readout of the outcome from the final register) is
  noiseless, as in Gottesman's model (Section 10.1). All bits start in `|0⟩`.
* **Faults.** A faulty location (`BitTower.Instr.apply` with `some v`) outputs arbitrary bits on its
  support, and a faulty measurement in addition records an arbitrary bit. The realizations of a
  fault path `Φ` are all assignments of such arbitrary outputs to the locations of `Φ`, the other
  locations acting ideally (`BitTower.noisy`); an adversarial local stochastic noise
  (`AdvNoise`, Definition 14.1) chooses the fault path and the faulty outputs, even correlated.
* **Quantum and classical readings.** Classically, these are arbitrary circuits of one- and
  two-bit gates with classical feedback (universal, with `NAND`), with noisy gates and wires
  (von Neumann's setting). Quantumly, on computational basis states, the reversible ones are the
  quantum circuits of `|0⟩` preparations, `X`, `CNOT`, `SWAP`, classically controlled `X`s and
  `Z` measurements, and the faults are those that map computational basis states to computational
  basis states (bit flips, resets and measurement errors, combined arbitrarily). This is the
  restriction of the bit-flip model, and it is explicit: phase errors, faults creating
  superpositions and gates on more than two bits (`Toffoli`) are not covered.

## The wiring

The *links* of a circuit (`BitTower.Link`) are the pieces of wire of a bit between a location and
the next location acting on that bit (`BitTower.nextUse`); a bit that is not used again has no
outgoing link. `BitTower.wiring` is the circuit graph as a `DagExRec.Wiring`, so that the
extended rectangles, Procedure 14.1 and the disjoint witnesses of `FTQCLean.FT.ExRec.MultiBlock`
apply verbatim. Every location has at most two incoming and two outgoing links
(`BitTower.deg_wiring_le`).

## Main definitions

* `BitTower.Instr`, `BitTower.Instr.apply`, `BitTower.run`: locations and their semantics.
* `BitTower.firstUse`, `BitTower.nextUse`, `BitTower.outs`, `BitTower.Link`, `BitTower.wiring`.
* `BitTower.BitCircuit`: a circuit of the class, with its readout.
* `BitTower.noisy`: the circuit as a `NoisyCircuit`.

## Main statements

* `BitTower.lpos_lt_of_nextUse`: links go forward in time.
* `BitTower.link_eq_of_cons_eq`: a location has at most one incoming link per bit.
* `BitTower.deg_wiring_le`: every location has at most four links.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1 (the model of locations), Definitions 10.2, 10.6, 14.1, 14.2 and
Section 14.7.
-/

open Finset

namespace BitTower

/-! ### Elementary locations and their semantics -/

/-- **An elementary location** of a bit circuit on the bits `Q` with the classical register `K`:
a one-bit gate whose output may depend on the classical register (preparation of `|0⟩`, `X`,
wait, classically controlled `X`, …), a two-bit gate on two distinct bits (`CNOT`, `SWAP`, …,
and in the classical reading any map of two bits, such as `NAND`), and a non-destructive `Z`
measurement of a bit into a register cell. -/
inductive Instr (Q K : Type) where
  /-- The one-bit gate on `q`: its new value is `f r b`, for the register `r` and its old value
  `b`. -/
  | gate (q : Q) (f : (K → Bool) → Bool → Bool)
  /-- The two-bit gate on the distinct bits `a` and `b`: their new values are `g (x a) (x b)`. -/
  | gate2 (a b : Q) (h : a ≠ b) (g : Bool → Bool → Bool × Bool)
  /-- The `Z` measurement of `q`, recorded in the cell `c`. -/
  | meas (q : Q) (c : K)

/-- The faulty output of a location: the bits it outputs on its (at most two) bits, the second
one being the recorded bit for a measurement. -/
abbrev Fault : Type := Bool × Bool

/-- The state of a bit circuit: the bits and the classical register. -/
@[ext]
structure St (Q K : Type) where
  /-- The bits. -/
  x : Q → Bool
  /-- The classical register. -/
  r : K → Bool

/-- The initial state: all bits in `|0⟩`, the register cleared. -/
def St.init {Q K : Type} : St Q K :=
  ⟨fun _ => false, fun _ => false⟩

namespace Instr

variable {Q K : Type}

/-- **Preparation** of `|0⟩`. -/
def prep (q : Q) : Instr Q K :=
  gate q fun _ _ => false

/-- **The `X` gate.** -/
def xGate (q : Q) : Instr Q K :=
  gate q fun _ b => !b

/-- **The wait location.** -/
def wait (q : Q) : Instr Q K :=
  gate q fun _ b => b

/-- **The classically controlled `X`**, applied when the control `f` of the register holds. -/
def ctrlX (q : Q) (f : (K → Bool) → Bool) : Instr Q K :=
  gate q fun r b => xor b (f r)

/-- **The `CNOT`** with control `a` and target `b`. -/
def cnot (a b : Q) (h : a ≠ b) : Instr Q K :=
  gate2 a b h fun x y => (x, xor y x)

/-- **The `SWAP`** of `a` and `b`. -/
def swap (a b : Q) (h : a ≠ b) : Instr Q K :=
  gate2 a b h fun x y => (y, x)

/-- The bits the location acts on. -/
def supp : Instr Q K → List Q
  | gate q _ => [q]
  | gate2 a b _ _ => [a, b]
  | meas q _ => [q]

theorem supp_nodup (ins : Instr Q K) : ins.supp.Nodup := by
  cases ins with
  | gate2 a b h g => simp [supp, h]
  | _ => simp [supp]

theorem length_supp_le (ins : Instr Q K) : ins.supp.length ≤ 2 := by
  cases ins <;> simp [supp]

section Bits

variable [DecidableEq Q]

/-- The ideal action on the bits, the classical register being `r`. -/
def qact : Instr Q K → (K → Bool) → (Q → Bool) → Q → Bool
  | gate q f, r, x => Function.update x q (f r (x q))
  | gate2 a b _ g, _, x =>
    Function.update (Function.update x a (g (x a) (x b)).1) b (g (x a) (x b)).2
  | meas _ _, _, x => x

/-- The action of the faulty location on the bits: arbitrary outputs on its support. -/
def qfault : Instr Q K → Fault → (Q → Bool) → Q → Bool
  | gate q _, v, x => Function.update x q v.1
  | gate2 a b _ _, v, x => Function.update (Function.update x a v.1) b v.2
  | meas q _, v, x => Function.update x q v.1

theorem qact_of_notMem {ins : Instr Q K} {q : Q} (h : q ∉ ins.supp) (r : K → Bool)
    (x : Q → Bool) : ins.qact r x q = x q := by
  cases ins <;> simp_all [supp, qact]

theorem qfault_of_notMem {ins : Instr Q K} {q : Q} (h : q ∉ ins.supp) (v : Fault)
    (x : Q → Bool) : ins.qfault v x q = x q := by
  cases ins <;> simp_all [supp, qfault]

/-- The ideal action on a bit of the support depends only on the bits of the support. -/
theorem qact_congr {ins : Instr Q K} {q : Q} (hq : q ∈ ins.supp) (r : K → Bool)
    {x y : Q → Bool} (h : ∀ q' ∈ ins.supp, x q' = y q') : ins.qact r x q = ins.qact r y q := by
  cases ins with
  | gate q₀ f => simp_all [supp, qact]
  | gate2 a b hab g =>
    simp only [supp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hq h
    simp only [qact, Function.update_apply]
    rcases hq with rfl | rfl <;> simp [h.1, h.2]
  | meas q₀ c₀ => simp_all [supp, qact]

end Bits

section Register

variable [DecidableEq K]

/-- The ideal action on the register: a measurement records its bit. -/
def ract : Instr Q K → (Q → Bool) → (K → Bool) → K → Bool
  | meas q c, x, r => Function.update r c (x q)
  | _, _, r => r

/-- The action of the faulty location on the register: a faulty measurement records an arbitrary
bit. -/
def rfault : Instr Q K → Fault → (K → Bool) → K → Bool
  | meas _ c, v, r => Function.update r c v.2
  | _, _, r => r

end Register

variable [DecidableEq Q] [DecidableEq K]

/-- The location with the classical register `rc` read by its gate given, ideal (`none`) or
faulty with the outputs `v` (`some v`). -/
def applyC (ins : Instr Q K) : Option Fault → (K → Bool) → St Q K → St Q K
  | none, rc, s => ⟨ins.qact rc s.x, ins.ract s.x s.r⟩
  | some v, _, s => ⟨ins.qfault v s.x, ins.rfault v s.r⟩

/-- **The semantics of a location**, ideal (`none`) or faulty (`some v`). -/
def apply (ins : Instr Q K) (o : Option Fault) (s : St Q K) : St Q K :=
  ins.applyC o s.r s

theorem applyC_x_of_notMem {ins : Instr Q K} {q : Q} (h : q ∉ ins.supp) (o : Option Fault)
    (rc : K → Bool) (s : St Q K) : (ins.applyC o rc s).x q = s.x q := by
  cases o with
  | none => exact qact_of_notMem h rc s.x
  | some v => exact qfault_of_notMem h v s.x

end Instr

/-! ### Circuits as lists of labelled locations -/

section Lists

variable {Q K L : Type} [DecidableEq Q] [DecidableEq K]

/-- **The run of a circuit**: the locations act in order, the location labelled `l` with the
fault `F l` (`none` when it is not faulty). -/
def run (P : List (L × Instr Q K)) (F : L → Option Fault) (s : St Q K) : St Q K :=
  P.foldl (fun s x => x.2.apply (F x.1) s) s

@[simp]
theorem run_nil (F : L → Option Fault) (s : St Q K) : run [] F s = s := rfl

@[simp]
theorem run_cons (x : L × Instr Q K) (P : List (L × Instr Q K)) (F : L → Option Fault)
    (s : St Q K) : run (x :: P) F s = run P F (x.2.apply (F x.1) s) := rfl

theorem run_append (P P' : List (L × Instr Q K)) (F : L → Option Fault) (s : St Q K) :
    run (P ++ P') F s = run P' F (run P F s) := by
  simp [run, List.foldl_append]

/-- The run depends only on the faults of the labels of the circuit. -/
theorem run_congr {P : List (L × Instr Q K)} {F G : L → Option Fault}
    (h : ∀ x ∈ P, F x.1 = G x.1) (s : St Q K) : run P F s = run P G s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, run_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

end Lists

section Uses

variable {Q K L : Type} [DecidableEq Q] [DecidableEq L]

/-- The first location of `P` acting on the bit `q`. -/
def firstUse : List (L × Instr Q K) → Q → Option L
  | [], _ => none
  | (l, ins) :: P, q => if q ∈ ins.supp then some l else firstUse P q

/-- The next location acting on `q` after the location labelled `l`. -/
def nextUse : List (L × Instr Q K) → L → Q → Option L
  | [], _, _ => none
  | (l', _) :: P, l, q => if l' = l then firstUse P q else nextUse P l q

/-- The bits the location labelled `l` acts on (empty if there is no such location). -/
def outs : List (L × Instr Q K) → L → List Q
  | [], _ => []
  | (l', ins) :: P, l => if l' = l then ins.supp else outs P l

/-- The position of the label `l` in the circuit (its time step). -/
def lpos : List (L × Instr Q K) → L → ℕ
  | [], _ => 0
  | (l', _) :: P, l => if l' = l then 0 else lpos P l + 1

omit [DecidableEq L] in
@[simp]
theorem firstUse_cons (l : L) (ins : Instr Q K) (P : List (L × Instr Q K)) (q : Q) :
    firstUse ((l, ins) :: P) q = if q ∈ ins.supp then some l else firstUse P q := rfl

omit [DecidableEq Q] in
theorem lpos_le_length (P : List (L × Instr Q K)) (l : L) : lpos P l ≤ P.length := by
  induction P with
  | nil => simp [lpos]
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [lpos, List.length_cons]
    split_ifs <;> omega

omit [DecidableEq L] in
theorem mem_of_firstUse {P : List (L × Instr Q K)} {q : Q} {j : L} (h : firstUse P q = some j) :
    j ∈ P.map Prod.fst := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · simp [← Option.some_inj.mp h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_nextUse {P : List (L × Instr Q K)} {l : L} {q : Q} {j : L}
    (h : nextUse P l q = some j) : j ∈ P.map Prod.fst := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [nextUse] at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (mem_of_firstUse h)
    · exact List.mem_cons_of_mem _ (ih h)

omit [DecidableEq Q] in
theorem exists_of_mem_outs {P : List (L × Instr Q K)} {l : L} {q : Q} (h : q ∈ outs P l) :
    ∃ ins, (l, ins) ∈ P ∧ q ∈ ins.supp := by
  induction P with
  | nil => simp [outs] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [outs] at h
    split_ifs at h with hl
    · exact ⟨ins, by simp [hl], h⟩
    · obtain ⟨ins', h1, h2⟩ := ih h
      exact ⟨ins', List.mem_cons_of_mem _ h1, h2⟩

omit [DecidableEq Q] in
theorem mem_of_mem_outs {P : List (L × Instr Q K)} {l : L} {q : Q} (h : q ∈ outs P l) :
    l ∈ P.map Prod.fst := by
  obtain ⟨ins, h1, -⟩ := exists_of_mem_outs h
  exact List.mem_map.mpr ⟨_, h1, rfl⟩

omit [DecidableEq Q] in
theorem length_outs_le (P : List (L × Instr Q K)) (l : L) : (outs P l).length ≤ 2 := by
  induction P with
  | nil => simp [outs]
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [outs]
    split_ifs
    · exact ins.length_supp_le
    · exact ih

theorem nextUse_append {pre P : List (L × Instr Q K)} {l : L} (ins : Instr Q K)
    (hl : l ∉ pre.map Prod.fst) (q : Q) : nextUse (pre ++ (l, ins) :: P) l q = firstUse P q := by
  induction pre with
  | nil => simp [nextUse]
  | cons x pre ih =>
    obtain ⟨l', ins'⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, nextUse, ite_eq_right (Ne.symm hl.1)]
    exact ih hl.2

omit [DecidableEq Q] in
theorem outs_append {pre P : List (L × Instr Q K)} {l : L} (ins : Instr Q K)
    (hl : l ∉ pre.map Prod.fst) : outs (pre ++ (l, ins) :: P) l = ins.supp := by
  induction pre with
  | nil => simp [outs]
  | cons x pre ih =>
    obtain ⟨l', ins'⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, outs, ite_eq_right (Ne.symm hl.1)]
    exact ih hl.2

variable {P : List (L × Instr Q K)}

theorem mem_outs_of_firstUse (hP : (P.map Prod.fst).Nodup) {q : Q} {j : L}
    (h : firstUse P q = some j) : q ∈ outs P j := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · cases h
      simpa [outs] using hq
    · have hj := mem_of_firstUse h
      have hne : l' ≠ j := fun he => hP.1 (he ▸ hj)
      simp only [outs, ite_eq_right hne]
      exact ih hP.2 h

theorem mem_outs_of_nextUse (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} {j : L}
    (h : nextUse P l q = some j) : q ∈ outs P j := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [nextUse] at h
    have hj : j ∈ P.map Prod.fst := by
      split_ifs at h
      · exact mem_of_firstUse h
      · exact mem_of_nextUse h
    have hne : l' ≠ j := fun he => hP.1 (he ▸ hj)
    simp only [outs, ite_eq_right hne]
    split_ifs at h
    · exact mem_outs_of_firstUse hP.2 h
    · exact ih hP.2 h

/-- **Links go forward in time**: the next use of a bit comes after the location. -/
theorem lpos_lt_of_nextUse (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} {j : L}
    (h : nextUse P l q = some j) : lpos P l < lpos P j := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [nextUse] at h
    have hj : j ∈ P.map Prod.fst := by
      split_ifs at h
      · exact mem_of_firstUse h
      · exact mem_of_nextUse h
    have hne : l' ≠ j := fun he => hP.1 (he ▸ hj)
    simp only [lpos, ite_eq_right hne]
    split_ifs at h ⊢ with hl
    · omega
    · exact Nat.succ_lt_succ (ih hP.2 h)

/-- The first use of a bit comes no later than any use of it. -/
theorem lpos_firstUse_le (hP : (P.map Prod.fst).Nodup) {q : Q} {j l' : L}
    (h : firstUse P q = some j) (hl' : q ∈ outs P l') : lpos P j ≤ lpos P l' := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l₀, ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · cases h
      simp [lpos]
    · have hj := mem_of_firstUse h
      have hne : l₀ ≠ j := fun he => hP.1 (he ▸ hj)
      simp only [outs] at hl'
      split_ifs at hl' with h0
      · exact absurd hl' hq
      · simp only [lpos, ite_eq_right hne, ite_eq_right h0]
        exact Nat.succ_le_succ (ih hP.2 h hl')

/-- The next use of a bit after `l` comes no later than any later use of it. -/
theorem lpos_nextUse_le (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} {j l' : L}
    (h : nextUse P l q = some j) (hl' : q ∈ outs P l') (hlt : lpos P l < lpos P l') :
    lpos P j ≤ lpos P l' := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l₀, ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [nextUse] at h
    have hj : j ∈ P.map Prod.fst := by
      split_ifs at h
      · exact mem_of_firstUse h
      · exact mem_of_nextUse h
    have hne : l₀ ≠ j := fun he => hP.1 (he ▸ hj)
    by_cases h0 : l₀ = l'
    · simp only [lpos, ite_eq_left h0] at hlt
      omega
    simp only [outs, ite_eq_right h0] at hl'
    simp only [lpos, ite_eq_right hne, ite_eq_right h0] at hlt ⊢
    split_ifs at h hlt with hl
    · exact Nat.succ_le_succ (lpos_firstUse_le hP.2 h hl')
    · exact Nat.succ_le_succ (ih hP.2 h hl' (by omega))

omit [DecidableEq Q] in
theorem lpos_injOn {l l' : L} (hl : l ∈ P.map Prod.fst) (hl' : l' ∈ P.map Prod.fst)
    (h : lpos P l = lpos P l') : l = l' := by
  induction P with
  | nil => simp at hl
  | cons x P ih =>
    obtain ⟨l₀, ins⟩ := x
    simp only [List.map_cons, List.mem_cons] at hl hl'
    simp only [lpos] at h
    split_ifs at h with h1 h2 h2
    · exact h1.symm.trans h2
    · rcases hl with hl | hl
      · exact absurd hl.symm h1
      rcases hl' with hl' | hl'
      · exact absurd hl'.symm h2
      exact ih hl hl' (by omega)

end Uses

/-! ### Links and the wiring of a circuit -/

section Wiring

variable {Q K L : Type} [DecidableEq Q] [DecidableEq L]

/-- The pair `(l, q)` is a link: `q` is a bit of the location `l` and is used again later. -/
def IsLink (P : List (L × Instr Q K)) (p : L × Q) : Prop :=
  p.2 ∈ outs P p.1 ∧ (nextUse P p.1 p.2).isSome = true

instance (P : List (L × Instr Q K)) : DecidablePred (IsLink P) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **The links of a circuit**: the wire of the bit `q` from the location `l` to the next
location acting on `q`. In the fault-tolerant simulation an EC gadget sits on every link. -/
abbrev Link (P : List (L × Instr Q K)) : Type :=
  {p : L × Q // IsLink P p}

variable {P : List (L × Instr Q K)}

/-- The location consuming a link: the next use of its bit. -/
def Link.cons (k : Link P) : L :=
  (nextUse P k.val.1 k.val.2).get k.property.2

theorem Link.nextUse_eq (k : Link P) : nextUse P k.val.1 k.val.2 = some k.cons :=
  (Option.some_get _).symm

/-- **The wiring of a circuit** (`DagExRec.Wiring`): a link leaves the location `l` and enters
the next use of its bit; the time step of a location is its position. -/
def wiring (P : List (L × Instr Q K)) (hP : (P.map Prod.fst).Nodup) :
    DagExRec.Wiring L (Link P) where
  prod k := k.val.1
  cons k := k.cons
  rk := lpos P
  rk_lt k := lpos_lt_of_nextUse hP k.nextUse_eq
  depth := P.length + 1
  rk_lt_depth j := Nat.lt_succ_of_le (lpos_le_length P j)

@[simp]
theorem wiring_prod (hP : (P.map Prod.fst).Nodup) (k : Link P) : (wiring P hP).prod k = k.val.1 :=
  rfl

@[simp]
theorem wiring_cons (hP : (P.map Prod.fst).Nodup) (k : Link P) : (wiring P hP).cons k = k.cons :=
  rfl

/-- **A location has at most one incoming link per bit**: two links on the same bit entering the
same location are equal. -/
theorem link_eq_of_cons_eq (hP : (P.map Prod.fst).Nodup) {k k' : Link P}
    (hq : k.val.2 = k'.val.2) (hc : k.cons = k'.cons) : k = k' := by
  obtain ⟨⟨l, q⟩, hk⟩ := k
  obtain ⟨⟨l', q'⟩, hk'⟩ := k'
  simp only at hq
  subst hq
  set j := Link.cons ⟨(l', q), hk'⟩
  have h1 : nextUse P l q = some j := hc ▸ Link.nextUse_eq (P := P) ⟨(l, q), hk⟩
  have h2 : nextUse P l' q = some j := Link.nextUse_eq (P := P) ⟨(l', q), hk'⟩
  have ho : q ∈ outs P l := hk.1
  have ho' : q ∈ outs P l' := hk'.1
  have hll' : l = l' := by
    rcases lt_trichotomy (lpos P l) (lpos P l') with hlt | heq | hlt
    · have h3 : lpos P j ≤ lpos P l' := lpos_nextUse_le hP h1 ho' hlt
      have h4 : lpos P l' < lpos P j := lpos_lt_of_nextUse hP h2
      omega
    · exact lpos_injOn (mem_of_mem_outs ho) (mem_of_mem_outs ho') heq
    · have h3 : lpos P j ≤ lpos P l := lpos_nextUse_le hP h2 ho hlt
      have h4 : lpos P l < lpos P j := lpos_lt_of_nextUse hP h1
      omega
  subst hll'
  rfl

variable [Fintype Q] [Fintype L]

/-- **Every location has at most four links**: at most two incoming (one per bit) and two
outgoing. -/
theorem deg_wiring_le (hP : (P.map Prod.fst).Nodup) (j : L) : (wiring P hP).deg j ≤ 4 := by
  classical
  unfold DagExRec.Wiring.deg
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have hc : (univ.filter fun k : Link P => (wiring P hP).cons k = j).card ≤ 2 := by
    refine (card_le_card_of_injOn (fun k : Link P => k.val.2) (t := (outs P j).toFinset)
      (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans
        ((List.toFinset_card_le _).trans (length_outs_le P j))
    · have hk := (mem_filter.mp hk).2
      rw [wiring_cons] at hk
      rw [List.coe_toFinset]
      exact mem_outs_of_nextUse hP (hk ▸ k.nextUse_eq)
    · have hk := (mem_filter.mp hk).2
      have hk' := (mem_filter.mp hk').2
      rw [wiring_cons] at hk hk'
      exact link_eq_of_cons_eq hP h (hk.trans hk'.symm)
  have hp : (univ.filter fun k : Link P => (wiring P hP).prod k = j).card ≤ 2 := by
    refine (card_le_card_of_injOn (fun k : Link P => k.val.2) (t := (outs P j).toFinset)
      (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans
        ((List.toFinset_card_le _).trans (length_outs_le P j))
    · have hk := (mem_filter.mp hk).2
      rw [wiring_prod] at hk
      rw [List.coe_toFinset]
      exact hk ▸ k.property.1
    · have hk := (mem_filter.mp hk).2
      have hk' := (mem_filter.mp hk').2
      rw [wiring_prod] at hk hk'
      exact Subtype.ext (Prod.ext (hk.trans hk'.symm) h)
  omega

end Wiring

/-! ### Bit circuits and their noise -/

/-- **A bit circuit** with outcomes in `Out`: bits `Q`, a classical register `K`, a program of
locations with pairwise distinct labels of the finite type `L`, every label occurring, and a
noiseless classical readout of the outcome from the final register. -/
structure BitCircuit (Out : Type) where
  /-- The bits. -/
  Q : Type
  /-- The cells of the classical register. -/
  K : Type
  /-- The labels of the locations. -/
  L : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  [decEqK : DecidableEq K]
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  /-- The locations, in the order in which they act. -/
  prog : List (L × Instr Q K)
  /-- Distinct locations have distinct labels. -/
  nodup : (prog.map Prod.fst).Nodup
  /-- Every label is the label of a location. -/
  complete : ∀ l : L, l ∈ prog.map Prod.fst
  /-- The classical readout of the outcome. -/
  readout : (K → Bool) → Out

attribute [instance] BitCircuit.fintypeQ BitCircuit.decEqQ BitCircuit.decEqK
  BitCircuit.fintypeL BitCircuit.decEqL

namespace BitCircuit

variable {Out : Type}

/-- The number of locations of a bit circuit is the length of its program. -/
theorem card_L (C : BitCircuit Out) : Fintype.card C.L = C.prog.length := by
  classical
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup C.nodup, ← card_univ]
  congr 1
  ext l
  simp only [mem_univ, List.mem_toFinset, true_iff]
  exact C.complete l

/-- The wiring of a bit circuit. -/
abbrev wiring (C : BitCircuit Out) : DagExRec.Wiring C.L (Link C.prog) :=
  BitTower.wiring C.prog C.nodup

/-- The final state of a run with the faults `F`. -/
def final (C : BitCircuit Out) (F : C.L → Option Fault) : St C.Q C.K :=
  run C.prog F St.init

/-- The outcome of a run with the faults `F`. -/
def outcome (C : BitCircuit Out) (F : C.L → Option Fault) : Out :=
  C.readout (C.final F).r

/-- A choice of faulty outputs confined to the fault path `Φ`: the locations outside `Φ` are
ideal. -/
def Confined (C : BitCircuit Out) (Φ : Finset C.L) (F : C.L → Option Fault) : Prop :=
  ∀ l, l ∉ Φ → F l = none

end BitCircuit

variable {Out : Type} [Fintype Out] [DecidableEq Out]

open PauliFrame in
/-- **The noisy bit circuit**: a realization confined to the fault path `Φ` is an arbitrary
choice of faulty outputs at the locations of `Φ`, the other locations being ideal; its outcome is
the readout of the final register. The ideal outcome is the outcome without faults. -/
def noisy (C : BitCircuit Out) : NoisyCircuit C.L Out where
  Real Φ := {F : C.L → Option Fault // C.Confined Φ F}
  out F := pointDistOn (C.outcome F.val)
  ideal := pointDistOn (C.outcome fun _ => none)
  isProbDist_out _ := isProbDist_pointDistOn _
  isProbDist_ideal := isProbDist_pointDistOn _
  out_empty F := by
    have : F.val = fun _ => none := funext fun l => F.property l (notMem_empty l)
    change pointDistOn (C.outcome F.val) = _
    rw [this]

theorem noisy_out (C : BitCircuit Out) {Φ : Finset C.L} (F : (noisy C).Real Φ) :
    (noisy C).out F = PauliFrame.pointDistOn (C.outcome F.val) := rfl

theorem noisy_ideal (C : BitCircuit Out) :
    (noisy C).ideal = PauliFrame.pointDistOn (C.outcome fun _ => none) := rfl

end BitTower
