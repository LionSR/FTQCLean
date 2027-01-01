/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.InjLevel
import FTQCLean.FT.Tower.Coherent.EntangledDistill
import FTQCLean.FT.Tower.Magic.CompiledDistilled

/-!
# Programs of the memory model from Clifford circuits with feed-forward

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.3.2 (the `π/8`
gadget), 13.4 and 13.5 (distillation and injection), read at the logical level of Theorem 10.4.

A Clifford circuit with causal feed-forward (`MTower.FCircuit`: preparations, `CNOT`s,
measurements, Hadamard gates, phase gates chosen on the record) is written as a circuit of the
memory model (`QSpec`: one classical slot per qubit, phase gates controlled by the memory, the
preparation of `|A⟩` as a location). Every measurement is copied by a `CNOT` onto a record qubit
of its own, which is measured, so that the memory keeps the whole record. The program starts with
a reset of every qubit: the preparation of `|A⟩` on the chosen qubits, of `|0⟩` on the others.

## Main declarations

* `HilbertMB.MemTower.QK.ck`, `runK`, `lawK`: the ideal run of a list of locations and its
  outcome distribution.
* `QSpec.ofList`: the circuit of a list of locations.
* `FProg.trOp`, `FProg.bodyKs`, `FProg.prog`: the program of a circuit with feed-forward.
* `FProg.Plain`: the circuits with feed-forward that the translation covers.
* `FProg.WQ`, `FProg.uProg`: the program of a Clifford + `T` word with `r` rounds of
  distillation.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

/-! ### Lists of locations -/

section Lists

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The ideal location as a memory-controlled instrument.** -/
noncomputable def QK.ck (a : QK Q) : CKFam (Q → F2) (Q → F2) :=
  ⟨a.op.gateK, a.op.upd⟩

/-- **The ideal run of a list of locations** on a classical-quantum state. -/
noncomputable def runK (ks : List (QK Q)) (ρ : (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) :
    (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ :=
  ks.foldl (fun σ a => a.ck.step σ) ρ

@[simp] theorem runK_nil (ρ : (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) : runK [] ρ = ρ := rfl

@[simp] theorem runK_cons (a : QK Q) (ks : List (QK Q))
    (ρ : (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) :
    runK (a :: ks) ρ = runK ks (a.ck.step ρ) := rfl

theorem runK_append (ks ks' : List (QK Q)) (ρ : (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) :
    runK (ks ++ ks') ρ = runK ks' (runK ks ρ) :=
  List.foldl_append

/-- **The outcome distribution of a classical-quantum state**: the register is read in the
computational basis and `read` is applied to the memory and the readout. -/
noncomputable def lawK {Out : Type} [DecidableEq Out] (read : (Q → F2) → (Q → F2) → Out)
    (ρ : (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) (o : Out) : ℝ :=
  ∑ m, ∑ x with read m x = o, (ρ m x x).re

/-- The idle location on `q₀`: the phase gate with exponent `0`. -/
def QK.idle (q₀ : Q) : QK Q :=
  .phase q₀ fun _ => 0

/-- The kinds of the circuit of a list: the list, then idle locations. -/
def kindOfList (q₀ : Q) (ks : List (QK Q)) (j : ℕ) : QK Q :=
  ks.getD j (QK.idle q₀)

omit [Fintype Q] [DecidableEq Q] in
theorem valid_kindOfList (q₀ : Q) {ks : List (QK Q)} (hv : ∀ a ∈ ks, a.Valid) (j : ℕ) :
    (kindOfList q₀ ks j).Valid := by
  unfold kindOfList
  by_cases h : j < ks.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hv _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    exact QK.valid_phase _ _

/-- **The circuit of a list of locations**: the locations of the list in order, followed by two
idle locations on `q₀`, on the input `|0…0⟩`. -/
noncomputable def QSpec.ofList {Out : Type} (q₀ : Q) (ks : List (QK Q))
    (hv : ∀ a ∈ ks, a.Valid) (read : (Q → F2) → (Q → F2) → Out) : QSpec Q ks.length Out where
  kind j := kindOfList q₀ ks j
  valid j := valid_kindOfList q₀ hv j
  input := Pi.single 0 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  read := read

/-- The reset of the qubit `q`: the preparation of `|A⟩` on the qubits of `J`, of `|0⟩` on the
others. -/
def resetK (J : Finset Q) (q : Q) : QK Q :=
  if q ∈ J then .inj q else .prep q

omit [Fintype Q] in
/-- The reset of `u` acts on `u` only. -/
theorem supp_resetK (J : Finset Q) (u : Q) : (resetK J u).supp = {u} := by
  unfold resetK
  split_ifs <;> rfl

/-- **The resets**: one for every qubit. -/
noncomputable def resetKs (J : Finset Q) : List (QK Q) :=
  (Finset.univ : Finset Q).toList.map (resetK J)

/-- The position of the reset of `q`. -/
noncomputable def resetLoc (q : Q) : ℕ :=
  (Finset.univ : Finset Q).toList.idxOf q

omit [DecidableEq Q] in
@[simp] theorem length_resetKs [DecidableEq Q] (J : Finset Q) :
    (resetKs J).length = Fintype.card Q := by
  simp [resetKs]

theorem resetLoc_lt (q : Q) : resetLoc q < Fintype.card Q := by
  have h : q ∈ (Finset.univ : Finset Q).toList := Finset.mem_toList.mpr (Finset.mem_univ q)
  simpa [resetLoc] using List.idxOf_lt_length_of_mem h

theorem valid_resetKs (J : Finset Q) : ∀ a ∈ resetKs J, a.Valid := by
  intro a ha
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp ha
  unfold resetK
  split_ifs
  · exact QK.valid_inj q
  · exact QK.valid_prep q

end Lists

/-! ### The program of a circuit with feed-forward -/

namespace FProg

open CSSTower MTower

variable {Out : Type} (A : FCircuit Out)

/-- **The qubits of the program**: the qubits of the circuit, a record qubit for every location,
and a spare qubit for the idle locations. -/
abbrev UQ : Type := A.C.Q ⊕ Option A.C.L

/-- **The record read in the memory**: the slots of the record qubits. -/
def recOf (m : UQ A → F2) (l : A.C.L) : Bool :=
  decide (m (.inr (some l)) = 1)

/-- **The locations of the memory model for one location of the circuit**: a measurement is
copied onto its record qubit, which is measured; a wait is a Hadamard gate if it has the Hadamard
flag, otherwise the phase gate `S` or `S†` when its phase flag holds on the record in the
memory. -/
def trOp (x : A.C.L × Op A.C.Q) : List (QK (UQ A)) :=
  match x.2 with
  | .prep q => [.prep (.inl q)]
  | .cnot a b _ => [.cx (.inl a) (.inl b)]
  | .meas q => [.cx (.inl q) (.inr (some x.1)), .measZ (.inr (some x.1))]
  | .wait q =>
    if A.had (fun _ => false) x.1 then [.had (.inl q)]
    else [.phase (.inl q) fun m =>
      if A.ph (recOf A m) x.1 then (if A.C.dg x.1 then 3 else 1) else 0]

/-- **The body of the program**: the locations of the circuit in order. -/
def bodyKs : List (QK (UQ A)) :=
  A.C.prog.flatMap (trOp A)

theorem valid_trOp (x : A.C.L × Op A.C.Q) : ∀ a ∈ trOp A x, a.Valid := by
  obtain ⟨l, op⟩ := x
  intro a ha
  cases op with
  | prep q =>
    obtain rfl : a = .prep (.inl q) := by simpa [trOp] using ha
    exact QK.valid_prep _
  | cnot c d h =>
    obtain rfl : a = .cx (.inl c) (.inl d) := by simpa [trOp] using ha
    exact QK.valid_cx fun e => h (Sum.inl_injective e)
  | meas q =>
    have ha' : a = .cx (.inl q) (.inr (some l)) ∨ a = .measZ (.inr (some l)) := by
      simpa [trOp] using ha
    rcases ha' with rfl | rfl
    · exact QK.valid_cx Sum.inl_ne_inr
    · exact QK.valid_measZ _
  | wait q =>
    simp only [trOp] at ha
    cases h : A.had (fun _ => false) l
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact QK.valid_phase _ _
    · simp only [h, ↓reduceIte] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact QK.valid_had _

theorem valid_bodyKs : ∀ a ∈ bodyKs A, a.Valid := by
  intro a ha
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp ha
  exact valid_trOp A x a hx

/-- **The locations of the program**: the reset of every qubit (`|A⟩` on the qubits `inl q`,
`q ∈ J`, `|0⟩` on the others), then the body. -/
noncomputable def progKs (J : Finset A.C.Q) : List (QK (UQ A)) :=
  resetKs (J.map ⟨Sum.inl, Sum.inl_injective⟩) ++ bodyKs A

theorem valid_progKs (J : Finset A.C.Q) : ∀ a ∈ progKs A J, a.Valid := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact valid_resetKs _ a h
  · exact valid_bodyKs A a h

/-- **The program of a circuit with feed-forward** whose qubits `J` start in `|A⟩` and the others
in `|0⟩`: its outcome is the readout of the circuit on the record in the memory. -/
noncomputable def prog (J : Finset A.C.Q) : QSpec (UQ A) (progKs A J).length Out :=
  QSpec.ofList (.inr none) (progKs A J) (valid_progKs A J) fun m _ => A.C.readout (recOf A m)

/-- **The circuits with feed-forward covered by the translation**: all preparations and
measurements in the `Z` basis, Hadamard flags independent of the record, and no phase flag on a
location with the Hadamard flag. -/
structure Plain : Prop where
  /-- Every location is in the `Z` basis. -/
  basis : ∀ l, A.C.basis l = false
  /-- The Hadamard flags do not depend on the record. -/
  had : ∀ κ l, A.had κ l = A.had (fun _ => false) l
  /-- A location with the Hadamard flag has no phase flag. -/
  excl : ∀ κ l, A.had (fun _ => false) l = true → A.ph κ l = false

/-- **A vector of the circuit on the qubits of the program**: the record qubits and the spare
qubit in `|0⟩`. -/
def liftQ (ψ : (A.C.Q → F2) → ℂ) (τ : UQ A → F2) : ℂ :=
  if τ ∘ Sum.inr = 0 then ψ (τ ∘ Sum.inl) else 0

end FProg

/-! ### The program of a Clifford + `T` word -/

namespace FProg

open CSSTower MTower MInj DistillTower MagicRealize CDist

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm]

/-- **The raw magic states of the composite** of a consumer `A` with a factory `F` on every magic
qubit: the leaves of the factories. -/
def leafSet (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) : Finset (comp A M F).C.Q :=
  Finset.univ.image (leafQ A M F)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The circuit with feed-forward of a Clifford + `T` word, each `T` gate by injection of a magic
state distilled by `r` rounds of the `15`-qubit code. -/
noncomputable abbrev wordCirc (gl : List (RGate ι)) (r : ℕ) : FCircuit (ι → F2) :=
  comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)

/-- **The qubits of the program of a Clifford + `T` word** with `r` rounds of distillation: the
register, the ancillas of the `π/8` gadgets, the qubits of the factories, the record qubits and
the spare qubit. -/
def WQ (gl : List (RGate ι)) (r : ℕ) : Type :=
  UQ (wordCirc gl r)

noncomputable instance (gl : List (RGate ι)) (r : ℕ) : Fintype (WQ gl r) :=
  inferInstanceAs (Fintype (UQ (wordCirc gl r)))

noncomputable instance (gl : List (RGate ι)) (r : ℕ) : DecidableEq (WQ gl r) :=
  inferInstanceAs (DecidableEq (UQ (wordCirc gl r)))

instance (gl : List (RGate ι)) (r : ℕ) : Nonempty (WQ gl r) :=
  ⟨(Sum.inr none : UQ (wordCirc gl r))⟩

/-- **The program of a Clifford + `T` word** (`H`, `T`, `T†`, `CNOT`) on the register `ι`, with
`r` rounds of distillation: the preparation of `|A⟩` on the raw magic states and of `|0⟩` on the
other qubits, the factories, the word with its `π/8` gadgets, and the `Z` measurement of the
register. It is `FProg.prog (wordCirc gl r) (leafSet …)` on the qubits `WQ gl r`. -/
noncomputable def uProg (gl : List (RGate ι)) (r : ℕ) :
    QSpec (WQ gl r)
      (progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length
      (ι → F2) :=
  prog (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))

theorem uProg_eq (gl : List (RGate ι)) (r : ℕ) :
    uProg gl r = prog (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)) :=
  rfl

end FProg

end MemTower

end HilbertMB
