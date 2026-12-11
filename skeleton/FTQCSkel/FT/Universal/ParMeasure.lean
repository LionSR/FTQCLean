/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.GateSet
import FTQCLean.FT.ExRec.HilbertMemoryCompile

/-!
# Ideal circuits with intermediate measurements and classically controlled gates

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.1 and
Definition 10.1 (item 5): a circuit may measure qubits before its end, and the outcomes, after
a classical computation that is not counted, may decide which gates are applied later.

An ideal circuit of this kind (`MCircuit`) is a list of instructions on a register `ι` with
record slots `R`:

* `MInstr.gate g e s`: the gate `V g b` on the qubits `e`, where `b` is the content of the
  record slots `s`;
* `MInstr.meas q s`: the measurement of the qubit `q` in the computational basis, the outcome
  written into the slot `s`; every slot is written at most once, and holds `0` until then.

At the end every qubit is measured. The outcome law `mLaw` is that of the final measurement
together with the records. It is defined by the unnormalised branches of the state: one vector
for every content of the records.

The principle of deferred measurement turns such a circuit into a circuit of unitary gates on
the register `ι ⊕ R`, one qubit for every record slot: a measurement becomes a `CNOT` onto
the qubit of its slot, a controlled gate becomes the unitary `∑_b V g b ⊗ |b⟩⟨b|`. Its
measurement distribution on `|0…0⟩` is the outcome law of the circuit
(`mLaw_eq_gateSetLaw`), so the threshold theorem for unitary circuits followed by
measurements applies to it.

**Scope restriction:** the gates and their classical controls come from a finite family, each
gate reading finitely many record slots; the classical computation between an outcome and the
gates it controls is the dependence of `V g b` on `b`.

## Main definitions

* `MInstr`, `MCircuit`, `mLaw`: the circuits and their outcome law.
* `ctrlMat`, `ctrlU`, `cnotU`, `deferU`, `defer`: the deferred circuit.

## Main statements

* `ctrlMat_mem_unitaryGroup`, `embMat_ctrlMat_mulVec`, `embMat_cnot_mulVec`.
* `mLaw_eq_gateSetLaw`: the principle of deferred measurement.
-/

open Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open MagicRealize CompilingBudget MemEC

/-- **An instruction of an ideal circuit with measurements**, for gates `g` acting on `κ g`
qubits and reading `lam g` record slots, on the register `ι` with the record slots `R`. -/
inductive MInstr {G : Type} (κ lam : G → Type) (ι R : Type) : Type
  /-- The gate `g` on the qubits `e`, controlled by the record slots `s`. -/
  | gate (g : G) (e : κ g ↪ ι) (s : lam g ↪ R)
  /-- The measurement of the qubit `q`, the outcome written into the slot `s`. -/
  | meas (q : ι) (s : R)

/-- The record slot an instruction writes. -/
def MInstr.slot {G : Type} {κ lam : G → Type} {ι R : Type} : MInstr κ lam ι R → Option R
  | .gate _ _ _ => none
  | .meas _ s => some s

/-- **An ideal circuit with intermediate measurements and classically controlled gates**
(Definition 10.1, item 5): a list of instructions in which every record slot is written at
most once. -/
structure MCircuit {G : Type} (κ lam : G → Type) (ι R : Type) where
  /-- The instructions, in the order in which they act. -/
  instrs : List (MInstr κ lam ι R)
  /-- Every record slot is written at most once. -/
  nodup : (instrs.filterMap MInstr.slot).Nodup

/-! ### The controlled gates of the deferred circuit -/

section Ctrl

variable {K Λ : Type} [Fintype K] [DecidableEq K] [Fintype Λ] [DecidableEq Λ]

/-- **A gate controlled by qubits**: `∑_b V b ⊗ |b⟩⟨b|` on the qubits `K` of the gate and the
control qubits `Λ`. -/
noncomputable def ctrlMat (V : (Λ → F2) → Matrix.unitaryGroup (K → F2) ℂ) :
    Matrix (K ⊕ Λ → F2) (K ⊕ Λ → F2) ℂ :=
  Matrix.of fun x y =>
    if (fun a => x (.inr a)) = fun a => y (.inr a) then
      (V fun a => x (.inr a)).val (fun k => x (.inl k)) (fun k => y (.inl k))
    else 0

-- SKEL unit=g10.par_measure size=M route=block diagonal in the control; each block is unitary
/-- A gate controlled by qubits is unitary. -/
theorem ctrlMat_mem_unitaryGroup (V : (Λ → F2) → Matrix.unitaryGroup (K → F2) ℂ) :
    ctrlMat V ∈ Matrix.unitaryGroup (K ⊕ Λ → F2) ℂ := by
  sorry

/-- A gate controlled by qubits, as a unitary. -/
noncomputable def ctrlU (V : (Λ → F2) → Matrix.unitaryGroup (K → F2) ℂ) :
    Matrix.unitaryGroup (K ⊕ Λ → F2) ℂ :=
  ⟨ctrlMat V, ctrlMat_mem_unitaryGroup V⟩

end Ctrl

/-- The `CNOT` from the first to the second of two qubits. -/
noncomputable def cnotU : Matrix.unitaryGroup (Unit ⊕ Unit → F2) ℂ :=
  ⟨cxQ (Sum.inl ()) (Sum.inr ()), Matrix.mem_unitaryGroup_iff'.2 (cxQ_unitary Sum.inl_ne_inr)⟩

/-- One qubit of a register, as an embedding. -/
def unitEmb {α : Type} (a : α) : Unit ↪ α :=
  ⟨fun _ => a, fun _ _ _ => rfl⟩

variable {G : Type} {κ lam : G → Type}

/-- **The qubits of a gate of the deferred circuit**: two for the `CNOT` of a measurement, the
qubits and the controls for a controlled gate. -/
def dκ (κ lam : G → Type) : Option G → Type
  | none => Unit ⊕ Unit
  | some g => κ g ⊕ lam g

instance [∀ g, Fintype (κ g)] [∀ g, Fintype (lam g)] : ∀ o, Fintype (dκ κ lam o)
  | none => inferInstanceAs (Fintype (Unit ⊕ Unit))
  | some g => inferInstanceAs (Fintype (κ g ⊕ lam g))

instance [∀ g, DecidableEq (κ g)] [∀ g, DecidableEq (lam g)] : ∀ o, DecidableEq (dκ κ lam o)
  | none => inferInstanceAs (DecidableEq (Unit ⊕ Unit))
  | some g => inferInstanceAs (DecidableEq (κ g ⊕ lam g))

instance [∀ g, Nonempty (κ g)] : ∀ o, Nonempty (dκ κ lam o)
  | none => inferInstanceAs (Nonempty (Unit ⊕ Unit))
  | some g => inferInstanceAs (Nonempty (κ g ⊕ lam g))

variable [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Fintype (lam g)]
  [∀ g, DecidableEq (lam g)]

/-- **The gates of the deferred circuit**: the `CNOT`, and the gates of the family controlled
by qubits. -/
noncomputable def deferU (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∀ o, Matrix.unitaryGroup (dκ κ lam o → F2) ℂ
  | none => cnotU
  | some g => ctrlU (V g)

variable {ι R : Type}

/-- **The deferred instruction** on the register `ι ⊕ R`: the controlled gate on its qubits
and the qubits of its slots, or the `CNOT` from the measured qubit to the qubit of the slot. -/
def defer : MInstr κ lam ι R → Σ o : Option G, dκ κ lam o ↪ ι ⊕ R
  | .gate g e s => ⟨some g, e.sumMap s⟩
  | .meas q s => ⟨none, (unitEmb q).sumMap (unitEmb s)⟩

/-! ### The outcome law -/

variable [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- **One instruction on the branches**: `Ψ ρ` is the unnormalised state of the register on the
branch in which the records are `ρ`. A gate acts on every branch as the unitary selected by
the records; a measurement into the slot `s` sends the branch with `ρ s = 0` to the two
branches of its outcome. -/
noncomputable def mStep (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) :
    MInstr κ lam ι R → ((R → F2) → (ι → F2) → ℂ) → (R → F2) → (ι → F2) → ℂ
  | .gate g e s, Ψ => fun ρ =>
      CompilingEmbedded.embMat e (V g fun a => ρ (s a)).val *ᵥ Ψ ρ
  | .meas q s, Ψ => fun ρ x => if x q = ρ s then Ψ (Function.update ρ s 0) x else 0

/-- **The branches after a list of instructions**, from `|0…0⟩` with all records `0`. -/
noncomputable def mRun (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (MInstr κ lam ι R)) : (R → F2) → (ι → F2) → ℂ :=
  c.foldl (fun Ψ a => mStep V a Ψ) fun ρ x => if ρ = 0 ∧ x = 0 then 1 else 0

/-- **The outcome law of an ideal circuit with measurements**: the probability of the final
computational-basis measurement of the register together with the records. -/
noncomputable def mLaw (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (MInstr κ lam ι R)) (y : ι ⊕ R → F2) : ℝ :=
  ‖mRun V c (fun s => y (.inr s)) (fun q => y (.inl q))‖ ^ 2

omit [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Fintype (lam g)]
  [∀ g, DecidableEq (lam g)] in
-- SKEL unit=g10.par_measure size=M route=embMat_apply; the sum over y' reduces to the register part
/-- **A controlled gate of the deferred circuit acts on every branch of the records as the
selected gate.** -/
theorem embMat_ctrlMat_mulVec {K Λ : Type} [Fintype K] [DecidableEq K] [Fintype Λ]
    (e : K ↪ ι) (s : Λ ↪ R) (W : (Λ → F2) → Matrix.unitaryGroup (K → F2) ℂ)
    (Φ : (ι ⊕ R → F2) → ℂ) (y : ι ⊕ R → F2) :
    (CompilingEmbedded.embMat (e.sumMap s) (ctrlMat W) *ᵥ Φ) y =
      (CompilingEmbedded.embMat e (W fun a => y (.inr (s a))).val *ᵥ
        fun x => Φ (Sum.elim x fun r => y (.inr r))) fun q => y (.inl q) := by
  sorry

omit [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Fintype (lam g)]
  [∀ g, DecidableEq (lam g)] in
-- SKEL unit=g10.par_measure size=S route=embMat_apply, permM_apply; one term of the sum
/-- **The `CNOT` of a deferred measurement** adds the measured qubit to the qubit of the
slot. -/
theorem embMat_cnot_mulVec (q : ι) (s : R) (Φ : (ι ⊕ R → F2) → ℂ) (y : ι ⊕ R → F2) :
    (CompilingEmbedded.embMat ((unitEmb q).sumMap (unitEmb s)) cnotU.val *ᵥ Φ) y =
      Φ (Function.update y (.inr s) (y (.inr s) + y (.inl q))) := by
  sorry

-- SKEL unit=g10.par_measure size=L route=induction from the end; Ψ ρ x is the amplitude at (x, ρ)
/-- **The principle of deferred measurement**: the outcome law of an ideal circuit with
intermediate measurements and classically controlled gates is the measurement distribution on
`|0…0⟩` of the deferred circuit of unitary gates on the register and one qubit per record
slot. -/
theorem mLaw_eq_gateSetLaw (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : MCircuit κ lam ι R) :
    mLaw V c.instrs = gateSetLaw (deferU V) (c.instrs.map defer) := by
  sorry

end FProg

end MemTower

end HilbertMB
