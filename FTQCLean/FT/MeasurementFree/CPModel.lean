/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.JointInput

/-!
# Circuits without intermediate measurements under CP faults: the model

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1
(replacing measurements and classical processing by quantum circuits; Figures 15.4, 15.5),
for the circuits with noiseless classical memory of the universal towers with block-local CP
faults (`HilbertMB.MemTower.QSpec`).

The measurement-free form of a circuit `A : QSpec Q n Out` acts on the qubits `Q` and on one
record qubit ("cell") per location, all cells starting in `|0⟩`. No location produces classical
information; all qubits and cells are measured in the computational basis after the last
location.

* A measurement of `q` at the location `j` is the unitary `∑ b, P_b ⊗ X^b` on `q` and the cell
  `j` (`P_b` the projector of the outcome `b`: a `CNOT` onto the cell for the `Z` measurement, a
  Hadamard followed by a `CNOT` for the `X` measurement).
* A gate chosen by the classical memory (a Pauli or a phase gate, an arbitrary function of the
  memory) is the gate controlled coherently by the cells: on the cell configuration `c` it is
  the gate selected by the memory `cellMem j c` the cells encode.
* Preparations are resets and the other gates are unchanged.

## Faults

A realization `QSpec.MFReal` gives every location a family of Kraus operators on the qubits,
their environments and the cell of the location, depending on the cells only through the
selected gate, block-local on the qubits of the location, and multiplied by an arbitrary phase
depending on the other cells (phase errors on the classical data, which the book notes are
harmless). Outside the fault path the family is the ideal location.

In this model the classical processing is not made fault tolerant. A cell is acted on at its own
location only and is otherwise a control: it carries no wait location, a controlled gate does not
flip its controls, and one controlled gate computes an arbitrary function of all cells. The book
replaces the classical processing by bounded gates on repetition-encoded bits that fail like any
other gate; that is the measurement-free threshold `MeasKit.threshold_gateSet`
(`FTQCLean.FT.MeasurementFree.General.Measured.ToMeasurementFree`) and `MFKit.threshold_adaptive`
(`FTQCLean.FT.MeasurementFree.General.Kit.Adaptive`).

## Main definitions

* `QK.MI`, `QK.bitOut`, `QK.outOf`, `QK.isMeas`, `QK.mfOp`, `mfFam`: the ideal location.
* `QSpec.cellMem`: the classical memory encoded by the cells.
* `QSpec.MFReal`, `MFReal.kraus`, `MFReal.state`, `MFReal.out`: realizations and their law.

## Main results

* `mfFam_tp`: the ideal measurement-free location is trace preserving.
* `MFReal.sum_kraus`, `MFReal.isProbDist_out`: every location of a realization is trace
  preserving on the qubits, the environments and the cells, and the outcome law is a probability
  distribution.
* `QSpec.exists_mfReal_empty`: a fault-free realization from every pure input state.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

variable {Q : Type}

namespace QK

/-- **The Kraus indices of the measurement-free form of a location**: the bit found for a
preparation (a reset), one operator for every other location, measurements included. -/
def MI : QK Q → Type
  | prep _ => F2
  | had _ => Unit
  | cx _ _ => Unit
  | measZ _ => Unit
  | measX _ => Unit
  | pauli _ _ => Unit
  | phase _ _ => Unit
  | inj _ => F2

instance instFintypeMI : ∀ a : QK Q, Fintype a.MI
  | prep _ => inferInstanceAs (Fintype F2)
  | had _ => inferInstanceAs (Fintype Unit)
  | cx _ _ => inferInstanceAs (Fintype Unit)
  | measZ _ => inferInstanceAs (Fintype Unit)
  | measX _ => inferInstanceAs (Fintype Unit)
  | pauli _ _ => inferInstanceAs (Fintype Unit)
  | phase _ _ => inferInstanceAs (Fintype Unit)
  | inj _ => inferInstanceAs (Fintype F2)

instance instDecEqMI : ∀ a : QK Q, DecidableEq a.MI
  | prep _ => inferInstanceAs (DecidableEq F2)
  | had _ => inferInstanceAs (DecidableEq Unit)
  | cx _ _ => inferInstanceAs (DecidableEq Unit)
  | measZ _ => inferInstanceAs (DecidableEq Unit)
  | measX _ => inferInstanceAs (DecidableEq Unit)
  | pauli _ _ => inferInstanceAs (DecidableEq Unit)
  | phase _ _ => inferInstanceAs (DecidableEq Unit)
  | inj _ => inferInstanceAs (DecidableEq F2)

/-- The location is a measurement. -/
def isMeas : QK Q → Bool
  | measZ _ => true
  | measX _ => true
  | _ => false

variable [DecidableEq Q]

/-- **The outcome encoded by the bit of a cell**: the bit itself for a measurement. -/
def bitOut : (a : QK Q) → F2 → a.op.O
  | prep _, b => b
  | had _, _ => ()
  | cx _ _, _ => ()
  | measZ _, b => b
  | measX _, b => b
  | pauli _ _, _ => ()
  | phase _ _, _ => ()
  | inj _, b => b

/-- **The outcome of a Kraus operator of the measurement-free location with the cell left in
`b`**: the bit of the cell for a measurement, the Kraus index otherwise. -/
def outOf : (a : QK Q) → a.MI → F2 → a.op.O
  | prep _, o, _ => o
  | had _, _, _ => ()
  | cx _ _, _, _ => ()
  | measZ _, _, b => b
  | measX _, _, b => b
  | pauli _ _, _, _ => ()
  | phase _ _, _, _ => ()
  | inj _, o, _ => o

/-- For a measurement the outcome is the bit of the cell. -/
theorem outOf_of_isMeas : ∀ (a : QK Q), a.isMeas = true → ∀ (i : a.MI) (b : F2),
    a.outOf i b = a.bitOut b
  | measZ _, _, _, _ => rfl
  | measX _, _, _, _ => rfl

/-- The memory does not record the outcome of a location that is not a measurement. -/
theorem upd_of_not_isMeas : ∀ (a : QK Q), a.isMeas = false → ∀ (m : Q → F2) (o o' : a.op.O),
    a.op.upd m o = a.op.upd m o'
  | prep _, _, _, _, _ => rfl
  | had _, _, _, _, _ => rfl
  | cx _ _, _, _, _, _ => rfl
  | pauli _ _, _, _, _, _ => rfl
  | phase _ _, _, _, _, _ => rfl
  | inj _, _, _, _, _ => rfl

/-- The memory after a location, read from the Kraus index and the bit of the cell, is the
memory read from the bit of the cell alone. -/
theorem upd_outOf (a : QK Q) (m : Q → F2) (i : a.MI) (b : F2) :
    a.op.upd m (a.outOf i b) = a.op.upd m (a.bitOut b) := by
  cases h : a.isMeas
  · exact a.upd_of_not_isMeas h m _ _
  · rw [a.outOf_of_isMeas h]

variable [Fintype Q]

/-- **The Kraus operators of the measurement-free form of a location** on the qubits and the
cell of the location, for the selected instrument `g`: for a measurement the unitary
`∑ b, g b ⊗ X^b` writing the outcome into the cell; otherwise `g` beside the untouched cell. -/
noncomputable def mfOp (a : QK Q) (g : a.op.O → Matrix (Q → F2) (Q → F2) ℂ) (i : a.MI) :
    Matrix ((Q → F2) × F2) ((Q → F2) × F2) ℂ :=
  if a.isMeas then ∑ b : F2, g (a.outOf i b) ⊗ₖ xzMat b 0 else g (a.outOf i 0) ⊗ₖ 1

end QK

variable [Fintype Q] [DecidableEq Q]

/-- **The measurement-free form of a location** as a family of Kraus operators on the qubits and
the cell of the location. -/
noncomputable def mfFam (a : QK Q) (g : a.op.O → Matrix (Q → F2) (Q → F2) ℂ) :
    KFam ((Q → F2) × F2) :=
  ⟨a.MI, a.mfOp g⟩

omit [Fintype Q] [DecidableEq Q] in
/-- The `Z`-measurement operators of two different outcomes have orthogonal ranges. -/
theorem hZ_conjTranspose_mul_of_ne {b b' : F2} (h : b ≠ b') :
    (SteaneCh.hZ b)ᴴ * SteaneCh.hZ b' = 0 := by
  ext a c
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b' with rfl | rfl
      <;>
    simp_all [Matrix.mul_apply, conjTranspose_apply, SteaneCh.hZ]

omit [Fintype Q] [DecidableEq Q] in
/-- The `X`-measurement operators of two different outcomes have orthogonal ranges. -/
theorem hX_conjTranspose_mul_of_ne {b b' : F2} (h : b ≠ b') :
    (SteaneCh.hX b)ᴴ * SteaneCh.hX b' = 0 := by
  rw [SteaneCh.hX_eq, SteaneCh.hX_eq, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (SteaneCh.hZ b)ᴴ,
    hZ_conjTranspose_mul_of_ne h, Matrix.zero_mul, Matrix.mul_zero]

/-- An operator on one qubit with orthogonal ranges placed on a register keeps them. -/
theorem place1_conjTranspose_mul_eq_zero (q : Q) {N N' : Matrix F2 F2 ℂ} (h : Nᴴ * N' = 0) :
    (BlockCode.place1 q N)ᴴ * BlockCode.place1 q N' = 0 := by
  rw [BlockCode.place1_conjTranspose, BlockCode.place1_mul, h,
    ← zero_smul ℂ (1 : Matrix F2 F2 ℂ), BlockCode.place1_smul, zero_smul]

omit [Fintype Q] [DecidableEq Q] in
/-- **A measurement writing its outcome into a cell is unitary**: for a family `g` with
orthogonal ranges and `∑ b, g b† g b = 1`, the operator `∑ b, g b ⊗ X^b` is unitary. -/
theorem conjTranspose_mul_sum_kronecker_pauliM {X : Type} [Fintype X] [DecidableEq X]
    (g : F2 → Matrix X X ℂ) (htp : ∑ b, (g b)ᴴ * g b = 1)
    (horth : ∀ b b', b ≠ b' → (g b)ᴴ * g b' = 0) :
    (∑ b, g b ⊗ₖ xzMat b 0)ᴴ * ∑ b, g b ⊗ₖ xzMat b 0 = 1 := by
  rw [conjTranspose_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, conjTranspose_kronecker, ← mul_kronecker_mul]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_eq_single b (fun b' _ hb' => by
    rw [horth b b' (Ne.symm hb'), zero_kronecker]) (by simp)]
  simp_rw [conjTranspose_xzMat_mul_self, ← KFam.sum_kronecker_left, htp, one_kronecker_one]

omit [Fintype Q] [DecidableEq Q] in
/-- A trace-preserving family beside an untouched system is trace preserving. -/
theorem sum_conjTranspose_mul_kronecker_one {X R O : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype O] (g : O → Matrix X X ℂ)
    (htp : ∑ o, (g o)ᴴ * g o = 1) :
    ∑ o, (g o ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (g o ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
  simp_rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
    ← KFam.sum_kronecker_left, htp, one_kronecker_one]

/-- **The measurement-free form of a location is trace preserving**; for a measurement, a gate
controlled by the memory, a Hadamard and a `CNOT` it is one unitary (`Valid` excludes a `CNOT`
of a qubit with itself). -/
theorem mfFam_tp (a : QK Q) (ha : a.Valid) (m : Q → F2) :
    ∑ i, ((mfFam a (a.op.gate m)).op i)ᴴ * (mfFam a (a.op.gate m)).op i = 1 := by
  have htp : ∑ o, (a.op.gate m o)ᴴ * a.op.gate m o = 1 := (QK.isProj_gateK a ha m).tp
  cases a with
  | measZ q =>
    exact (Fintype.sum_unique (ι := Unit) _).trans (conjTranspose_mul_sum_kronecker_pauliM _ htp
      fun b b' h => place1_conjTranspose_mul_eq_zero q (hZ_conjTranspose_mul_of_ne h))
  | measX q =>
    exact (Fintype.sum_unique (ι := Unit) _).trans (conjTranspose_mul_sum_kronecker_pauliM _ htp
      fun b b' h => place1_conjTranspose_mul_eq_zero q (hX_conjTranspose_mul_of_ne h))
  | _ => exact sum_conjTranspose_mul_kronecker_one _ htp

omit [Fintype Q] [DecidableEq Q] in
/-- A block of a Kronecker product with an operator on a cell: the entry of the cell operator
times the first factor. -/
theorem submatrix_kronecker_cell (M : Matrix (Q → F2) (Q → F2) ℂ) (P : Matrix F2 F2 ℂ)
    (b b' : F2) :
    (M ⊗ₖ P).submatrix (fun x => (x, b)) (fun x => (x, b')) = P b b' • M := by
  ext x x'
  simp [mul_comm]

omit [Fintype Q] in
/-- **The blocks of the measurement-free form of a location between two values of its cell** are
supported on the qubits on which the selected instrument is supported. -/
theorem isSupportedOn_mfOp_block (a : QK Q) {g : a.op.O → Matrix (Q → F2) (Q → F2) ℂ}
    {S : Finset Q} (hg : ∀ o, Matrix.IsSupportedOn (X := fun _ : Q => F2) (g o) S) (i : a.MI)
    (b b' : F2) :
    Matrix.IsSupportedOn (X := fun _ : Q => F2)
      ((a.mfOp g i).submatrix (fun x => (x, b)) (fun x => (x, b'))) S := by
  unfold QK.mfOp
  split_ifs
  · have h : (∑ c : F2, g (a.outOf i c) ⊗ₖ xzMat c 0).submatrix (fun x => (x, b))
        (fun x => (x, b')) = ∑ c : F2, xzMat c 0 b b' • g (a.outOf i c) := by
      ext x x'
      simp [Matrix.sum_apply, mul_comm]
    rw [h]
    exact Finset.sum_induction _ (fun M => Matrix.IsSupportedOn (X := fun _ : Q => F2) M S)
      (fun _ _ => Matrix.IsSupportedOn.add) (Matrix.IsSupportedOn.zero S)
      fun c _ => (hg _).smul _
  · rw [submatrix_kronecker_cell]
    exact (hg _).smul _

namespace QSpec

variable {n : ℕ} {Out : Type}

/-- **The classical memory encoded by the cells** before the location `t`: the memory of the
circuit after the locations before `t` have reported the bits of their cells. It depends on the
cells of the measurements before `t` only. -/
def cellMem (A : QSpec Q n Out) : ℕ → (Fin (n + 2) → F2) → Q → F2
  | 0, _ => 0
  | t + 1, c => if h : t < n + 2 then
      (A.kind ⟨t, h⟩).op.upd (A.cellMem t c) ((A.kind ⟨t, h⟩).bitOut (c ⟨t, h⟩))
    else A.cellMem t c

/-- **A realization of the measurement-free form of a circuit** with block-local CP faults
confined to the fault path `F` (Section 15.3.1 with Definitions 10.2, 10.3). The qubits and the
environments of the qubits start in an arbitrary joint state, the cells in `|0⟩`. The location
`j` applies the Kraus operators `op j g k` to the qubits, the cell `j` and the environments,
`g` being the instrument selected by the memory the cells encode; they act on the qubits of the
location, their environments and the cell `j` only, and are multiplied by the phase `ph j k` of
the other cells. Outside `F` the location is ideal: the measurement-free form of the selected
instrument times operators on the environment.

A cell is touched by its own location only (apart from phases); the faults of a controlled gate
depend on the cells through the selected gate only.

This is a structure of its own, not a case of the realizations of the coherent form of the circuit
in `CMCircuit.ViewRealization`: the distributions it gives are among those of the shared noise
model (`QSpec.exists_mfNoisy_ssubset`), and some distribution of the shared model has no realization
of this form (`QSpec.not_realizedIn_mfNoisy`). -/
structure MFReal (A : QSpec Q n Out) (F : Finset (Fin (n + 2))) : Type 1 where
  /-- The environment of a qubit. -/
  Eb : Type
  [instFintypeEb : Fintype Eb]
  [instDecEqEb : DecidableEq Eb]
  /-- The initial state of the qubits and the environments. -/
  init : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ
  init_psd : init.PosSemidef
  init_trace : init.trace = 1
  /-- The Kraus indices of each location. -/
  I : Fin (n + 2) → Type
  [instFintypeI : ∀ j, Fintype (I j)]
  [instDecEqI : ∀ j, DecidableEq (I j)]
  /-- The Kraus operators of the location `j` on the qubits, the cell `j` and the environments,
  given the selected instrument. -/
  op : ∀ j, ((A.kind j).op.O → Matrix (Q → F2) (Q → F2) ℂ) → I j →
    Matrix (((Q → F2) × F2) × (Q → Eb)) (((Q → F2) × F2) × (Q → Eb)) ℂ
  /-- The Kraus operator of the ideal location that a Kraus operator applies outside the fault
  path. -/
  lab : ∀ j, ((A.kind j).op.O → Matrix (Q → F2) (Q → F2) ℂ) → I j → (A.kind j).MI
  /-- The phase of the cells other than the cell `j`. -/
  ph : ∀ j, I j → (Fin (n + 2) → F2) → ℂ
  ph_norm : ∀ j k c, ‖ph j k c‖ = 1
  /-- Every location is trace preserving. -/
  tp : ∀ j m, ∑ k, (op j (A.circuit.gate j m) k)ᴴ * op j (A.circuit.gate j m) k = 1
  /-- Outside the fault path the locations are ideal. -/
  ideal : ∀ j ∉ F, ∀ m, IdealCM (mfFam (A.kind j) (A.circuit.gate j m))
    ⟨I j, op j (A.circuit.gate j m)⟩ (lab j (A.circuit.gate j m))
  /-- Every location acts on its qubits, their environments and its cell only. -/
  loc_local : ∀ j m k (b b' : F2), IsBlockLocal
    ((op j (A.circuit.gate j m) k).submatrix (fun p => ((p.1, b), p.2))
      (fun p => ((p.1, b'), p.2))) (A.layout.blk j)

attribute [instance] MFReal.instFintypeEb MFReal.instDecEqEb MFReal.instFintypeI
  MFReal.instDecEqI

namespace MFReal

variable {A : QSpec Q n Out} {F : Finset (Fin (n + 2))}

/-- The basis of the qubits, the environments and the cells. -/
abbrev Sp (r : A.MFReal F) : Type :=
  ((Q → F2) × (Q → r.Eb)) × (Fin (n + 2) → F2)

/-- **The Kraus operators of a location on the qubits, the environments and all cells**: on the
cell configuration `c` (the cell `j` aside) the operator of the instrument selected by the
memory the cells encode, times the phase of the other cells. -/
noncomputable def kraus (r : A.MFReal F) (j : Fin (n + 2)) (k : r.I j) :
    Matrix r.Sp r.Sp ℂ :=
  Matrix.of fun p p' => if ∀ i, i ≠ j → p.2 i = p'.2 i then
    r.ph j k (Function.update p'.2 j 0) *
      r.op j (A.circuit.gate j (A.cellMem j p'.2)) k ((p.1.1, p.2 j), p.1.2)
        ((p'.1.1, p'.2 j), p'.1.2)
  else 0

/-- **The state of the qubits, the environments and the cells** after the first `t` locations:
no classical record is kept. -/
noncomputable def state (r : A.MFReal F) : ℕ → Matrix r.Sp r.Sp ℂ
  | 0 => Matrix.of fun p p' => if p.2 = 0 ∧ p'.2 = 0 then r.init p.1 p'.1 else 0
  | t + 1 => if h : t < n + 2 then
      ∑ k, r.kraus ⟨t, h⟩ k * r.state t * (r.kraus ⟨t, h⟩ k)ᴴ
    else r.state t

/-- **The outcome distribution**: after the last location all qubits and cells are measured in
the computational basis, and the readout of the circuit is applied to the memory the cells
encode and to the qubits. -/
noncomputable def out [DecidableEq Out] (r : A.MFReal F) (o : Out) : ℝ :=
  ∑ p : r.Sp with A.read (A.cellMem (n + 2) p.2) p.1.1 = o, (r.state (n + 2) p p).re

/-- The environments are not empty. -/
theorem nonempty_env (r : A.MFReal F) : Nonempty (Q → r.Eb) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := r.init_trace
  simp [Matrix.trace] at h1

/-- The memory the cells encode before the location `j` does not depend on the cell `j`. -/
theorem cellMem_update_of_le (A : QSpec Q n Out) (t : ℕ) (j : Fin (n + 2)) (ht : t ≤ j.val)
    (c : Fin (n + 2) → F2) (b : F2) : A.cellMem t (Function.update c j b) = A.cellMem t c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < n + 2 := by omega
    have hne : (⟨t, hlt⟩ : Fin (n + 2)) ≠ j := fun h => by
      have := congrArg Fin.val h
      simp only at this
      omega
    simp only [cellMem, dite_eq_left hlt, ih (by omega), Function.update_of_ne hne]

omit [Fintype Q] [DecidableEq Q] in
/-- **A sum over the cell configurations supported on those agreeing with `c₀` off the cell
`j`** is a sum over the value of the cell `j`. -/
theorem sum_cells_eq_sum_update {M : Type*} [AddCommMonoid M] (j : Fin (n + 2))
    (c₀ : Fin (n + 2) → F2) (f : (Fin (n + 2) → F2) → M)
    (hf : ∀ c, ¬ (∀ i, i ≠ j → c i = c₀ i) → f c = 0) :
    ∑ c, f c = ∑ b : F2, f (Function.update c₀ j b) := by
  refine (Fintype.sum_of_injective (Function.update c₀ j) (Function.update_injective c₀ j) _ f
    (fun c hc => hf c fun h => hc ⟨c j, funext fun i => ?_⟩) fun _ => rfl).symm
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
  · rw [Function.update_of_ne hi, h i hi]

/-- Two cell configurations agreeing off the cell `j` encode the same memory before `j`. -/
theorem cellMem_eq_of_agree (j : Fin (n + 2)) {c c' : Fin (n + 2) → F2}
    (h : ∀ i, i ≠ j → c i = c' i) : A.cellMem j c' = A.cellMem j c := by
  have hc : c' = Function.update c j (c' j) := funext fun i => by
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
    · rw [Function.update_of_ne hi, h i hi]
  rw [hc, cellMem_update_of_le A j j le_rfl]

/-- **The Gram entries of a location on all cells**: between configurations of the cells
agreeing off the cell `j`, those of the location on the qubits, the cell `j` and the
environments; zero otherwise. -/
theorem conjTranspose_kraus_mul_kraus_apply (r : A.MFReal F) (j : Fin (n + 2)) (k : r.I j)
    (p p' : r.Sp) :
    ((r.kraus j k)ᴴ * r.kraus j k) p p' = if ∀ i, i ≠ j → p.2 i = p'.2 i then
      ((r.op j (A.circuit.gate j (A.cellMem j p.2)) k)ᴴ *
        r.op j (A.circuit.gate j (A.cellMem j p.2)) k) ((p.1.1, p.2 j), p.1.2)
          ((p'.1.1, p'.2 j), p'.1.2)
    else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hpp
  · have hc : Function.update p'.2 j 0 = Function.update p.2 j 0 := funext fun i => by
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, hpp i hi]
    have hph : star (r.ph j k (Function.update p.2 j 0)) * r.ph j k (Function.update p.2 j 0) =
        1 := by
      rw [Complex.star_def, Complex.conj_mul', r.ph_norm, Complex.ofReal_one, one_pow]
    have hR : ∀ g : ((Q → F2) × F2) × (Q → r.Eb) → ℂ,
        ∑ y, g y = ∑ a : (Q → F2) × (Q → r.Eb), ∑ b : F2, g ((a.1, b), a.2) := fun g => by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [Fintype.sum_prod_type, Matrix.mul_apply, hR]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_cells_eq_sum_update j p.2 _ fun c hc => by
      simp only [conjTranspose_apply, kraus, of_apply, ite_eq_right hc, star_zero, zero_mul]]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : ∀ i, i ≠ j → Function.update p.2 j b i = p.2 i := fun i hi =>
      Function.update_of_ne hi _ _
    have h2 : ∀ i, i ≠ j → Function.update p.2 j b i = p'.2 i := fun i hi =>
      (h1 i hi).trans (hpp i hi)
    simp only [conjTranspose_apply, kraus, of_apply, ite_eq_left h1, ite_eq_left h2,
      Function.update_self, hc, cellMem_eq_of_agree j hpp, star_mul']
    rw [mul_mul_mul_comm, hph, one_mul]
  · refine Finset.sum_eq_zero fun s _ => ?_
    simp only [conjTranspose_apply, kraus, of_apply]
    split_ifs with h1 h2
    · exact absurd (fun i hi => (h1 i hi).symm.trans (h2 i hi)) hpp
    · rw [mul_zero]
    · rw [star_zero, zero_mul]
    · rw [star_zero, zero_mul]

/-- **Every location is trace preserving on the qubits, the environments and the cells.** -/
theorem sum_kraus (r : A.MFReal F) (j : Fin (n + 2)) :
    ∑ k, (r.kraus j k)ᴴ * r.kraus j k = 1 := by
  ext p p'
  rw [Matrix.sum_apply]
  simp_rw [conjTranspose_kraus_mul_kraus_apply]
  split_ifs with hpp
  · rw [← Matrix.sum_apply, r.tp j (A.cellMem j p.2), Matrix.one_apply, Matrix.one_apply]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine Prod.ext (Prod.ext h1 h3) (funext fun i => ?_)
    by_cases hi : i = j
    · subst hi
      exact h2
    · exact hpp i hi
  · rw [Finset.sum_const_zero, Matrix.one_apply_ne fun h => hpp fun i _ => by rw [h]]

/-- The initial state is the initial state of the qubits and the environments beside the cells
in `|0⟩`. -/
theorem state_zero (r : A.MFReal F) :
    r.state 0 = r.init ⊗ₖ vecMulVec (Pi.single 0 1 : (Fin (n + 2) → F2) → ℂ)
      (star (Pi.single 0 1)) := by
  ext p p'
  simp only [state, of_apply, kroneckerMap_apply, vecMulVec_apply, Pi.star_apply,
    Pi.single_apply]
  split_ifs <;> simp_all

/-- The state is positive semidefinite. -/
theorem state_psd (r : A.MFReal F) (t : ℕ) : (r.state t).PosSemidef := by
  induction t with
  | zero =>
    rw [state_zero]
    exact r.init_psd.kronecker (posSemidef_vecMulVec_self_star _)
  | succ t ih =>
    rw [state]
    split_ifs
    · exact posSemidef_sum _ fun k _ => ih.mul_mul_conjTranspose_same _
    · exact ih

/-- The state has trace one. -/
theorem state_trace (r : A.MFReal F) (t : ℕ) : (r.state t).trace = 1 := by
  induction t with
  | zero =>
    rw [state_zero, trace_kronecker, r.init_trace, one_mul, trace]
    simp [vecMulVec_apply, Pi.single_apply]
  | succ t ih =>
    rw [state]
    split_ifs with h
    · rw [trace_sum]
      simp_rw [trace_mul_cycle (r.kraus _ _), ← trace_sum, ← Finset.sum_mul, r.sum_kraus,
        Matrix.one_mul, ih]
    · exact ih

/-- **The outcome distribution is a probability distribution.** -/
theorem isProbDist_out [Fintype Out] [DecidableEq Out] (r : A.MFReal F) : IsProbDist r.out where
  nonneg o := sum_nonneg fun p _ =>
    (Complex.le_def.mp ((r.state_psd (n + 2)).diag_nonneg (i := p))).1
  sum_eq_one := by
    unfold out
    rw [Finset.sum_fiberwise_of_maps_to (g := fun p : r.Sp => A.read (A.cellMem (n + 2) p.2)
      p.1.1) (fun _ _ => mem_univ _), ← Complex.re_sum]
    change (r.state (n + 2)).trace.re = 1
    rw [r.state_trace, Complex.one_re]

end MFReal

/-- **Non-vacuity**: every circuit of the family has a fault-free measurement-free realization,
from every pure state of its qubits. -/
theorem exists_mfReal_empty (A : QSpec Q n Out) (ψ : (Q → F2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ r : A.MFReal ∅, r.Eb = Unit ∧
      ∀ x x' e e', r.init (x, e) (x', e') = ψ x * star (ψ x') := by
  refine ⟨{ Eb := Unit
            init := vecMulVec ψ (star ψ) ⊗ₖ (1 : Matrix (Q → Unit) (Q → Unit) ℂ)
            init_psd := (posSemidef_vecMulVec_self_star ψ).kronecker PosSemidef.one
            init_trace := by
              rw [trace_kronecker, trace_vecMulVec, dotProduct_comm, hψ, trace_one]
              simp
            I := fun j => (A.kind j).MI
            op := fun j g i => (A.kind j).mfOp g i ⊗ₖ (1 : Matrix (Q → Unit) (Q → Unit) ℂ)
            lab := fun _ _ i => i
            ph := fun _ _ _ => 1
            ph_norm := fun _ _ _ => norm_one
            tp := fun j m => sum_conjTranspose_mul_kronecker_one _ (mfFam_tp _ (A.valid j) m)
            ideal := fun j _ m => idealCM_extOne _
            loc_local := fun j m k b b' => isBlockLocal_kronecker
              (isSupportedOn_mfOp_block _ (A.gateLocal j m) k b b')
              (Matrix.isSupportedOn_one _) }, rfl, fun x x' e e' => ?_⟩
  change ψ x * star (ψ x') * (1 : Matrix (Q → Unit) (Q → Unit) ℂ) e e' = _
  rw [Subsingleton.elim e e', Matrix.one_apply_eq, mul_one]

end QSpec

end MemTower

end HilbertMB
