/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.OutputLaw

/-!
# Lattice-surgery programs on logical qubits and the compilation of Clifford + `T` words

The operations that lattice surgery performs on a register of surface-code patches act on the
logical qubits as: joint `Z̄ Z̄` and `X̄ X̄` parity measurements, single-patch `Z̄` and `X̄`
measurements, the logical Hadamard, and the reset of a patch to `|0⟩`, `|+⟩`, the magic state
`|T⟩` or the state `|Y⟩`. `LInstr.kraus` is the Kraus family of each of them, indexed by one
recorded bit. A program is a list of instructions, each guarded by a function of the earlier
records (`GInstr`); `progOp` is the operator of step `t` for a word of records and `progLaw` the
law of an output read from the records.

The target `exists_program` is the compilation of the words over `{H, T, T†, CNOT}`: the `T`
gate by teleportation from `|T⟩` with the phase-gate correction by teleportation from `|Y⟩`
guarded by the measured parity, the `CNOT` by `Z̄ Z̄` and `X̄ X̄` measurements with an ancilla
in `|+⟩`, Pauli corrections kept in the classical frame of the output.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.2 to 17.3.5 (lattice surgery, magic state injection, Protocol 17.7).
-/

open Finset Matrix

namespace SurfaceComputation

/-- The states to which a logical qubit can be reset. -/
inductive PrepState where
  /-- The state `|0⟩`. -/
  | zero
  /-- The state `|+⟩`. -/
  | plus
  /-- The magic state `|T⟩ = R_{π/8} |+⟩`. -/
  | magicT
  /-- The state `|Y⟩ = R_{π/4} |+⟩`. -/
  | stateY

/-- The single-qubit state `|Y⟩ = R_{π/4} |+⟩`, the `+1` eigenstate of `Y` up to a phase. -/
noncomputable def ketY : F2 → ℂ := Qubit.rot (Real.pi / 4) *ᵥ GateTeleportation.ketPlus

/-- The vector of a state of `PrepState`. -/
noncomputable def PrepState.vec : PrepState → F2 → ℂ
  | .zero => GateTeleportation.ketZero
  | .plus => GateTeleportation.ketPlus
  | .magicT => GateTeleportation.magicStateT
  | .stateY => ketY

/-- The instructions of a lattice-surgery program on the logical qubits `κ`. -/
inductive LInstr (κ : Type) where
  /-- Nothing is done. -/
  | skip
  /-- The logical Hadamard gate on `i`. -/
  | had (i : κ)
  /-- The measurement of `Z_i Z_j`. -/
  | mzz (i j : κ)
  /-- The measurement of `X_i X_j`. -/
  | mxx (i j : κ)
  /-- The measurement of `Z_i`. -/
  | mz (i : κ)
  /-- The measurement of `X_i`. -/
  | mx (i : κ)
  /-- The reset of `i` to the state `s`: `i` is measured in the `Z` basis and prepared in `s`. -/
  | prep (i : κ) (s : PrepState)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The projector onto the basis states `u` with `∑ k, v k * u k = b`: the outcome `b` of the
measurement of the `Z`-type Pauli operator with support `v`. -/
noncomputable def zProj (v : κ → F2) (b : F2) : Matrix (κ → F2) (κ → F2) ℂ :=
  Matrix.diagonal fun u => if ∑ k, v k * u k = b then 1 else 0

/-- The `X`-type Pauli operator with support `w`: the basis state `v` is sent to `v + w`. -/
def flipOp (w : κ → F2) : Matrix (κ → F2) (κ → F2) ℂ :=
  fun u v => if u = v + w then 1 else 0

/-- The projector of the outcome `b` of the measurement of the `X`-type Pauli operator with
support `w`. -/
noncomputable def xProj (w : κ → F2) (b : F2) : Matrix (κ → F2) (κ → F2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + (-1 : ℂ) ^ b.val • flipOp w)

/-- The reset of qubit `i` to the state `φ` after the outcome `b` of its `Z` measurement: the
operator `|φ⟩⟨b|` on qubit `i`. -/
def resetOp (i : κ) (φ : F2 → ℂ) (b : F2) : Matrix (κ → F2) (κ → F2) ℂ :=
  fun u v => φ (u i) * if v i = b ∧ ∀ k, k ≠ i → u k = v k then 1 else 0

/-- **The Kraus family of an instruction**, indexed by its recorded bit. An instruction without
outcome records `0`. -/
noncomputable def LInstr.kraus : LInstr κ → F2 → Matrix (κ → F2) (κ → F2) ℂ
  | .skip, b => if b = 0 then 1 else 0
  | .had i, b => if b = 0 then Clifford.hadamard i else 0
  | .mzz i j, b => zProj (Pi.single i 1 + Pi.single j 1) b
  | .mxx i j, b => xProj (Pi.single i 1 + Pi.single j 1) b
  | .mz i, b => zProj (Pi.single i 1) b
  | .mx i, b => xProj (Pi.single i 1) b
  | .prep i s, b => resetOp i s.vec b

-- SKEL unit=g17.su3_logic size=S route=cases; projectors sum to one, hadamard unitary, unit states
/-- **The Kraus family of every instruction is complete**: the squared norms of the two branches
add up to the squared norm of the state. -/
theorem LInstr.sum_vecNormSq_kraus (I : LInstr κ) (ψ : (κ → F2) → ℂ) :
    ∑ b, vecNormSq (I.kraus b *ᵥ ψ) = vecNormSq ψ := by
  sorry

/-- An instruction with a guard: the instruction is executed if the guard holds on the earlier
records (step `s` recorded the bit at position `s`), and skipped otherwise. -/
structure GInstr (κ : Type) where
  /-- The guard, a function of the earlier records. -/
  guard : (ℕ → F2) → Bool
  /-- The instruction. -/
  instr : LInstr κ

/-- The records before step `t`, continued by zero. -/
def pastRec {n : ℕ} (t : Fin n) (l : Fin n → F2) : ℕ → F2 :=
  fun s => if h : s < t.val then l ⟨s, h.trans t.isLt⟩ else 0

/-- **The operator of step `t` of a program** for the word of records `l`: the Kraus operator of
the instruction for the record `l t` if its guard holds on the records before `t`, and that of
`skip` otherwise. -/
noncomputable def progOp (P : List (GInstr κ)) (t : Fin P.length) (l : Fin P.length → F2) :
    Matrix (κ → F2) (κ → F2) ℂ :=
  if (P.get t).guard (pastRec t l) then (P.get t).instr.kraus (l t)
  else (LInstr.skip : LInstr κ).kraus (l t)

/-- **The law of the output of a program** from the state `φ`: the weight of the output `x` is
the total squared norm of the branches whose records give `x`. -/
noncomputable def progLaw {X : Type*} [DecidableEq X] (P : List (GInstr κ))
    (out : (Fin P.length → F2) → X) (φ : (κ → F2) → ℂ) (x : X) : ℝ :=
  ∑ l with out l = x, vecNormSq (runProd P.length (progOp P) l *ᵥ φ)

-- SKEL unit=g17.su3_logic size=M route=sum_vecNormSq_runProd_eq with coordinates F2, one fault
/-- **A program is a quantum instrument**: the squared norms of its branches add up to the
squared norm of the state. -/
theorem sum_vecNormSq_progOp (P : List (GInstr κ)) (φ : (κ → F2) → ℂ) :
    ∑ l, vecNormSq (runProd P.length (progOp P) l *ᵥ φ) = vecNormSq φ := by
  sorry

-- SKEL unit=g17.su3_logic size=L route=induction on the word with a Pauli frame read from records
/-- **Compilation of Clifford + `T` words into lattice-surgery programs.** For every word `gl`
over `{H, T, T†, CNOT}` on the qubits `ι` there are a program on the logical qubits `ι` and one
ancilla, of at most `6 |gl| + 2 |ι|` instructions, and an output function of its records, such
that from every normalized state the law of the output is the Born distribution of the circuit
applied to `|0…0⟩`. -/
theorem exists_program {ι : Type} [Fintype ι] [DecidableEq ι]
    (gl : List (MagicRealize.RGate ι)) :
    ∃ (P : List (GInstr (Option ι))) (out : (Fin P.length → F2) → ι → F2),
      P.length ≤ 6 * gl.length + 2 * Fintype.card ι ∧
      ∀ φ : (Option ι → F2) → ℂ, vecNormSq φ = 1 → ∀ x : ι → F2,
        progLaw P out φ x = CompilingBudget.born (CompilingBudget.circuitOut
          (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1)) x := by
  sorry

end SurfaceComputation
