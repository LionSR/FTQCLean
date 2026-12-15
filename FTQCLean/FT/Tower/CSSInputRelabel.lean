/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSInputPauli
import FTQCLean.FT.Tower.SteaneGadgets
import FTQCLean.FT.Tower.Noiseless.OutJoint

/-!
# A CSS circuit placed on a larger register

Gottesman (`arXiv:1310.2984v3`, Section 2, lines 95–125) has one circuit acting on one register
of qubits; the qubits of a sub-circuit are some of the qubits of that register. This file places
a CSS circuit of `FTQCLean.FT.Tower.PauliCircuit` along an embedding `e : C.Q ↪ R` of its qubits
into a register `R` (`CSSTower.Circuit.relabel`): every location acts on the images of its
qubits, the labels, bases and read-out are unchanged. The qubits of `R` outside the image of `e`
are idle.

The placed circuit sees only the reduced state of its input on the image of `e`: its Born-rule
record distribution on an input `ρ` of the register is that of `C` on the partial trace of `ρ`
onto the image of `e` (`CSSInput.recDistI_relabel`). No hypothesis on the circuit is needed. If
moreover every qubit of `C` outside the image of `out : O ↪ C.Q` is prepared before it is used,
only the reduced state on the image of `out` along `e` matters, and the input of `C` may be taken
as that reduced state with the other qubits in `|0⟩` (`CSSInput.recDistI_relabel_eq_outExt`).

## Main definitions

* `CSSTower.Circuit.relabel`: a circuit placed along an embedding of its qubits.

## Main statements

* `CSSInput.grecord_relabel`: the two-bit record of the placed circuit from a point of the
  register is the record of `C` from the restricted point.
* `CSSInput.recDistI_relabel`: the record distribution of the placed circuit on `ρ` is that of
  `C` on the partial trace of `ρ` onto the image of `e`.
* `CSSInput.recDistI_relabel_eq_outExt`: the same, for `C` preparing every qubit outside the
  image of `out` before using it, with the input of `C` the reduced state of `ρ` on the image of
  `out` along `e`, the other qubits in `|0⟩`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 2, lines 95–125.
-/

open Matrix Finset CSSTower FTQCLean.Tower

namespace CSSTower.Circuit

variable {Out : Type}

/-- **A circuit placed on a register** along the embedding `e` of its qubits: every location
acts on the images of its qubits (`CSSTower.Op.map`); labels, bases and read-out unchanged. -/
abbrev relabel (C : Circuit Out) {R : Type} [Fintype R] [DecidableEq R] (e : C.Q ↪ R) :
    Circuit Out where
  Q := R
  L := C.L
  prog := C.prog.map fun x => (x.1, x.2.map e e.injective)
  nodup := by
    rw [List.map_map]
    exact C.nodup
  complete l := by
    rw [List.map_map]
    exact C.complete l
  basis := C.basis
  readout := C.readout

end CSSTower.Circuit

namespace CSSInput

variable {Out : Type} (C : Circuit Out) {R : Type} [Fintype R] [DecidableEq R] (e : C.Q ↪ R)

/-- **The record of the placed circuit**: the two-bit record of `C.relabel e` from the point
`(x, z)` of the register is the record of `C` from the restricted point `(x ∘ e, z ∘ e)`. -/
theorem grecord_relabel (x z : R → Bool) (F : C.L → Fault) (ω : C.L → Bool) :
    grecord (C.relabel e) x z F ω =
      grecord C (fun q => x (e q)) (fun q => z (e q)) F ω := by
  have hX : (run C.basis (C.relabel e).prog (fun l => (F l).1) ω ⟨x, 0⟩).r =
      (run C.basis C.prog (fun l => (F l).1) ω ⟨fun q => x (e q), 0⟩).r :=
    congrArg PSt.r (run_map e e.injective C.basis C.prog (fun l => (F l).1) ω ⟨x, 0⟩)
  have hZ : (run (fun l => !C.basis l) (C.relabel e).prog (fun l => (F l).2) ω ⟨z, 0⟩).r =
      (run (fun l => !C.basis l) C.prog (fun l => (F l).2) ω ⟨fun q => z (e q), 0⟩).r :=
    congrArg PSt.r
      (run_map e e.injective (fun l => !C.basis l) C.prog (fun l => (F l).2) ω ⟨z, 0⟩)
  funext l
  simp only [grecord, grec, grun]
  rw [hX, hZ]

/-- **The placed circuit sees the reduced state on its qubits**: the Born-rule record
distribution of `C.relabel e` on an input `ρ` of the register is the record distribution of `C`
on the partial trace of `ρ` onto the image of `e`. -/
theorem recDistI_relabel (ρ : Matrix (R → F2) (R → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) :
    recDistI (C.relabel e) ρ F r = recDistI C (outTrace e ρ) F r := by
  rw [recDistI_eq, recDistI_eq,
    sum_ppCoef_outTrace_mul e ρ fun a b => (lawOf (fun ω => grecord C a b F ω) r : ℂ)]
  simp only [grecord_relabel]

/-- **The placed circuit on the reduced state of its unprepared qubits**: if every qubit of `C`
outside the image of `out` is prepared before it is used, the record distribution of
`C.relabel e` on `ρ` is that of `C` on the reduced state of `ρ` on the image of `out` along `e`,
the other qubits of `C` in `|0⟩`. -/
theorem recDistI_relabel_eq_outExt {O : Type} [Fintype O] (out : O ↪ C.Q)
    (hP : PrepFirst (Set.range out) C.prog) (ρ : Matrix (R → F2) (R → F2) ℂ) (F : C.L → Fault)
    (r : C.L → Bool) :
    recDistI (C.relabel e) ρ F r = recDistI C (outExt out (outTrace (out.trans e) ρ)) F r := by
  classical
  rw [recDistI_relabel]
  refine recDistI_congr_marginal C out hP ?_ F r
  rw [outTrace_outExt, Noiseless.outTrace_trans]

end CSSInput
