/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent157

/-!
# Lemma 15.7: the fault runs are combinations of Pauli fault runs

A fault run of a Clifford circuit on a fault path `Φ` has, at every location of `Φ`, any
operators acting on the qubits of the location, one for each value of its cell. This file shows
that these runs are combinations of the runs in which every location of `Φ` is the ideal
location between two Pauli operators on its qubits, with its cell flipped or not
(`QHam.runC_mem_span_gpM`). The Pauli operator before the location is needed at the
preparations, whose ideal operators forget the state of the qubit; the flip of the cell is
needed at the gates, whose ideal operators never write `1`.

With it the statement that the logical image of a spacetime stabilizer fixes every fault run
(the field `fix` of `QHam.StarShift`) is a statement about Pauli faults, to which the Pauli
frames of Lemma 14.5 apply.

## Main definitions

* `QHam.GFault`: a Pauli operator before and after a location and a flip of its cell.
* `QHam.gpM`: the location operators of a pattern of such faults.

## Main statements

* `QHam.gpM_mem_frames`: a pattern supported on `Φ` is a fault run on `Φ`.
* `QHam.runC_mem_span_gpM`: the fault runs on `Φ` are combinations of them.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63); Section 15.8.3, eq. (15.34) (the fault-path expansion).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- **A Pauli fault of a location with a flip of its cell**: the bits of a Pauli operator
before the location, those of a Pauli operator after it, and a flip of the cell. -/
structure GFault (Q : Type) where
  /-- The `X` bits of the operator before the location. -/
  xb : Q → F2
  /-- The `Z` bits of the operator before the location. -/
  zb : Q → F2
  /-- The `X` bits of the operator after the location. -/
  xa : Q → F2
  /-- The `Z` bits of the operator after the location. -/
  za : Q → F2
  /-- The flip of the cell. -/
  flip : Bool

/-- The trivial fault. -/
def GFault.one (Q : Type) : GFault Q :=
  ⟨0, 0, 0, 0, false⟩

/-- **The location operators of a pattern of Pauli faults with flips**: at the location `l`,
writing the bit `b`, the ideal operator of the bit `b + flip` between the two Pauli operators
of the fault. -/
noncomputable def gpM (D : STower.Circuit Out) (G : D.L → GFault D.Q) :
    D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  fun l b => pmat (G l).xa (G l).za * idealM D l (b + (G l).flip) * pmat (G l).xb (G l).zb

/-- **A pattern supported on `Φ`**: trivial outside `Φ`, and at every location of `Φ` Pauli
operators on the qubits of the location. -/
def GSupp (D : STower.Circuit Out) (Φ : Finset D.L) (G : D.L → GFault D.Q) : Prop :=
  ∀ x ∈ D.prog, (x.1 ∉ Φ → G x.1 = GFault.one D.Q) ∧
    (x.1 ∈ Φ → (G x.1).xb ∈ supF (opSupp x.2) ∧ (G x.1).zb ∈ supF (opSupp x.2) ∧
      (G x.1).xa ∈ supF (opSupp x.2) ∧ (G x.1).za ∈ supF (opSupp x.2))

/-- **A pattern of Pauli faults with flips supported on `Φ` is a fault run on `Φ`.** -/
theorem gpM_mem_frames (D : STower.Circuit Out) {Φ : Finset D.L} {G : D.L → GFault D.Q}
    (hG : GSupp D Φ G) : gpM D G ∈ Frames D Φ := by
  intro x hx
  refine ⟨fun h => ?_, fun h b => ?_⟩
  · funext b
    simp only [gpM, (hG x hx).1 h, GFault.one, pmat_zero_zero, one_mul, mul_one, idealM_eq D hx]
    cases b <;> rfl
  · obtain ⟨h1, h2, h3, h4⟩ := (hG x hx).2 h
    simp only [gpM, idealM_eq D hx]
    exact ((isLocalMat_pmat h3 h4).mul (isLocalMat_skraus _ _ _ _ _ _)).mul (isLocalMat_pmat h1 h2)

-- SKEL unit=g15.ls_span size=L route=runC is multilinear in the location operators; local span
/-- **The fault runs on `Φ` are combinations of Pauli fault runs** (Lemma 15.7, eq. (15.63)):
every fault run of `D` on the fault path `Φ` is a combination of the runs of the patterns of
Pauli faults with flips supported on `Φ`. -/
theorem runC_mem_span_gpM (D : STower.Circuit Out) (Φ : Finset D.L)
    {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ) :
    runC D.prog M ∈ Submodule.span ℂ {ξ | ∃ G, GSupp D Φ G ∧ runC D.prog (gpM D G) = ξ} :=
  sorry

end QHam
