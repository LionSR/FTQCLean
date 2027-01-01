/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.NoiseModel
import FTQCLean.FT.Tower.Coherent.FeedForward

/-!
# The data of the Hamiltonian noise model for circuits on register and qubits

The Hamiltonian noise model of Definition 15.2 (`HamNoise.HamModel`) is stated on the data of a
circuit. This file gives these data for the circuits of the Clifford tower, in which the computer
has a one-bit cell for the outcome of every location and the qubits of the circuit. The operators
of a location are written on its cell and all qubits, and act on the qubits of the location only;
the coupling terms act on qubits and bath, not on the cells.

## Main definitions

* `HamNoise.regCell`: a cell of the register and the qubits, controlled by a function of the
  register that does not see the cell.
* `QHam.cellBlock k b b'`: the block of a matrix on a cell and the qubits between two values of the
  cell.
* `HamNoise.qubitAlg`: the operators on the qubits of a set, on the configurations of register and
  qubits.
* `HamNoise.cfgData`: the data of a circuit on register and qubits, with controlled locations.
* `HamNoise.cliffordData D`: the data of a circuit of the Clifford tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308: "measurements and classical computation have been
implemented coherently with qubits, with noiseless qubits replacing classical bits").
-/

open Matrix Finset

/-- The block of a matrix on a cell and the qubits between the cell values `b` and `b'`: a matrix
on the qubits. -/
def QHam.cellBlock {Q : Type} (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) (b b' : Bool) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.of fun u v => k (b, u) (b', v)

namespace HamNoise

open QHam QCoh CSSTower HTower STower CoherentTower QFF

/-! ### The configurations of register and qubits -/

section Cells

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- **The cell `l` and the qubits as a part of the configurations**, controlled by a function of
the register that does not see the cell. -/
def regCell {K : Type} {l : L} {g : (L → Bool) → K} (hg : CellInv g l) :
    Cell (Cfg L Q) (Bool × (Q → F2)) K where
  get p := (p.1 l, p.2)
  set p c := (Function.update p.1 l c.1, c.2)
  ctl p := g p.1
  get_set p c := by simp
  set_get p := by simp
  set_set p c c' := by simp
  ctl_set p c := hg p.1 c.1

/-- The qubits as a part of the configurations. -/
def qubitCell (L Q : Type) : Cell (Cfg L Q) (Q → F2) Unit where
  get p := p.2
  set p y := (p.1, y)
  ctl _ := ()
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  ctl_set _ _ := rfl

/-- The matrices acting on the qubits of `S` only. -/
def localMat (S : Finset Q) : Subalgebra ℂ (Matrix (Q → F2) (Q → F2) ℂ) where
  carrier := {N | IsLocalMat S N}
  mul_mem' h h' := h.mul h'
  add_mem' h h' := h.add h'
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (isLocalMat_one S).smul c

variable (L) in
/-- **The operators of the computer on the qubits of `S`**, the identity on the register. -/
noncomputable def qubitAlg (S : Finset Q) : Subalgebra ℂ (Matrix (Cfg L Q) (Cfg L Q) ℂ) :=
  (localMat S).map ((qubitCell L Q).op.comp (Pi.constAlgHom ℂ Unit _))

end Cells

/-! ### The data of a circuit -/

section Data

variable {Out : Type} (D : STower.Circuit Out)

/-- **The data of a circuit on register and qubits**, with the operators `K l p` of the ideal
location `l` for the value `p` of its parameter, read by `g l` from the register. -/
noncomputable abbrev cfgData (P : D.L → Type) {g : ∀ l, (D.L → Bool) → P l}
    (hg : ∀ l, CellInv (g l) l) (K : ∀ l, P l → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (reads : D.L → Set D.L → Prop) : Interface where
  X := Cfg D.L D.Q
  Loc := D.L
  prog := D.prog.map Prod.fst
  Sys := D.Q
  supp l := opSupp (opOf D l)
  P := P
  O _ := Bool
  Y _ := D.Q → F2
  gate := K
  blank _ := false
  cell _ l := regCell (hg l)
  IsTerm l k := ∀ b b', IsLocalMat (opSupp (opOf D l)) (cellBlock k b b')
  coup _ l := qubitAlg D.L (opSupp (opOf D l))
  Reads := reads

/-- **The data of a circuit of the Clifford tower**: every location applies its ideal
instrument, without control. -/
noncomputable abbrev cliffordData : Interface :=
  cfgData D (fun _ => Unit) (g := fun _ _ => ()) (fun _ _ _ => rfl)
    (fun l _ => idealK D (l, opOf D l)) fun _ _ => True

variable {D}

/-- The condition that the locations of one time step act on disjoint qubits, on the labels. -/
theorem pairwise_disjoint_iff {time : D.L → ℕ} :
    (D.prog.Pairwise fun x y => time x.1 = time y.1 → Disjoint (opSupp x.2) (opSupp y.2)) ↔
      (D.prog.map Prod.fst).Pairwise fun l l' => time l = time l' →
        Disjoint (opSupp (opOf D l)) (opSupp (opOf D l')) := by
  rw [List.pairwise_map]
  exact List.Pairwise.iff_of_mem fun hx hy => by rw [opOf_eq' D hx, opOf_eq' D hy]

end Data

end HamNoise
