/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Span
import FTQCLean.FT.Tower.CoherentCliffordLiftStep

/-!
# Lemma 15.7: the Pauli frame of a run with Pauli faults

A run of a Clifford circuit in which every location is the ideal location between two Pauli
operators, with its cell flipped or not (`QHam.gpM`), is the ideal run moved by a Pauli frame:
its amplitude at a configuration is, up to a constant, a sign that is a character of the
configuration times the ideal amplitude at the configuration shifted by a fixed vector
(`QHam.exists_runC_gpM_eq`). The frame is computed by pushing the faults forward through the
locations with the binary symplectic calculus of
`FTQCLean.FT.Tower.CoherentCliffordLiftStep` (`QHam.gfr`):

* the bits of the Pauli operator before a location are added to the bits of the frame;
* a preparation or a measurement in the basis `Z` (in the basis `X`) flips its cell by the `X`
  bit (the `Z` bit) of its qubit and multiplies the value of its cell by the sign of the other
  bit; a preparation clears both bits of its qubit, a measurement clears the bit that gives the
  sign;
* a gate conjugates the bits, and its cell is flipped by the flip of the fault only;
* the bits of the Pauli operator after the location are added.

This is the Pauli frame of Section 14.4.2 (Lemma 14.5) for the amplitude vectors of Lemma 15.7.

## Main definitions

* `QHam.BFr`: a binary frame on configurations (flips and sign bits of the cells, `X` and `Z`
  bits of the qubits), with its shift `QHam.BFr.sh` and its sign `QHam.BFr.sgn`.
* `QHam.gStep`, `QHam.gRun`, `QHam.gfr`: the frame of a pattern of Pauli faults.

## Main statements

* `QHam.exists_runC_gpM_eq`: the run with Pauli faults is the ideal run moved by its frame.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63); Section 14.4.2; Lemma 14.5; Sections 6.1 and 6.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- **A binary frame on configurations**: the cells it flips, the cells whose value gives a
sign, and the `X` and `Z` bits of a Pauli operator on the qubits. -/
structure BFr (L Q : Type) where
  /-- The flipped cells. -/
  c : L → Bool
  /-- The cells whose value `1` gives the sign `-1`. -/
  a : L → Bool
  /-- The `X` bits: the flipped qubits. -/
  x : Q → F2
  /-- The `Z` bits: the qubits whose value `1` gives the sign `-1`. -/
  z : Q → F2

namespace BFr

variable {L Q : Type}

/-- The shift of the configurations by a frame. -/
def sh (W : BFr L Q) (p : Cfg L Q) : Cfg L Q :=
  (p.1 + W.c, p.2 + W.x)

/-- The sign of a frame at a configuration. -/
noncomputable def sgn [Fintype L] [Fintype Q] (W : BFr L Q) (p : Cfg L Q) : ℂ :=
  (∏ l, if W.a l && p.1 l then (-1 : ℂ) else 1) * sg (W.z ⬝ᵥ p.2)

/-- The shift of a frame is an involution. -/
theorem sh_sh (W : BFr L Q) (p : Cfg L Q) : W.sh (W.sh p) = p := by
  obtain ⟨s, u⟩ := p
  refine Prod.ext ?_ ?_
  · funext l
    change s l + W.c l + W.c l = s l
    cases s l <;> cases W.c l <;> rfl
  · change u + W.x + W.x = u
    rw [add_assoc, F2.vec_add_self, add_zero]

end BFr

section Step

variable {L Q : Type} [DecidableEq L] [DecidableEq Q]

/-- **The frame step of a location with a Pauli fault**, for a location with basis `β`,
Hadamard flag `h` and phase flag `ph`: from the bits of the frame before the location, the
bits after it, the flip of its cell and the sign bit of its cell. -/
def gStep (β h ph : Bool) (op : Op Q) (g : GFault Q) (w : (Q → F2) × (Q → F2)) :
    ((Q → F2) × (Q → F2)) × Bool × Bool :=
  let w₁ : (Q → F2) × (Q → F2) := (w.1 + g.xb, w.2 + g.zb)
  let r : ((Q → F2) × (Q → F2)) × Bool × Bool :=
    match op with
    | .prep q => ((Function.update w₁.1 q 0, Function.update w₁.2 q 0),
        boolOf (if β then w₁.2 q else w₁.1 q), boolOf (if β then w₁.1 q else w₁.2 q))
    | .meas q => ((if β then (Function.update w₁.1 q 0, w₁.2)
          else (w₁.1, Function.update w₁.2 q 0)),
        boolOf (if β then w₁.2 q else w₁.1 q), boolOf (if β then w₁.1 q else w₁.2 q))
    | .cnot c t _ => ((if β then cxz t c w₁ else cxz c t w₁), false, false)
    | .wait q => ((if ph then sxz q w₁ else if h then hxz q w₁ else w₁), false, false)
  ((r.1.1 + g.xa, r.1.2 + g.za), xor r.2.1 g.flip, r.2.2)

/-- **The frame of a pattern of Pauli faults along a program**, from a given frame. -/
def gRun (β h ph : L → Bool) (G : L → GFault Q) : List (L × Op Q) → BFr L Q → BFr L Q
  | [], W => W
  | y :: P, W =>
    gRun β h ph G P
      ⟨Function.update W.c y.1 (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).2.1,
        Function.update W.a y.1 (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).2.2,
        (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).1.1,
        (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).1.2⟩

end Step

/-- **The Pauli frame of a run with Pauli faults** (Section 14.4.2): the frame of the pattern
`G` along the program of `D`, from the trivial frame. -/
def gfr (D : STower.Circuit Out) (G : D.L → GFault D.Q) : BFr D.L D.Q :=
  gRun D.basis D.had D.ph G D.prog ⟨0, 0, 0, 0⟩

/-! ### A decidable instance: one qubit, a preparation of `|+⟩` and a measurement of `Z` -/

section Instance

/-- The program of the instance: the preparation `0` and the measurement `1` of one qubit. -/
def instProg : List (Fin 2 × Op (Fin 1)) := [(0, .prep 0), (1, .meas 0)]

/-- The bases of the instance: the preparation in the basis `X`, the measurement in the basis
`Z`. -/
def instBasis : Fin 2 → Bool := ![true, false]

/-- The fault after the preparation with the bits `x`, `z`. -/
def instFault (x z : F2) : Fin 2 → GFault (Fin 1) :=
  ![⟨0, 0, fun _ => x, fun _ => z, false⟩, GFault.one _]

/-- An `X` fault after the preparation flips the cell of the measurement and the qubit, with
no sign. -/
example : (gRun instBasis (fun _ => false) (fun _ => false) (instFault 1 0) instProg
    ⟨0, 0, 0, 0⟩).c 1 = true ∧
    (gRun instBasis (fun _ => false) (fun _ => false) (instFault 1 0) instProg
      ⟨0, 0, 0, 0⟩).a 1 = false ∧
    (gRun instBasis (fun _ => false) (fun _ => false) (instFault 1 0) instProg
      ⟨0, 0, 0, 0⟩).x 0 = 1 := by
  decide

/-- A `Z` fault after the preparation gives the sign of the cell of the measurement, flips
nothing and leaves no bit on the qubit. -/
example : (gRun instBasis (fun _ => false) (fun _ => false) (instFault 0 1) instProg
    ⟨0, 0, 0, 0⟩).c 1 = false ∧
    (gRun instBasis (fun _ => false) (fun _ => false) (instFault 0 1) instProg
      ⟨0, 0, 0, 0⟩).a 1 = true ∧
    (gRun instBasis (fun _ => false) (fun _ => false) (instFault 0 1) instProg
      ⟨0, 0, 0, 0⟩).z 0 = 0 := by
  decide

end Instance

/-! ### The run with Pauli faults -/

-- SKEL unit=g15.ls_pauli size=M route=slotC_act with two instruments; prep_push, meas_push
/-- **A run with Pauli faults is the ideal run moved by its Pauli frame** (Lemma 15.7,
eq. (15.63); Section 14.4.2): the amplitude of the run of `D` with the pattern `G` of Pauli
faults with flips is, up to a nonzero constant, the sign of the frame of `G` times the ideal
amplitude at the configuration shifted by the frame. -/
theorem exists_runC_gpM_eq (D : STower.Circuit Out) (G : D.L → GFault D.Q) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ p : Cfg D.L D.Q,
      runC D.prog (gpM D G) p =
        ε * ((gfr D G).sgn p * runC D.prog (idealM D) ((gfr D G).sh p)) :=
  sorry

end QHam
