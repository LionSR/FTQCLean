/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneExtractionSites

/-! # Candidate readout on the selected or discarded resident bank -/

open Matrix Steane713.Ancilla Steane713.Syndrome.CNOT Steane713.Syndrome.WaitHistory
open Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)
open scoped Kronecker

namespace Steane713.Syndrome.Extraction

def readLabel (bank : Bool) (j : Wire) (v : F2 × F2) (k : ZMod 4) : Labels where
  value t b := if t = .readout ∧ bank = b then (Pi.single j v.1, Pi.single j v.2) else 0
  phase t b := if t = .readout ∧ bank = b then Pi.single j k else 0

def readPauli (j : Wire) (v : F2 × F2) (k : ZMod 4) :=
  signed (Pi.single j v.1, Pi.single j v.2) (Pi.single j k)

theorem read_words (q b : Bool) (j : Wire) (v : F2 × F2) (k : ZMod 4) (a : Axis) :
    let f := readLabel q j v k
    dataWord f a b = 1 ∧ candidateWord f b = (if q = b then readPauli j v k else 1) ∧
    spareWord f b = (if q = !b then readPauli j v k else 1) := by
  have iden : signed 0 0 = 1 := by ext <;> simp [signed, pauli, xz]
  have prop : propagatedData a 1 = 1 := by cases a <;> ext <;> simp [propagatedData]
  cases q <;> cases b <;>
    simp [dataWord, candidateWord, spareWord, pre, post, Labels.operator, readPauli, readLabel,
      iden, prop]

private theorem onsite_read (j : Wire) (v : F2 × F2) (k : ZMod 4) :
    (Layout.onWire j (Pauli.phaseChar k • localMatrix v.1 v.2)).val =
      Pauli.toMatrix (readPauli j v k) := by
  rw [readPauli, ← signed_columns, show (Layout.onWire j _).val = _ from
    Qubit.onSite_eq_piKronecker j _]
  change piKronecker _ = piKronecker _
  congr 1
  funext i
  have iden : localMatrix 0 0 = 1 := by ext x y; simp [localMatrix, Matrix.one_apply]
  by_cases eq : i = j <;> simp [eq, localPauli, Function.update_of_ne, Pi.single_eq_of_ne, iden]

/-- On the selected bank the raw-record matrix is precisely the original
ancilla readout insertion, for either syndrome basis. -/
theorem original_readout (b : Bool) (j : Wire) (v : F2 × F2) (k : ZMod 4) (a : Axis)
    (m : Word) (x y : Ket) :
    row a m (coupled (readLabel b j v k) a b (tensorBlock x y)) =
      afterPair a m j (1 ⊗ₖ (Pauli.phaseChar k • localMatrix v.1 v.2)) x y := by
  let P := readPauli j v k
  let M := Pauli.phaseChar k • localMatrix v.1 v.2
  have pair : errorOp 1 P = column j (1 ⊗ₖ M) := by
    rw [column_kron]
    apply product_ext
    intro d c
    rw [error_product, blocks_product, show (Layout.onWire j M).val = Pauli.toMatrix P from
      onsite_read j v k]
    have iden : (Layout.onWire j 1).val = 1 := Qubit.onSite_one j
    simp [iden, act]
  obtain ⟨dx,ca,_⟩ := read_words b b j v k a
  rw [coupled_eq, dx, ca, ite_eq_left rfl, pair, row_measure, cells_column]
  rfl

/-- On the other bank the data-candidate circuit is ideal. Its recorded Z
outcome acquires the signed row factor and translated word in `resident_eq`. -/
theorem discarded_readout (b : Bool) (j : Wire) (v : F2 × F2) (k : ZMod 4) (a : Axis)
    (u : State) (m : Word) (z : Ket) :
    let f := readLabel (!b) j v k
    coupled f a b u = gate a *ᵥ u ∧
      act (spareWord f b) z m = coefficient (readPauli j v k) m * z (m - (readPauli j v k).x) := by
  obtain ⟨dx,ca,sp⟩ := read_words (!b) b j v k a
  dsimp only
  rw [coupled_eq, dx, ca, ite_eq_right (by cases b <;> decide), sp, ite_eq_left rfl]
  refine ⟨?_, measured_pauli .bit _ _ _⟩
  change Pauli.toMatrix (Gadget.twoBlockPauli (1 : Pauli Wire × Pauli Wire)) *ᵥ _ = _
  rw [map_one, map_one, one_mulVec]

end Steane713.Syndrome.Extraction
