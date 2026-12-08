/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneExtractionReadout

/-! # Signed Pauli histories at the nineteen physical Steane factory clocks -/

open Matrix Finset Steane713.Ancilla Steane713.Ancilla.QIC Steane713.Syndrome
open Steane713.Syndrome.CNOT Steane713.Syndrome.PauliHistory Steane713.Syndrome.Extraction
open scoped Kronecker

namespace Steane713.Ancilla.FactoryHistory

inductive Tick
  | prep | hadamard | encoder (n : Fin 9) | check (j : Wire) | read
  deriving DecidableEq, Fintype

def pair (n : Fin 9) : Wire × Wire := encoderGates[n.val]'n.isLt

theorem distinct (n : Fin 9) : (pair n).1 ≠ (pair n).2 := cnots_distinct _ (List.getElem_mem ..)

def slot (omitAt i : Wire) : Fin 6 :=
  ⟨if i.val < omitAt.val then i.val else i.val - 1, by
    have hi := i.isLt
    have ho := omitAt.isLt
    split <;> omega⟩

def site (b : Bool) (j : Wire) : Tick → Location
  | .prep => .encode b (.prep j)
  | .hadamard => .encode b (.hadamardOrWait j)
  | .encoder n =>
    let g := pair n
    let i := if j = g.2 then g.1 else j
    .encode b (.cnotOrWait n (slot g.2 i))
  | .check i =>
    if j = i then .check (.gate i) else .check (.wait i (slot i j) b)
  | .read => .check (.readOrWait j b)

/-- Both endpoints of a gate charge its one original address. Each idle
charges the one-wire address of the physical pin on that same tick. -/
theorem pins_exact : ∀ (b : Bool) (j : Wire) (t : Tick) (attempt : Bool),
    ((if b then Layout.Block.verifier attempt else .candidate attempt),j) ∈
      Layout.factoryPins attempt (site b j t) := by decide +kernel

def Tick.number : Tick → Nat
  | .prep => 0 | .hadamard => 1 | .encoder n => 2 + n.val
  | .check j => 11 + j.val | .read => 18

theorem clock_exact : ∀ b j t, Layout.factoryClock (site b j t) = t.number := by decide +kernel

theorem covers_factory : ∀ l : Location, ∃ (b : Bool) (j : Wire) (t : Tick), site b j t = l := by
  decide +kernel

structure History where
  value : Tick → Bool → Label
  phase : Tick → Bool → Wire → ZMod 4 := 0

instance : Zero History := ⟨⟨0,0⟩⟩

def History.frame (h : History) (t : Tick) (b : Bool) :=
  signed (h.value t b) (h.phase t b)

noncomputable def History.insert (h : History) (t : Tick) : QIC.Clock :=
  onsite fun j => localPauli (h.value t false) (h.phase t false) j ⊗ₖ
    localPauli (h.value t true) (h.phase t true) j

theorem insert_product (h : History) (t : Tick) (u v : Ket) (i : (h.insert t).layer.Index) :
    (h.insert t).layer.kraus QuantumCircuit.KrausGate.ev i *ᵥ product u v =
      product (act (h.frame t false) u) (act (h.frame t true) v) := by
  rw [show (h.insert t).layer.kraus _ i = _ from onsite_kraus _ i, onsite_banks, banks_product,
    signed_columns, signed_columns]
  rfl

def repack (w : JointKet) : State := w ∘ columns.symm

theorem cells_repack (w : JointKet) : cells (repack w) = w := by
  funext p
  exact congrArg w (columns.symm_apply_apply p)

theorem repack_cells (u : State) : repack (cells u) = u := by
  funext p
  exact congrArg u (columns.apply_symm_apply p)

def joined (h : History) (t : Tick) := Gadget.twoBlockPauli (h.frame t false, h.frame t true)

noncomputable def acted (P : Pauli (Bool × Wire)) (u : State) := Pauli.toMatrix P *ᵥ u

set_option maxRecDepth 4096 in
theorem insert_cells (h : History) (t : Tick) (u : State) (i : (h.insert t).layer.Index) :
    (h.insert t).layer.kraus QuantumCircuit.KrausGate.ev i *ᵥ cells u =
      cells (acted (joined h t) u) := by
  rw [show (h.insert t).layer.kraus _ i = _ from onsite_kraus _ i]
  have eq := LinearMap.congr_fun (pairLayer_eq (h.value t false) (h.value t true)
    (h.phase t false) (h.phase t true)) u
  change _ = cells ((errorOp (signed (h.value t false) (h.phase t false))
    (signed (h.value t true) (h.phase t true))) u)
  rw [← eq]
  funext p
  change _ = ((CNOT.reindex _) *ᵥ u) (columns p)
  rw [CNOT.reindex, submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
  rfl

end Steane713.Ancilla.FactoryHistory
