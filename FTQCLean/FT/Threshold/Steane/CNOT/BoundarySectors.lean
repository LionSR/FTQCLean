/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Filtered

/-!
# The logical output and surviving syndrome of a shared leading EC

Each entry strips the known output-sector representative from the actual physical
branch. It acts on one edge. A separate ideal EC on the other CNOT input can be
evaluated on either side of this map even for a joint, entangled input.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.Layout.ThreeRound.Hadamard (Transcript correctableSectors)

namespace Steane713.Syndrome.CNOT

abbrev OutputSector := {u : Sector // u ∈ correctableSectors}

def sectorShift (u : OutputSector) : Shift :=
  ⟨(Hamming743.decoder u.val.1, Hamming743.decoder u.val.2), (mem_filter.mp u.property).2⟩

/-- Logical amplitude emitted by the shared physical EC on the indicated syndrome row. -/
noncomputable def logicalRow (r : Transcript) (c : Circuit) (u : Sector) : EndBlock :=
  code.codeSpace.subtype.comp ((LinearMap.proj u).comp
    (sectorCoordinates.toLinearMap.comp (r.branch c)))

/-- The map on the logical qubit depends on the incoming sector. Its entries are
precisely the physical maps of the single-block transfer theorem. -/
theorem logicalRow_sectors (r : Transcript) (c : Circuit) (u : Sector) (d : Ket) :
    logicalRow r c u d = ∑ v : Sector,
      (Hadamard.transfer (r.branch c) u v (sectorCoordinates d v)).val := by
  conv_lhs => rw [← assemble_coordinates d, assemble_apply, map_sum]
  rfl

theorem restoreRows (r : Transcript) (c : Circuit) (v : Ket) :
    r.branch c v = ∑ u : OutputSector, act (sectorShift u).pauli (logicalRow r c u.val v) := by
  have hf : r.branch c v ∈ code.errorSpace 1 := by
    rw [r.branch_apply]
    exact arbitrary_input c r.first r.middle r.last v
  change _ = ∑ u : OutputSector, act (representative u.val) (sectorCoordinates (r.branch c v) u).val
  rw [sum_coe_sort correctableSectors (fun z => act (representative z)
    (sectorCoordinates (r.branch c v) z).val), sum_subset (subset_univ correctableSectors)]
  · exact (assemble_coordinates _).symm.trans (assemble_apply _)
  · intro u _ hu
    simp [Hadamard.filter_row_zero hu hf, act]

def shiftSector (e : Shift) : Sector := (report e.val.1, report e.val.2)

noncomputable def decodeAt (v : Sector) : EndBlock :=
  code.codeSpace.subtype.comp ((LinearMap.proj v).comp sectorCoordinates.toLinearMap)

theorem decode_shift (e : Shift) (x : code.codeSpace) (u : Sector) :
    (sectorCoordinates (act e.pauli x.val) u).val = if u = shiftSector e then x.val else 0 := by
  obtain ⟨hx, hz⟩ := decode_components e.property
  have he : representative (shiftSector e) = e.pauli := by
    simp [shiftSector, representative, Shift.pauli, hx, hz]
  have coords : sectorCoordinates (act e.pauli x.val) = Pi.single (shiftSector e) x := by
    apply sectorCoordinates.symm.injective
    change assemble (sectorCoordinates _) = assemble _
    rw [assemble_coordinates, assemble_single, he]
  by_cases h : u = shiftSector e <;> simp [coords, h, Pi.single_eq_of_ne]

/-- The row is scalar on a clean encoded incoming wire even if this EC is faulty.
This is the case in which the local disturbance needs no flagged predecessor. -/
theorem logicalRow_clean (r : Transcript) (c : Circuit) (u : Sector) :
    ∃ a : ℂ, ∀ x ∈ code.codeSpace, logicalRow r c u x = a • x := by
  obtain ⟨a, ha⟩ := single_expansion r c
  refine ⟨∑ e, if u = shiftSector e then a e else 0, fun x hx => ?_⟩
  change (sectorCoordinates (r.branch c x) u).val = _
  rw [ha x hx, map_sum, Finset.sum_apply, Submodule.coe_sum, Finset.sum_smul]
  apply sum_congr rfl
  intro e _
  simp only [map_smul, Pi.smul_apply, SetLike.val_smul]
  rw [decode_shift e ⟨x, hx⟩]
  split_ifs <;> simp

/-- Apply a physical map on just one of the two input banks. -/
def bankMap (b : Bool) (L : EndBlock) : EndPair :=
  if b then blocks LinearMap.id L else blocks L LinearMap.id

def Boundary.log (r : Boundary) (b : Bool) : Transcript := if b then r.target else r.control

theorem separate_banks (b : Bool) (A B : EndBlock) :
    (bankMap (!b) B).comp (bankMap b A) = (bankMap b A).comp (bankMap (!b) B) := by
  cases b <;> simp [bankMap, blocks_comp]

/-- The boundary disturbance touches only the faulty input bank. The spectator's
ideal EC selects its own logical component with its own physical amplitude. -/
noncomputable def Boundary.absorbed (r : Boundary) (b : Bool) (c : Circuit) (u : OutputSector) :=
  bankMap b (logicalRow (r.log b) c u.val)

noncomputable def Boundary.partner (r : Boundary) (b : Bool) : EndPair :=
  bankMap (!b) ((r.log (!b)).branch .ideal)

noncomputable def Boundary.component (r : Boundary) (b : Bool) (c : Circuit) (u : OutputSector) :=
  (r.partner b).comp (r.absorbed b c u)

theorem Boundary.component_encoded (r : Boundary) (b : Bool) (c : Circuit) (u : OutputSector)
    (d : State) : r.component b c u d ∈ Encoded := by
  have h : Encoded.mkQ.comp (r.component b c u) = 0 := by
    apply product_ext
    intro x y
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    cases b <;> simp only [Boundary.component, Boundary.partner, Boundary.absorbed, Boundary.log,
      bankMap, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
      LinearMap.comp_apply, blocks_product, LinearMap.id_apply]
    · exact tensor_encoded (sectorCoordinates _ _).property (r.target.ideal_code y)
    · exact tensor_encoded (r.control.ideal_code x) (sectorCoordinates _ _).property
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h d)

/-- Factorization on both arbitrary physical input banks simultaneously, before
a continuation, with the outgoing syndrome retained coherently. -/
theorem Boundary.reassemble (r : Boundary) (b : Bool) (c : Circuit) :
    r.onSide b c = ∑ u : OutputSector, (sideError b (sectorShift u)).comp (r.component b c u) := by
  apply product_ext
  intro x y
  cases b <;> simp only [Boundary.onSide, Boundary.run, sideError, Boundary.component,
    Boundary.absorbed, Boundary.partner, bankMap, Boundary.log, Bool.false_eq_true, ite_false,
    ite_true, Bool.not_true,
    Bool.not_false, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply, blocks_product,
    error_product]
  · conv_lhs => rw [restoreRows r.control c x]
    funext t
    simp [GateTeleportation.tensorBlock, act, sum_mul]
  · conv_lhs => rw [restoreRows r.target c y]
    funext t
    simp [GateTeleportation.tensorBlock, act, mul_sum]

end Steane713.Syndrome.CNOT
