/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.PhaseProbe
/-!
# The physical cat phase probe on qutrits

The phase sign is tested at report two. A separate ket couples the cat
phase to a live reference, and the accepted branch keeps its original
amplitude in the zero-phase slice.
-/

open Matrix QuantumCircuit
open FTQCLean.AharonovBenOr.Cat FTQCLean.AharonovBenOr.Cat.Probe
open scoped Kronecker

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def wires : List (Site Unit) := [none, some ()]
private theorem wires_nodup : wires.Nodup := by decide
private theorem wires_all : ∀ i, i ∈ wires := by decide

private abbrev Candidate := Data (Site Unit) 3

private noncomputable def phased : Candidate → ℂ := shiftedCat 3 none 1

example : physicalBranch 3 wires (selected 3 wires 2) *ᵥ phased = phased := by
  rw [selectedBranch_eq 3 wires wires_nodup wires_all]
  funext y
  rw [branch_on_sector 3 2 1 phased (phase_cat_sector 3 none 1), ite_eq_left (by decide)]

private noncomputable def correlatedKet (u : Candidate × Bool) : ℂ :=
  if u.2 then phased u.1 else catKet 3 u.1

-- Selection keeps the original amplitude on the accepted reference slice.
example :
    ((physicalBranch 3 wires (selected 3 wires 0) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ correlatedKet) =
      fun u => if u.2 then 0 else catKet 3 u.1 := by
  rw [selectedBranch_eq 3 wires wires_nodup wires_all]
  funext ⟨x,t⟩
  change (refBranch 3 0 *ᵥ correlatedKet) (x, t) = _
  rw [refBranch_mulVec]
  cases t
  · change (branch 3 0 *ᵥ catKet 3) x = _
    rw [branch_on_sector 3 0 0 _ (clean_cat_sector 3), neg_zero, ite_eq_left rfl]
    rfl
  · change (branch 3 0 *ᵥ phased) x = _
    rw [branch_on_sector 3 0 1 phased (phase_cat_sector 3 none 1), ite_eq_right (by decide)]
    rfl

example :
    let changed : Candidate → ℂ := ditFault 3 (some ()) 1 (catKet 3)
    physicalBranch 3 wires (selected 3 wires 0) *ᵥ changed = changed ∧ changed ≠ catKet 3 :=
  leaf_ditFault_accepted 3 wires wires_nodup wires_all () (by decide)

example {R : Type} [Fintype R] [DecidableEq R] (q : (schedule 3 wires).Index)
    (hq : outcome 3 wires q = 0)
    (ρ : Matrix (Candidate × R) (Candidate × R) ℂ) (hρ : ρ.IsHermitian)
    (h : ∀ t b, ShiftSector 3 0 (fun x => ρ (x, t) b)) :
    ((KrausFamily.single (physicalBranch 3 wires q)).tensorRight R).map ρ = ρ :=
  physicalReference_accept 3 wires wires_nodup wires_all q hq ρ hρ h
