/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean

/-!
# Physical adjacent comparisons on a three-wire qutrit cat

The report from `(0,1,1)` is `(1,0)`. A live reference keeps its
coherence with another word in the same fiber. The two checks together
reject incoming dit and phase faults, although each check has its own
blind spot.
-/

open Matrix
open FTQCLean.AharonovBenOr
open Cat.Equality

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Wire := Cat.Site (Fin 2)
private abbrev CatWord := Cat.Word (Fin 2) 3

private def checks : List (Fin 2) := [0, 1]
private theorem checks_nodup : checks.Nodup := by decide
private theorem checks_all : ∀ k, k ∈ checks := by decide

private def wires : List Wire := [none, some 0, some 1]
private theorem wires_nodup : wires.Nodup := by decide
private theorem wires_all : ∀ i, i ∈ wires := by decide

private def leftWord : CatWord := fun
  | none => 0
  | some _ => 1

private def rightWord : CatWord := fun
  | none => 1
  | some _ => 2

private def raw : Record (Fin 2) 3 := ![1, 0]

private theorem left_report : diff 3 (adjacent 2) leftWord = raw := by decide
private theorem right_report : diff 3 (adjacent 2) rightWord = raw := by decide

example (ρ : Matrix (CatWord × Bool) (CatWord × Bool) ℂ) :
    let q := selected 3 (adjacent 2) checks raw
    (((KrausFamily.single (physicalBranch 3 (adjacent 2) checks q)).tensorRight Bool).map ρ)
      (leftWord, false) (rightWord, true) = ρ (leftWord, false) (rightWord, true) := by
  dsimp only
  rw [reference_map 3 (adjacent 2) checks checks_nodup checks_all]
  have hr : outcome 3 (adjacent 2) checks (selected 3 (adjacent 2) checks raw) = raw :=
    (outcomeEquiv 3 (adjacent 2) checks).apply_symm_apply raw
  simp only [hr, left_report, right_report, eq_self, and_self, ite_true]

private noncomputable def nativeAccept : Matrix CatWord CatWord ℂ :=
  Cat.Probe.physicalBranch 3 wires (Cat.Probe.selected 3 wires 0) *
    physicalBranch 3 (adjacent 2) checks (selected 3 (adjacent 2) checks 0)

private theorem native_eq : nativeAccept = accepting (n := 2) 3 := by
  rw [nativeAccept, Cat.Probe.selectedBranch_eq 3 wires wires_nodup wires_all,
    selectedBranch_eq 3 (adjacent 2) checks checks_nodup checks_all]
  rfl

example : nativeAccept *ᵥ Cat.catKet 3 = Cat.catKet 3 := by
  rw [native_eq, accepting_clean]

example (s : Wire) :
    nativeAccept *ᵥ Cat.Probe.ditFault 3 s 1 (Cat.catKet 3) = 0 := by
  rw [native_eq]
  simpa only [Cat.shiftedCat_zero] using accepting_shift 3 (n := 2)
    (by decide) s none (e := 1) (by decide) 0

-- The equality check alone lets a phase-corrupted cat through.
example :
    physicalBranch 3 (adjacent 2) checks (selected 3 (adjacent 2) checks 0) *ᵥ
      Cat.shiftedCat 3 (some (0 : Fin 2)) 1 = Cat.shiftedCat 3 (some (0 : Fin 2)) 1 := by
  rw [selectedBranch_eq 3 (adjacent 2) checks checks_nodup checks_all]
  exact adjacent_accepts_phase_state 3 _ _

example (s : Wire) : nativeAccept *ᵥ Cat.shiftedCat 3 s 1 = 0 := by
  rw [native_eq]
  exact accepting_phase 3 s (by decide)

-- The phase check alone accepts a changed cat after a leaf dit shift.
example :
    let shifted := Cat.Probe.ditFault 3 (some (0 : Fin 2)) 1 (Cat.catKet 3)
    Cat.Probe.physicalBranch 3 wires (Cat.Probe.selected 3 wires 0) *ᵥ shifted = shifted ∧
      shifted ≠ Cat.catKet 3 :=
  Cat.Probe.leaf_ditFault_accepted 3 wires wires_nodup wires_all 0 (by decide)

example :
    Cat.Probe.ditFault 3 (none : Cat.Site (Fin 0)) 1 (Cat.catKet 3) = Cat.catKet 3 :=
  one_wire_shift_eq_cat 3 none 1
