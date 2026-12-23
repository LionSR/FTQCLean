/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.InitializerInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SelectionInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Rotation
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Rectangle

/-!
# A finite alphabet of physical source faults for both frames

The first five blocks have one birth per site. The seed embedding
determines which of them are coefficient ports. Every private copy,
the two compiler workspaces and the selection scratch are distinct.
The selection operations, final idles, flag detections and target
rotations follow these allocations. Other factory gates are ideal in
this particular alphabet.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.NativeSource

open PreparedFactory RecoveryFaultSets FactoryInitialization
open FactorySelectionCoverage (SelectionTick gates)
open ElementaryReplacement (coordinates)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p

abbrev Birth (I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] :=
  (Fin 5 × I) ⊕ (I × I) ⊕ (I × WorkspaceSite I p) ⊕ (I × (Bool × I)) ⊕
    (I × WorkspaceSite (Bool × I) p) ⊕ I

def allocation (e : Fin k ↪ I) : Birth I p → Initializer p e
  | .inl (b, i) => open Classical in
    if h : i ∈ Set.range e then .seed (blockResource b) h.choose
    else .nonseed (blockResource b) i h
  | .inr (.inl (i, j)) => .preliminaryCopy i j
  | .inr (.inr (.inl (i, j))) => .preliminaryWorkspace i j
  | .inr (.inr (.inr (.inl (i, j)))) => .finalCopy i j
  | .inr (.inr (.inr (.inr (.inl (i, j))))) => .finalWorkspace i j
  | .inr (.inr (.inr (.inr (.inr i)))) => .scratch i

def address (e : Fin k ↪ I) : Initializer p e → Birth I p
  | .seed b j => .inl (resourceBlock b, e j)
  | .nonseed b i _ => .inl (resourceBlock b, i)
  | .preliminaryCopy i j => .inr (.inl (i, j))
  | .preliminaryWorkspace i j => .inr (.inr (.inl (i, j)))
  | .finalCopy i j => .inr (.inr (.inr (.inl (i, j))))
  | .finalWorkspace i j => .inr (.inr (.inr (.inr (.inl (i, j)))))
  | .scratch i => .inr (.inr (.inr (.inr (.inr i))))

private theorem resource_inverse (b : SourceResource ⊕ ProbeResource) :
    blockResource (resourceBlock b) = b := by
  rcases b with b | b <;> cases b <;> rfl

/-- No padded or duplicated initializer address. -/
def births (e : Fin k ↪ I) : Birth I p ≃ Initializer p e where
  toFun := allocation e
  invFun := address e
  left_inv := by
    rintro (⟨b, i⟩ | (⟨_, _⟩ | (⟨_, _⟩ | (⟨_, _⟩ | (⟨_, _⟩ | _))))) <;> try rfl
    by_cases h : i ∈ Set.range e
    · rw [allocation, dite_eq_left h, address, resourceBlock_blockResource, h.choose_spec]
    · rw [allocation, dite_eq_right h, address, resourceBlock_blockResource]
  right_inv := by
    intro l
    cases l with
    | seed b j =>
      have h : e j ∈ Set.range e := ⟨j, rfl⟩
      rw [address, allocation, dite_eq_left h, resource_inverse, e.injective h.choose_spec]
    | nonseed b i hi => rw [address, allocation, dite_eq_right hi, resource_inverse]
    | _ => rfl

abbrev Terminal (I : Type) [Fintype I] := Bool × Fin (coordinates I).length

def terminalTick : Terminal I → FactoryTerminalClock.Tick I
  | (false, i) => .selectedIdle i
  | (true, i) => .flagReadout i

abbrev Port (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :=
  Birth I p ⊕ SelectionTick (I := I) p ⊕ Terminal I ⊕ I

/-- Raw preparations, Kraus matrices and explicit local completeness.
There is no code preservation or verification condition on the devices. -/
structure Parts (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] where
  init : Birth I p → KrausFamily PUnit (ZMod p)
  init_tp : ∀ l, (init l).IsTP
  select : Replacements (gates (I := I) p)
  detector : Terminal I → KrausFamily (ZMod p) (ZMod p)
  detector_tp : ∀ l, (detector l).IsTP
  rotation : I → KrausFamily (ZMod p) (ZMod p)
  rotation_tp : ∀ i, (rotation i).IsTP
  damaged : Finset (Port I p) → Source I p

def Parts.atSwap (d : Parts I p) (i : SelectionTick (I := I) p) :
    KrausFamily (ElementarySwap.Basis I p) (ElementarySwap.Basis I p) :=
  ⟨d.select.label i, d.select.op i⟩

theorem Parts.atSwap_tp (d : Parts I p) (i : SelectionTick (I := I) p) :
    (d.atSwap i).IsTP := d.select.complete i

end

end FTQCLean.AharonovBenOr.NativeSource
