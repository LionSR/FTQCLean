/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.LayerLocations
import FTQCLean.FT.Surface.Syndrome.Injection
import FTQCLean.FT.Surface.Syndrome.LayerLaw

/-!
# Native locations and channels for every scan pulse

Each pulse in either basis is a trace-preserving parallel layer.
The charged occurrences are in bijection with its native locations.
The inverse sends the location at every wire to the address used
for its mark, including both wires of each CNOT.
-/

open Finset Matrix ManyBody QuantumCircuit

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

namespace Scan

def Input (P C : Type) : Pulse → C ⊕ P → Type
  | .inl _ => Boundary P C
  | .inr _ => Live P C

def Output (P C : Type) : Pulse → C ⊕ P → Type
  | .inl _ => Live P C
  | .inr (.inl _) => Live P C
  | .inr (.inr _) => Boundary P C

variable {P C : Type}

instance (a : Pulse) (w : C ⊕ P) : Fintype (Input P C a w) := by
  cases a <;> dsimp [Input, Live] <;> infer_instance

instance (a : Pulse) (w : C ⊕ P) : DecidableEq (Input P C a w) := by
  cases a <;> dsimp [Input, Live] <;> infer_instance

instance (a : Pulse) (w : C ⊕ P) : Fintype (Output P C a w) := by
  rcases a with _|t|_ <;> dsimp [Output, Live] <;> infer_instance

instance (a : Pulse) (w : C ⊕ P) : DecidableEq (Output P C a w) := by
  rcases a with _|t|_ <;> dsimp [Output, Live] <;> infer_instance

variable [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C] (S : Scan P C)

noncomputable def layer (x : Bool) :
    (a : Pulse) → Layer S.grid KrausGate (Input P C a) (Output P C a)
  | .inl _ => if x then S.prepareX else S.prepare
  | .inr (.inl t) => S.stage t
  | .inr (.inr _) => if x then S.readoutX else S.readout

theorem local_tp (x : Bool) (a : Pulse) : (S.layer x a).Forall KrausGate.ev KrausFamily.IsTP := by
  rcases a with _|t|_
  · cases x
    · exact S.prepare_tp
    · exact S.prepareX_tp
  · exact S.stage_tp t
  · cases x
    · exact S.readout_tp
    · exact S.readoutX_tp

theorem layer_tp (x : Bool) (a : Pulse) : ((S.layer x a).krausFamily KrausGate.ev).IsTP :=
  (S.layer x a).isTP_krausFamily KrausGate.ev (S.local_tp x a)

private def singles {U V : C ⊕ P → Type} (L : Layer S.grid KrausGate U V)
    (h : L.cells = ∅) : (C ⊕ P) ≃ L.Location where
  toFun w := .inr ⟨w, by simp [h]⟩
  invFun
    | .inl b => (Finset.ne_empty_iff_nonempty.mpr ⟨_, b.property⟩ h).elim
    | .inr w => w.val
  left_inv _ := rfl
  right_inv
    | .inl b => (Finset.ne_empty_iff_nonempty.mpr ⟨_, b.property⟩ h).elim
    | .inr _ => rfl

noncomputable def nativeLocations (x : Bool) :
    (a : Pulse) → S.Occurrence a ≃ (S.layer x a).Location
  | .inl _ => S.singles _ (by cases x <;> rfl)
  | .inr (.inl _) => Equiv.refl _
  | .inr (.inr _) => S.singles _ (by cases x <;> rfl)

theorem native_address (x : Bool) (a : Pulse) (w : C ⊕ P) :
    S.locate a ((S.nativeLocations x a).symm ((S.layer x a).locationAt w)) = (S.slot a w).1 := by
  rcases a with _|t|_
  · have e := (S.layer x first).locationAt_eq
      (S.nativeLocations x first (show S.Occurrence first from w)) w
      (by cases x <;> exact mem_singleton_self w)
    rw [e, Equiv.symm_apply_apply, (S.endpoints w).1]
    rfl
  · change S.address t ((S.stage t).locationAt w) = _
    by_cases h : w ∈ (S.stage t).cells.biUnion S.grid.cell
    · obtain ⟨b, hb, hw⟩ := mem_biUnion.mp h
      rw [(S.stage t).locationAt_eq (.inl ⟨b, hb⟩) w hw]
      change w ∈ S.footprint b at hw
      rcases mem_insert.mp hw with rfl|h
      · rw [(S.paired hb).1]
        rfl
      · rw [mem_singleton.mp h, (S.paired hb).2]
        rfl
    · rw [(S.stage t).locationAt_eq (.inr ⟨w, h⟩) w (mem_singleton_self w),
        S.waiting t ⟨w, h⟩]
      rfl
  · have e := (S.layer x last).locationAt_eq
      (S.nativeLocations x last (show S.Occurrence last from w)) w
      (by cases x <;> exact mem_singleton_self w)
    rw [e, Equiv.symm_apply_apply, (S.endpoints w).2]
    rfl

noncomputable def atGate (x : Bool) (a : Pulse) (w : C ⊕ P) :=
  (S.nativeLocations x a).symm ((S.layer x a).locationAt w)

theorem marked_at (x : Bool) (a : Pulse) (w : C ⊕ P) (f : Draw P C) :
    S.mark f a w =
      let p := f (S.locate a (S.atGate x a w)) a
      if (S.slot a w).2 then p.2 else p.1 := by
  simp only [mark, atGate, native_address]

end Scan

namespace Round

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
  [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X)

def Native : Beat → Type
  | .inl _ => P
  | .inr (.inl a) => (R.sz.layer false a).Location
  | .inr (.inr a) => (R.sx.layer true a).Location

noncomputable def liveEquiv : (b : Beat) → R.Live b ≃ R.Native b
  | .inl _ => Equiv.refl _
  | .inr (.inl a) => R.sz.nativeLocations false a
  | .inr (.inr a) => R.sx.nativeLocations true a

/-- The repeated ledger has one event per native location and data entry,
followed by the final data wait. -/
noncomputable def ledgerEquiv (T : ℕ) :
    R.Events T ≃ (Σ p : Fin (T + 1) × Beat, R.Native p.2) ⊕ P :=
  Equiv.sumCongr (Equiv.sigmaCongrRight fun p => R.liveEquiv p.2) (Equiv.refl _)

end Round

end LatticeSurgery.Seam.Parallel.Memory.Extraction
