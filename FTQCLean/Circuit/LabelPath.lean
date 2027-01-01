/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordParity
import FTQCLean.Codes.Quantum.ExtractionLimits.PairDynamics

/-!
# Pauli trajectories with a fixed terminal label

Keep the relation between the labels at the two ends, including the
choices introduced by recorded Pauli measurements. A measurement can
add its own label, but only to a commuting representative. In particular
the allowed trajectories form a binary linear space.
-/

open Pauli Symp

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Label" => Symp A F2

/-- One step from an earlier Heisenberg label `v` to a later `w`. -/
def CircuitInstr.LabelStep : CircuitInstr A → Label → Label → Prop
  | .gate g, v, w => (g.toPauliAut⁻¹).sympImage w = v
  | .mpp P, v, w => form P.toSymp w = 0 ∧ ∃ a : F2, w + a • P.toSymp = v

theorem CircuitInstr.LabelStep.add {o : CircuitInstr A} {v w u z : Label}
    (h : o.LabelStep v w) (h' : o.LabelStep u z) : o.LabelStep (v + u) (w + z) := by
  cases o with
  | gate g =>
    rw [LabelStep] at *
    rw [map_add, h, h']
  | mpp P =>
    obtain ⟨hw, a, rfl⟩ := h
    obtain ⟨hz, b, rfl⟩ := h'
    exact ⟨by rw [map_add, hw, hz, zero_add], a + b, by rw [add_smul, add_add_add_comm]⟩

theorem CircuitInstr.labelStep_zero (o : CircuitInstr A) : o.LabelStep 0 0 := by
  cases o with
  | gate => exact map_zero _
  | mpp => exact ⟨map_zero _, 0, by simp⟩

namespace FlatCircuit

/-- A sequence of compatible Paulis across a measured circuit. -/
def LabelPath : FlatCircuit A → Label → Label → Prop
  | [], v, w => v = w
  | o :: m, v, w => ∃ z, o.LabelStep v z ∧ LabelPath m z w

theorem labelPath_zero (m : FlatCircuit A) : m.LabelPath 0 0 := by
  induction m with
  | nil => rfl
  | cons o m ih => exact ⟨_, o.labelStep_zero, ih⟩

theorem LabelPath.add {m : FlatCircuit A} {v w u z : Label}
    (h : m.LabelPath v w) (h' : m.LabelPath u z) : m.LabelPath (v + u) (w + z) := by
  induction m generalizing v u with
  | nil => exact congrArg₂ (· + ·) (show v = w from h) (show u = z from h')
  | cons o m ih =>
    obtain ⟨_, hv, hw⟩ := h
    obtain ⟨_, hu, hz⟩ := h'
    exact ⟨_, hv.add hu, ih hw hz⟩

theorem labelPath_single (o : CircuitInstr A) (v w : Label) :
    (LabelPath [o] v w) ↔ o.LabelStep v w := by simp [LabelPath]

/-- Input labels that can reach an allowed terminal observable. -/
def sources (m : FlatCircuit A) (S : Set Label) : Set Label :=
  {v | ∃ w ∈ S, m.LabelPath v w}

@[simp] theorem sources_nil (S : Set Label) : sources [] S = S := by
  ext
  simp [sources, LabelPath]

theorem sources_single (o : CircuitInstr A) (S : Set Label) (v : Label) :
    v ∈ sources [o] S ↔ ∃ w ∈ S, o.LabelStep v w := by
  simp only [sources, Set.mem_ofPred_eq, labelPath_single]

theorem sources_cons (o : CircuitInstr A) (m : FlatCircuit A) (S : Set Label) :
    sources (o :: m) S = sources [o] (sources m S) := by
  ext v
  rw [sources_single]
  constructor
  · rintro ⟨w, hw, z, hv, hz⟩
    exact ⟨z, ⟨w, hw, hz⟩, hv⟩
  rintro ⟨z, ⟨w, hw, hz⟩, hv⟩
  exact ⟨w, hw, z, hv, hz⟩

end FlatCircuit
