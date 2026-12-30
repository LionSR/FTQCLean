/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Schedule

/-!
# Assigning physical control wires to a given timetable

An input timetable need only specify the tick of every interaction.
Checking the per-row capacities at each tick suffices to assign the
remaining control indices without changing any crossing parity.
-/

open Finset

namespace PauliReadout

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {M : κ → Pauli ι} {a : κ → ℕ} {d : ℕ}

/-- The remaining inputs to a routing problem, after fixing the times. -/
structure Timetable (M : κ → Pauli ι) (a : κ → ℕ) (τ : κ → ι → Fin d) : Prop where
  capacity : ∀ j t, #((M j).support.filter fun i => τ j i = t) ≤ a j
  data : ∀ i, Set.InjOn (fun j => τ j i) ↑(rows M i)

/-- Assign distinct controls among those available at each tick.
The others may concurrently participate in other operations. -/
theorem Timetable.realize_ports {τ : κ → ι → Fin d} (h : Timetable M a τ)
    (ha : ∀ j, 0 < a j) (F : ∀ j, Fin d → Finset (Fin (a j)))
    (hc : ∀ j t, #((M j).support.filter fun i => τ j i = t) ≤ #(F j t)) :
    ∃ s : Schedule M a d, (∀ j i, (s.link j i).2 = τ j i) ∧
      ∀ j i, i ∈ (M j).support → (s.link j i).1 ∈ F j (s.link j i).2 := by
  let U := fun j t => (M j).support.filter fun i => τ j i = t
  have hh (j : κ) (t : Fin d) : Nonempty (↥(U j t) ↪ ↥(F j t)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hc _ _
  let f := fun j t => Classical.choice (hh j t)
  let wire := fun j i => if hi : i ∈ U j (τ j i) then (f j (τ j i) ⟨i, hi⟩).val else ⟨0, ha j⟩
  have hi (j : κ) (t : Fin d) (i : ι) (h₁ : i ∈ (M j).support) (h₂ : τ j i = t) :
      wire j i = (f j t ⟨i, mem_filter.mpr ⟨h₁, h₂⟩⟩).val := by
    subst t
    have hu : i ∈ U j (τ j i) := mem_filter.mpr ⟨h₁, rfl⟩
    simp only [wire, hu, dite_true]
  have hi' (j : κ) : Set.InjOn (fun i => (wire j i, τ j i)) ↑(M j).support := by
    intro i h₁ i' h₂ he
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj he
    rw [hi j _ i h₁ h₄, hi j _ i' h₂ rfl] at h₃
    exact congrArg Subtype.val ((f j _).injective (Subtype.ext h₃))
  refine ⟨⟨fun j i => (wire j i, τ j i), hi', h.data⟩, fun _ _ => rfl, ?_⟩
  intro j i h₁
  change wire j i ∈ F j (τ j i)
  rw [hi j _ i h₁ rfl]
  exact Subtype.property _

/-- Check a clock without having to provide a witness for every
individual copy of every repeated control. -/
theorem Timetable.realize {τ : κ → ι → Fin d} (h : Timetable M a τ)
    (ha : ∀ j, 0 < a j) :
    ∃ s : Schedule M a d, ∀ j i, (s.link j i).2 = τ j i := by
  obtain ⟨s, hs, _⟩ := h.realize_ports ha (fun _ _ => univ)
    (fun j t => by simpa using h.capacity j t)
  exact ⟨s, hs⟩

end PauliReadout
