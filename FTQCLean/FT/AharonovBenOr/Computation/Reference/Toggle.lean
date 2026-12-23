/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Estimate

/-!
# Inclusive sums for processes with clean input and output channels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

open Function

variable [DecidableEq J] [Fintype J]

def guarded (u : Net G J A B) (d : Hardware G J) (E : Device Q C A) (D : Device Q B F)
    (x : J → Mode) : Process (Wire C Q) (Wire F Q) :=
  D.map.comp (((u.run (enabled x) d).map).comp E.map)

theorem included_maps (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (E : Device Q C A) (D : Device Q B F)
    (x : J → Mode) (s : Finset J) (ho : ∀ i ∈ s, i ∈ u.events) (hx : ∀ i ∈ s, x i = .actual) :
    inclusive (paths (guarded u d E D) x) s =
      D.map.comp ((u.evaluate (changes d x s)).comp E.map) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : changes d x ∅ = Net.switches (enabled x) d := by
      funext j g
      simp [changes]
    rw [total, he, Net.evaluate_run]
    rfl
  | @insert i F hi ih =>
    have hv := ho i (mem_insert_self _ _)
    have hf : ∀ j ∈ F, j ∈ u.events := fun j hj => ho j (mem_insert_of_mem hj)
    have he : ∀ j ∈ F, x j = .actual := fun j hj => hx j (mem_insert_of_mem hj)
    have ht : ∀ j ∈ F, update x i .ideal j = .actual := by
      intro j hj
      rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)), he j hj]
    rw [toggle, ih x hf he, ih _ hf ht,
      Net.changes_insert u d hu _ _ _ hv hi (hx i (mem_insert_self _ _)),
      LinearMap.sub_comp, LinearMap.comp_sub]

theorem unused_maps (u : Net G J A B) (d : Hardware G J) (E : Device Q C A) (D : Device Q B F)
    (x : J → Mode) (s : Finset J) {i : J} (hi : i ∈ s)
    (hv : i ∉ u.events) : inclusive (paths (guarded u d E D) x) s = 0 := by
  let T := guarded u d E D
  have he : paths T (update x i .ideal) = paths T x := by
    funext S
    refine coefficients_congr fun U _ => ?_
    have hh : u.evaluate (Net.switches (enabled (mask (update x i .ideal) U)) d) =
        u.evaluate (Net.switches (enabled (mask x U)) d) := by
      apply Net.evaluate_eq
      intro j hj
      have hji : j ≠ i := fun h => hv (h ▸ hj)
      funext g
      simp [Net.switches, enabled, mask, hji]
    simp only [T, guarded, ← Net.evaluate_run, hh]
  rw [← insert_eq_of_mem hi, toggle, he, sub_self]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
