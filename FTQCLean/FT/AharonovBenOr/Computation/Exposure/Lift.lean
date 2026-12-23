/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Paths
import FTQCLean.FT.AharonovBenOr.Network.Response.VariationBound

/-!
# Inclusive sums for a linear experiment with a final quantum channel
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

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Function

variable [DecidableEq O] [DecidableEq J] [Fintype J]

def measuredAfter (u : Net G J A B) (d : Hardware G J)
    (M : Act Q A A) (D : KrausFamily (Wire B Q) (Wire C T))
    (f : Wire C T → O) (x : J → Mode) : O → ℝ :=
  born f (D.map ((u.run (enabled x) d).map M))

theorem toggle {N : Type} [AddCommGroup N] (T : (J → Mode) → N)
    (i : J) (x : J → Mode) (F : Finset J) :
    inclusive (paths T x) (insert i F) =
      inclusive (paths T x) F - inclusive (paths T (update x i .ideal)) F := by
  unfold inclusive
  rw [← sum_sub_distrib, sum_filter, sum_filter]
  exact sum_congr rfl fun _ _ => path_insert _ _ _ _ _

theorem included (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (M : Act Q A A) (D : KrausFamily (Wire B Q) (Wire C T))
    (f : Wire C T → O)
    (x : J → Mode) (F : Finset J) (ho : ∀ i ∈ F, i ∈ u.events) (hx : ∀ i ∈ F, x i = .actual) :
    inclusive (paths (measuredAfter u d M D f) x) F =
      born f (D.map (u.evaluate (changes d x F) M)) := by
  induction F using Finset.induction_on generalizing x with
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
      LinearMap.sub_apply, map_sub, read_sub]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
