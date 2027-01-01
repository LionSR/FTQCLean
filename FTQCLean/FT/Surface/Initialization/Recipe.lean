/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Parallel
import FTQCLean.FT.Surface.Initialization.Y

/-!
# The physical interface to a stabilizer preparation

The executable object returns actual normalized vectors and their
Born weights. Its proof supplies an ideal vector and a frame based
only on the physical draw. Neither is an input to the execution.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open SurfaceUniversal SurfaceGrowth PatchRegister
open Memory.Extraction (Stamp)
open Bell (pa Mask)
open Relay.Ledger (restrict)

noncomputable def physical (r : ℝ) := rate (r ^ 2 / 3)

theorem physical_pos {r : ℝ} (h : 0 < r) : 0 < physical r := rate_pos (by positivity)

theorem fraction {r : ℝ} (h : 0 ≤ r) (u : r ≤ 1) : r ^ 2 / 3 ≤ r := by nlinarith

theorem physical_le {r : ℝ} (h : 0 ≤ r) (u : r ≤ 1) : physical r ≤ r :=
  (rate_le (by positivity) ((fraction h u).trans u)).trans (fraction h u)

structure Recipe (P : Type) [Fintype P] [DecidableEq P] where
  Event : Type
  [finite : Fintype Event]
  run : {Ω : Type} → (Ω → Finset Event) → (Ω → Event → Stamp) → Ω → Draw (Block P)

attribute [instance] Recipe.finite

namespace Recipe

variable {P : Type} [Fintype P] [DecidableEq P]

structure Model (C : Recipe P) where
  goal : (P → F2) → ℂ
  error : {Ω : Type} → (Ω → Finset C.Event) → (Ω → C.Event → Stamp) → Ω → Mask P
  sound : ∀ {Ω : Type} path labels (ω : Ω),
    (C.run path labels ω).Ensures (fun u => Scanned.Phase u.ket (pa (error path labels ω) *ᵥ goal))
  cost : ∀ {Ω : Type} (path : Ω → Finset C.Event) labels {ρ : C.Event → ℝ} {r : ℝ},
    (∀ i, 0 ≤ ρ i) → (∀ i, ρ i ≤ physical r) → 0 ≤ r → r ≤ 1 →
      Charges path ρ univ (fun ω => support (error path labels ω)) r

noncomputable def Model.restate {C : Recipe P} (D : Model C) {v : (P → F2) → ℂ}
    (h : Scanned.Phase D.goal v) : Model C where
  goal := v
  error := D.error
  sound path labels ω :=
    (D.sound path labels ω).mono (fun _ s => chain s (displace _ h))
  cost := D.cost

end Recipe

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

noncomputable def circuit : Recipe P where
  Event := B.Location
  run path labels ω := B.sample plus (B.draw path labels ω)

noncomputable def model : (B.circuit plus).Model where
  goal := B.goal plus
  error path labels ω := B.residual plus (B.draw path labels ω)
  sound path labels ω := B.sampled plus (B.draw path labels ω)
  cost := by
    intro Ω path labels ρ r pos bound hr hu
    exact (B.charges plus path labels pos bound (by positivity)
      ((fraction hr hu).trans hu)).mono
      Subset.rfl (fun _ => Subset.rfl) (by positivity) (fraction hr hu)

theorem capacity : Fintype.card (B.circuit plus).Event ≤ 84 * (Fintype.card P + 1) ^ 2 := by
  refine B.table.volume.trans ?_
  rw [Fintype.card_prod, Memory.Extraction.beat_count]
  simp only [Layout.Frames, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have h := Nat.mul_le_mul_left (Fintype.card P + 1) (Nat.add_le_add B.x.count B.z.count)
  nlinarith

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
