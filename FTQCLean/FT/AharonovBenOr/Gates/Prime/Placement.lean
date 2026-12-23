/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Five

/-!
# Running each two-site word in a five-site group

Each ordered pair is given one of the three remaining qudits as
the borrowed register. No initial value of that register is used.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

def pairSet (p : ℕ) [Fact p.Prime] :
    Set (Matrix.unitaryGroup (Fin 2 → ZMod p) ℂ) :=
  relabel (finTwoArrowEquiv (ZMod p)) '' plane p

theorem plane_at (hp : 3 < p) {K : Subgroup U₅} (h : native p ⊆ K) :
    placements (Fin 5) Rest (pairSet p) ⊆ (K : Set U₅) := by
  rintro _ ⟨e, _, ⟨u, hu, rfl⟩, rfl⟩
  rw [← compose]
  let H := K.comap (located (active F e))
  have hm (g : Basic p) : primitive g ∈ H :=
    h (show located (active F e) (primitive g) ∈ native p from ⟨(e, g), rfl⟩)
  exact borrow hp hm hu

theorem projective (hp : 3 < p) (hu : Universal (plane p)) :
    Dense (Subgroup.closure (native p ∪ ScalarSet W) : Set U₅) := by
  let e : Slot := Fintype.equivOfCardEq (by decide)
  have hs : Universal (pairSet p) := hu.relabeling (finTwoArrowEquiv F)
  have h5 := (hs.extension e).projective
  apply h5.mono
  let H := Subgroup.closure (native p ∪ ScalarSet W)
  change Subgroup.closure _ ≤ H
  rw [Subgroup.closure_le]
  have hh : native p ⊆ (H : Set U₅) := fun _ h => Subgroup.subset_closure (.inl h)
  exact Set.union_subset (plane_at hp hh) (fun _ h => Subgroup.subset_closure (.inr h))

end

end FTQCLean.AharonovBenOr.PrimeGates
