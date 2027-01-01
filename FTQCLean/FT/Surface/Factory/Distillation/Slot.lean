/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Reports

/-!
# Interface to the existing surface register

Construct the repository's SlotBound and ReadOp directly on the
observations of the physical factories. The label is computed from
the actual flags and the selected state. The bound therefore covers
both acceptance of a wrong state and outright rejection, even when
the controller always goes on to consume a normalized state.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

open SurfaceDelivery Distillation

variable {Ω Loc : Type} {path : Ω → Finset Loc} {K r m k s n : ℕ} {N₀ p : ℝ}

namespace Grid

variable [DecidableEq Loc] (D : Grid path N₀ K r k s)

theorem slotBound (i : Fin k) (j : Fin s) (hp : 0 ≤ p) (small : p < threshold)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    SlotBound (pathAt D) (fun _ => p) (D i j).plant.region (status D i j)
      (factoryBound 15 3 3 (injWeight N₀ p) (21774 * cost p (K + 2)) r) := by
  have h := observed_witness (Draw.seed (reports D))
    ((D i j).plant.witnessed (D i j).separated hp small hr)
  have hit (t : Observation D) (he : status D i j t ≠ .good) :
      (D i j).plant.Bad (Draw.seed (reports D) t) :=
    Classical.byContradiction fun g => he (good_of_clear D i j t g)
  exact ⟨h.mono subset_rfl (fun t e => hit t (by simp [e])) le_rfl,
    h.mono subset_rfl hit le_rfl⟩

/-- Delivery to the older register interface. Its supplied word is
the detailed readout record. Its fault embedding and replacement
state come from the same physical site. -/
noncomputable def readOp (i : Fin k) (j : Fin s) {a b : Fin n} (ne : a ≠ b)
    (y : Observation D → PatchWord (K + 1)) :
    ReadOp (Observation D) Loc n (K + 2) (pathAt D) (status D i) where
  i := a
  j := b
  ne := ne
  emb := (D i j).port.read
  loc t := (D i j).port.flips (Draw.seed (reports D) t)
  hloc t := (D i j).port.fitsRead (Draw.seed (reports D) t)
  y := y
  φ := Target.ket (K + 1) .t
  hφ := Target.mem _ _
  out t := (state D i j t).ket
  k := j
  deliver := deliver D i j

theorem read_live (i : Fin k) (j : Fin s) {a b : Fin n} (ne : a ≠ b)
    (y : Observation D → PatchWord (K + 1)) (t : Observation D) :
    mass ((readOp D i j ne y).out t) = 1 := (state D i j t).unit

variable [Fintype Ω] [Fintype Loc] {μ : Ω → ℝ}

theorem prob_not_good (i : Fin k) (j : Fin s) (hp : 0 ≤ p) (small : p < threshold)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) :
    ∑ t with status D i j t ≠ .good, Draw.weightAt (reports D) μ t ≤
      factoryBound 15 3 3 (injWeight N₀ p) (21774 * cost p (K + 2)) r := by
  have law : fiberWeight (pathAt D) (Draw.weightAt (reports D) μ) = fiberWeight path μ :=
    Draw.path_eq (reports D) path μ
  exact Witnessed.prob_le (Draw.weight_nonneg _ hμ) (by rwa [law]) (slotBound D i j hp small hr).2

end Grid

end LatticeSurgery.Seam.Parallel.Register.Factory
