/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Headline

/-!
# Transport a process between register types without dropping its reference system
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

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W Z : Alphabet T} {μ ε η δ : ℝ}

def bridgeMap (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q)) :
    Process (Wire C T) (Wire F T) →ₗ[ℂ] Process (Wire A Q) (Wire B Q) where
  toFun M := D.map.comp (M.comp E.map)
  map_add' _ _ := by simp only [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' _ _ := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem bridgeMap_apply (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q)) (N : Device T C F) :
    bridgeMap E D N.map = (D.comp (N.comp E)).map := by
  apply LinearMap.ext
  intro M
  rw [KrausFamily.map_comp, KrausFamily.map_comp]
  rfl

theorem bridgeMap_bound (he : E.IsTP) (hd : D.IsTP)
    {M : Process (Wire C T) (Wire F T)} (hm : Diamond M η) (hη : 0 ≤ η) :
    Diamond (bridgeMap E D M) η := by
  change Diamond (D.map.comp (M.comp E.map)) η
  simpa only [one_mul, mul_one] using
    (Diamond.tp hd).comp (hm.comp (Diamond.tp he) hη) zero_le_one

variable [DecidableEq J] [Fintype J]

theorem Complete.transport {Y : (J → Mode) → Process (Wire C T) (Wire F T)}
    (h : Complete Y η) (he : E.IsTP) (hd : D.IsTP) (hη : 0 ≤ η) :
    Complete (fun x => bridgeMap E D (Y x)) η := by
  have hh (U) : paths (fun x => bridgeMap E D (Y x)) (active J) U =
      bridgeMap E D (paths Y (active J) U) := by
    refine subdraw_unique _ (fun S => bridgeMap E D (paths Y (active J) S)) U ?_
    intro S _
    rw [← map_sum, paths, paths, subdraws, subdraws]
  intro S
  rw [inclusive, sum_congr rfl (fun U _ => hh U), ← map_sum]
  exact bridgeMap_bound he hd (h S) (pow_nonneg hη _)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
