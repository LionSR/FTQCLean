/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Digits

/-!
# Compose exact changes of logical register with both physical estimates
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
variable {e : KrausFamily (Wire U R) (Wire A Q)} {f : KrausFamily (Wire B Q) (Wire V R)}

theorem bridgeMap_comp (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q))
    (e : KrausFamily (Wire U R) (Wire A Q)) (f : KrausFamily (Wire B Q) (Wire V R))
    (M : Process (Wire C T) (Wire F T)) :
    bridgeMap e f (bridgeMap E D M) = bridgeMap (E.comp e) (f.comp D) M := by
  apply LinearMap.ext
  intro X
  change f.map (D.map (M (E.map (e.map X)))) = (f.comp D).map (M ((E.comp e).map X))
  rw [KrausFamily.map_comp, KrausFamily.map_comp]

variable [DecidableEq I] {x : Rows W I C F}

theorem average_comp {Ω : Type} [Fintype Ω] (p : FaultRecordLaw x.net.Live Ω)
    (d : ∀ s, Ω → x.Fault s) :
    bridgeMap e f (averageBoundary E D x p d) =
      averageBoundary (E.comp e) (f.comp D) x p d := by
  simp only [averageBoundary, combine, map_sum, map_smul, bridgeMap_comp]

theorem Implemented.adapt {u : Net G L A B} {P : Alphabet R} {v : Net P J U V}
    (h : Implemented E D x u μ ε) (he : e.IsTP) (hf : f.IsTP)
    (hv : bridgeMap e f u.ideal.map = v.ideal.map) (hp : 0 ≤ ε) :
    Implemented (E.comp e) (f.comp D) x v μ ε := by
  refine ⟨h.encoder.comp he, hf.comp h.decoder, h.timed, h.once, ?_, ?_⟩
  · intro Ω _ p hq d
    have hh := bridgeMap_bound he hf (h.joint Ω p hq d) hp
    rwa [map_sub, average_comp, hv] at hh
  intro d hd
  have hh := bridgeMap_bound he hf (h.coherent d hd) hp
  rwa [map_sub, bridgeMap_comp, hv] at hh

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
