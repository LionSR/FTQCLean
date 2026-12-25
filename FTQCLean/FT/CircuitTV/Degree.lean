/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Locality
import FTQCLean.FT.CircuitMemory.Degree

/-!
# The degree of the time-varying detector error model

For a sub-schedule (`TSched.IsSub`) whose kept detectors compare checks of equal support, the
footprint relation of `memDemT` is the relation `CSSExtraction.Rel` of the layout, so its degree
is bounded by the same constant `memDelta W cX cZ` as for the fixed-schedule memory, where `cX`,
`cZ` are the slot degrees of the layout.

## Main results

* `TVExtraction.degree_memDemT_le`.
-/

open Finset Matrix FlatCircuit CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

/-- **The degree bound** of the time-varying detector error model. -/
theorem degree_memDemT_le (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hconst : ∀ d ∉ E, ConstAt S d) (w : Fin (circT S).numMeas → F2) {cX cZ : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    ((memDemT S E w).adjGraph.neighborFinset μ).card ≤ memDelta S.sh.W cX cZ :=
  degree_le_memDelta (memDemT S E w) hX hZ (fun _ _ h => H_support hsub E hconst w h) μ

end TVExtraction
