/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Incidence

/-!
# A bound on all minimum-weight parity estimates at the deadline

The fault law is on physical occurrences in the entire merge
reservation. Pull back the connected-set witness along the
injection of the shortened graph. The cost depends on the number
of reports used and is independent of any later rounds.
-/

open Finset Matrix ZFrame SurfaceComputation
open ComposableFT (clusterBound)
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Short

open Time.Detector (pack)

variable {r : ℕ} (hr : r ≤ T)

def risk (f : Ledger m T) := Frontier.AtRisk (shorten hr (errors f))

noncomputable def cost (m r : ℕ) (q : ℝ) :=
  clusterBound (Fintype.card (Time.Detector.Slot m r)) 10 (Time.distance m r) q

variable {Ω : Type} (path : Ω → Support m T) (labels : Ω → Location m T → Stamp)
  {p q : ℝ}

theorem charged (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hsmall : p ≤ q ^ 17 / 357) (hc : 2 * Real.exp 1 * 10 * Real.sqrt q < 1) :
    Witnessed path (fun _ => p) univ (fun ω => risk hr (Merged.draw path labels ω))
      (cost m r q) := by
  have a := Frontier.any_min hq (by exact_mod_cast hc) (effective hr path labels)
  refine (Initialization.narrow (contacts m T) (assign hr)).transfer path
    (S := univ.map (Function.Embedding.refl _)) (fun _ => hp) hq hu
    (fun _ => by exact_mod_cast hsmall) (reached hr path labels) ?_
  simpa only [effective, F2.indicator_support, Time.Detector.history_pack, risk, cost] using a

open scoped Classical in
theorem tail [Fintype Ω] (μ : Ω → ℝ) (pos : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hsmall : p ≤ q ^ 17 / 357)
    (hc : 2 * Real.exp 1 * 10 * Real.sqrt q < 1) :
    ∑ ω with risk hr (Merged.draw path labels ω), μ ω ≤ cost m r q :=
  Witnessed.prob_le pos noise (charged hr path labels hp hq hu hsmall hc)

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
