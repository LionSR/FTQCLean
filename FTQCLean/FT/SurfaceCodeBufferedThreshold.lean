/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowExperiment
import FTQCLean.FT.SurfaceWindowFront
import FTQCLean.FT.SurfaceWindowRealized
import FTQCLean.FT.SurfaceWindowPhysicalCut

/-!
# Adaptive surface-code threshold with rolling preparation feedback

Choose d = K + 2. Instead of retaining all the raw rounds of a
quadratic-length initialization, each check family fits at most d+1
detector rows, commits one slice and passes its future endpoints to
the next fit. Its rolling state takes at most 3(d+6)d² bits between
solves. This also applies to the preparations for folded Y and
distillation, including the two strips of each growth step.

The remaining recoveries use the full short record of one gadget.
Memory and surgery take d noisy rounds and a destructive terminal.
Growth takes at most d noisy rounds per strip and a destructive
terminal. The local tape bounds include the bridge and Bell words.
No constant-width buffer, efficient classical solver or bound on the
storage of controller decisions is asserted.

The source has classical input, adaptive Clifford and T, readout
and reset, with a positive instruction budget. All fault labels
are sampled before private measurements. The joint support may be
correlated. Physical pairing and wire naming are unrestricted.
Decoding, classical control and wire naming have zero latency.
The earlier full-history threshold remains available.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed (depth)
open Timed.SpaceTime (Resources resources unitSpace unitVolume)

/-- Separate space, time and size bounds for the same implementation
and fault law. See Resources for overlap, early-preparation and ratio
bounds, Short for whole local tape bounds, and Realized for the rolling
feedback and branchwise wire and controller certificates. -/
theorem uniform_threshold :
    0 < rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let T := L * (1 + Real.log (N / ε))
      ∃ K r : ℕ, Short K ∧ Resources K r n k T ∧
        (Fintype.card (Timed.SpaceTime.Wire K r (Timed.Pad.width n)) : ℝ) ≤ (n + 1) * unitSpace T ∧
        (depth K r k : ℝ) ≤ 27617 * T ^ 2 + 192 * k * T ∧
        (Fintype.card (Timed.Space K r n k) : ℝ) ≤ (n + 1) * k * unitVolume T ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Timed.Space K r n k))
          (M : Timed.Marks Ω K r n k) (x : Logical.Bits n),
          (∀ ω : Ω, Realized path M x hk P ω T) ∧
          ∀ (μ : Ω → ℝ) (p : Timed.Space K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) p →
            (∀ l, p l ≤ rate) →
            let actual := layoutLaw path M x hk P μ
            let ideal := P.law (Logical.ket x)
            actual = outputLaw path M x hk P μ ∧
            IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨L, hL, choose⟩ := parameters
  refine ⟨rate_pos, L, hL, ?_⟩
  intro n k hk ε hε he N T
  have plan := choose (Timed.Pad.width n) k ε hε he
  rw [Timed.Pad.steps] at plan
  obtain ⟨K, r, hd, hr, pay⟩ := plan
  have h : Resources K r n k T := resources hd hr n hk
  refine ⟨K, r, short K, h, h.space, h.time, h.volume, ?_⟩
  intro Ω Y _ _ _ P path M x
  refine ⟨fun ω => realized path M x hk P ω h, ?_⟩
  intro μ p hμ noise hp actual ideal
  have a : actual = outputLaw path M x hk P μ := forget path M x hk P μ
  refine ⟨a, ?_⟩
  rw [a]
  obtain ⟨act, target, tv⟩ := bound path M x hk P hμ noise hp
  exact ⟨act, target, tv.trans pay⟩

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
