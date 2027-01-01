/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Execution

/-!
# Adaptive surface-code threshold with bounded physical space

A single positive rate works at every instruction budget, including
early returns and the width-zero register. The compiler starts from
a classical word and reserves every physical location on one clock.
It returns a joint draw of a circuit layout and the visible outcome.
Each layout uses the same finite pool of physical wire labels.

The layout is a reservation. Both alternatives of a pair, inactive
factory outputs and unused suffixes may be reserved. The matching
of live products and the occupied qubits at each layer are determined
by controller reports available by that layer. Forgetting the layout
gives the simultaneous physical law with every reject retained.

The source for CircuitLayout.Sim is a sequence of whole-register
instructions including work and idles. Preparations, gates, waits
and readouts use the same local-stochastic Pauli ledger as the
native clock theorem. Pairing and relabelling are unrestricted.
Classical feed-forward and full-history decoding are instantaneous
and noiseless. No spatial geometry or bounded decoder window is assumed.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

/-- Separate space, time and size bounds for the same implementation
and fault law. See Resources for overlap, early-preparation and ratio
bounds, and Realized for the branchwise wire and controller certificates. -/
theorem uniform_threshold :
    0 < rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let T := L * (1 + Real.log (N / ε))
      ∃ K r : ℕ, Resources K r n k T ∧
        (Fintype.card (Wire K r (Pad.width n)) : ℝ) ≤ (n + 1) * unitSpace T ∧
        (depth K r k : ℝ) ≤ 27617 * T ^ 2 + 192 * k * T ∧
        (Fintype.card (Space K r n k) : ℝ) ≤ (n + 1) * k * unitVolume T ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Space K r n k))
          (M : Marks Ω K r n k) (x : Logical.Bits n),
          (∀ ω : Ω, Realized path M x hk P ω T) ∧
          ∀ (μ : Ω → ℝ) (p : Space K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
            (∀ l, p l ≤ rate) →
            let actual := outputLaw path M x hk P μ
            let ideal := P.law (Logical.ket x)
            actual = Timed.outputLaw path M x hk P μ ∧
            IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨hrate, L, hL, plan⟩ := Timed.uniform_threshold
  refine ⟨hrate, L, hL, ?_⟩
  intro n k hk ε hε he N T
  obtain ⟨K, r, hd, hr, _, _, use⟩ := plan n k hk ε hε he
  have h : Resources K r n k T := resources hd hr n hk
  refine ⟨K, r, h, h.space, h.time, h.volume, ?_⟩
  intro Ω Y _ _ _ P path M x
  refine ⟨fun ω => realized path M x hk P ω h, ?_⟩
  intro μ p hμ noise hp actual ideal
  have a : actual = Timed.outputLaw path M x hk P μ := forget path M x hk P μ
  refine ⟨a, ?_⟩
  rw [a]
  exact (use P path M x).2 μ p hμ noise hp

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
