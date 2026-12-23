/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Reports
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Mixture

/-!
# Joint faults over an arbitrary encoded quantum input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open PhysicalClock SignedClock RecordChronology

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} [Fintype O] [DecidableEq O]

theorem AlignedTests.stochastic [DecidableEq (sites m r J)] (h : AlignedTests c v P R u o w r)
    (ρ : Act Q A A) (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1) (f : Wire B Q → O) :
    let T := (Terminal.root G o).compile P R r
    let b := P.compile r u
    ∀ hn, StateBound (T.timeline b hn) ((repeatedEncode c r A).map ρ) (f ∘ R.ballot r B)
      (born f (u.ideal.map ρ)) (strength m w) (2 * amount m w r (Fintype.card J)) := by
  intro T b hn
  obtain ⟨t, U, s, h, g⟩ := h
  refine state_mixture t s _ _ ((repeatedEncode c r A).map_posSemidef hp) ?_ _
    (born_dist _ (u.ideal.map_posSemidef hp) ?_) ?_
  · rw [KrausFamily.trace_map (repeatedEncode_tp c r A), ht]
  · rw [KrausFamily.trace_map u.ideal_tp, ht]
  exact fun _ hF hG => exact_state h g hF hG ρ f hn

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
