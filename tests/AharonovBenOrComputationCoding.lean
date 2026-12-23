/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.OpenCompiler

/-!
# The installed polynomial compiler handles open quantum circuits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets
open LevelReduction.ComputationCode

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)

-- Both ends may have different sizes. The machine is fixed before
-- the gate alphabet, the labels and the error target.
example {b : ℕ} (K : Alphabet Q₁) (hk : K.Bounded b)
    (u : Net K J A B) (ht : u.Timed) (hε : 0 < ε) :
    ∃ (r : ℕ) (I : Ports) (z : Rows G₁ I
        (LevelReduction.region Sites r A) (LevelReduction.region Sites r B)),
      Seam.Channel (comparison.load r A) (comparison.unpack r B) z u channelRate ε := by
  obtain ⟨_, _, h⟩ := theorem14_open.2 b
  obtain ⟨r, I, z, _, _, hh⟩ := h K hk J A B u ht ε hε
  exact ⟨r, I, z, hh⟩

-- A timeline without explicit waits would not satisfy this requirement.
example {K : Alphabet Q₁} {u : Net K J A B} [DecidableEq I]
    {z : Rows G₁ I (LevelReduction.region Sites r A) (LevelReduction.region Sites r B)}
    (h : Seam.Channel (comparison.load r A) (comparison.unpack r B) z u μ ε) :
    z.net.Timed ∧ z.net.events.Nodup :=
  ⟨h.timed, h.once⟩

example : 0 < channelRate ∧ channelRate ≤ 1 :=
  ⟨channelRate_pos, Seam.strength_le _ _⟩

#check Seam.read_link
#check Seam.coding_pull
#check Seam.Channel.local_report
#check theorem14_open
#check theorem14_open_measured

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
