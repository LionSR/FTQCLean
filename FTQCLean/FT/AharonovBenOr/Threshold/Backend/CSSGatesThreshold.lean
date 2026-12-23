/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.TheoremEleven
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.QubitThreshold

/-!
# The threshold on the actual elementary operations of G₂

The inputs are literal copies of the source bits. The cost is
charged after the placement into one-, two- and three-qubit
locations. The threshold is chosen before the source alphabet.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime
local instance btcss1699Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


theorem css_mixed :
    ∃ q : ℝ, 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Fault F,
          let out := z.law (supply r x) (f ∘ tallyBits r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q →
          ∀ d : ∀ F, z.Fault F,
          let out := z.sampled (supply r x) (f ∘ tallyBits r B) η d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate CSSGates.alphabet I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (supply r x)) (f ∘ tallyBits r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨q, hq, hs⟩ := joint_mixed_of_complete CSSGates.alphabet CSSGates.complete
  refine ⟨q, hq, ?_⟩
  intro b
  obtain ⟨C, hall⟩ := hs b
  refine ⟨C, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ := hall K hk J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun _ _ => hs.recorded, fun _ => hs.sampled, fun _ => hd.physical⟩
end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
