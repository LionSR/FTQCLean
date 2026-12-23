/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Complete
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.RepeatedQuditThreshold

/-!
# Threshold for mixed circuits on the printed polynomial hardware

Each stochastic fault may act jointly on the struck outputs
of a clock tick. The local diamond model is quantified separately.
The same timed circuit covers both.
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
local instance primefield2011Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

variable {p : ℕ} [Fact p.Prime]

local notation "Σₚ" => fieldPorts p
local notation "Gₚ" => PrimeGates.printed p

theorem prime_mixed (hp : 3 < p) :
    ∃ (g : Adapter Q₁ (words Q₁ Σₚ)) (a : Adapter Σₚ (words Σₚ Q₁))
      (q : ℝ), 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet Σₚ, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows Gₚ I (ports Σₚ r A) (ports Σₚ r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A Σₚ) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B Σₚ → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.net.Live Ω),
          (∀ i, law.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Fault F,
          let out := z.law (Entrance.copies Sites Σₚ Q₁ r x) (f ∘ readQudits g a r B) law d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q →
          ∀ d : ∀ F, z.Fault F,
          let out := z.sampled (Entrance.copies Sites Σₚ Q₁ r x) (f ∘ readQudits g a r B) η d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate Gₚ I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (Entrance.copies Sites Σₚ Q₁ r x))
            (f ∘ readQudits g a r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := repeated_mixed_of_complete Gₚ
    (PrimeGates.valid hp).alphabet_size (PrimeGates.complete hp)
  refine ⟨g, a, q, hq, ?_⟩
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
