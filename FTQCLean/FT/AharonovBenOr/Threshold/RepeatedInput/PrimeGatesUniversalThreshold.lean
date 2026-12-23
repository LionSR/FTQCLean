/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.PrimeGatesThreshold

/-!
# Theorem 14 with the physical alphabet from section 4.2

The target assumption reduces to the prime and its lower bound.
The n-factor in the width estimate is the source register width.
All remaining charges include the physical synthesis work.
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
local instance primefield1898Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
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

theorem theorem14_prime (hp : 3 < p) (K : Target.SetUp Σₚ) (hk : K.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ Σₚ)) (a : Adapter Σₚ (words Σₚ Q₁))
      (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows Gₚ I (ports Σₚ r A) (ports Σₚ r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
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
  obtain ⟨g, a, q, hq, hs⟩ := prime_mixed hp
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨g, a, q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  exact ⟨r, I, z, hn, ht', hc, hz⟩
end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
