/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Thirteen

/-!
# Physical digit reports of the open-channel compiler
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

open scoped ComplexOrder
open SupportedChannel

/-- Measuring the output registers in the computational basis
and evaluating the comparison function on the resulting digits
has the asserted error. No physical comparison decoder is assumed. -/
theorem theorem14_open_measured :
    0 < channelRate ∧ ∀ b : ℕ, ∃ (C : Entrance.Budget) (E : Entrance.Polylog),
    ∀ K : Alphabet Q₁, K.Bounded b →
    ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℕ) (I : Ports) (z : Rows G₁ I
        (LevelReduction.region Sites r A) (LevelReduction.region Sites r B)),
      C.Holds u z.net u.space ε ∧
      (∀ X : Ports, (Fintype.card (LevelReduction.region Sites r X) : ℝ) ≤
        Fintype.card X * E.cost u.events.length ε) ∧
      Seam.Channel (comparison.load r A) (comparison.unpack r B) z u channelRate ε ∧
      ∀ ρ : Act Q₁ A A, ρ.PosSemidef → ρ.trace.re = 1 →
      ∀ (O : Type) [Fintype O] [DecidableEq O] (f : LevelReduction.Wire B Q₁ → O),
        let M := (comparison.load r A).map ρ
        let p := born f (u.ideal.map ρ)
        let g := f ∘ comparison.outcome r B
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.net.Live Ω),
          (∀ i, law.rates i ≤ channelRate) → ∀ d : ∀ F, Ω → z.Fault F,
          let out := Seam.stateLaw z M g law d
          IsProbDist out ∧ Entrance.variation out p ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ channelRate →
          ∀ d : PostGate G₁ I, d.Within η →
          let out := z.net.noisy d.after M g
          IsProbDist out ∧ Entrance.variation out p ≤ ε) := by
  refine ⟨channelRate_pos, fun b => ?_⟩
  obtain ⟨C, E, hall⟩ := theorem14_open.2 b
  refine ⟨C, E, ?_⟩
  intro K hK J A B u ht ε hε
  obtain ⟨r, I, z, hc, he, hh⟩ := hall K hK J A B u ht ε hε
  refine ⟨r, I, z, hc, he, hh, ?_⟩
  intro ρ hp hs O _ _ f
  exact ⟨fun _ _ => hh.stochastic hp hs f, fun _ h₀ h₁ d hd =>
    hh.local_report hp hs f d.after ((hd.close h₀).mono h₁)⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
