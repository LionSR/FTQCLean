/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.PrimeGatesUniversalThreshold
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Literal
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Printed

/-!
# Regression checks on the prime polynomial hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open PolynomialMachine (cell twoCells threeCells registers)

local notation "Q" => fieldPorts p
local notation "C₁" => cell p
local notation "C₂" => Layout.pair (cell p) (cell p)
local notation "C₃" => Layout.pair (Layout.pair (cell p) (cell p)) (cell p)

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local irreducible] SignedClock.limit
attribute [local instance] Thirteen.prime

local notation "Gₚ" => printed p
local notation "Σₚ" => fieldPorts p
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)

local instance smallPrime : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance otherPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

example : (presentation 5).Valid := valid (by decide : 3 < 5)
example : Script.Complete (printed 7) := complete (by decide : 3 < 7)
example : Script.Complete (printed 17) := complete (by decide : 3 < 17)

example : listed (p := p) (.inl ⟨true, .reflect⟩) ∧
    ¬listed (p := p) (.inl ⟨true, .minus⟩) := third

example (hp : 2 < p) :
    FieldGate.reflected p ≠ (controlledAdd (id : F → F)).symm :=
  reflected_ne_inverse hp

example : ¬(root 2).im ≠ 0 := not_not.mpr real_binary

example (x y z : F) :
    multiply p ((x, y), z) = ((x + y * z, y), z) ∧
    (multiply p)⁻¹ ((x, y), z) = ((x - y * z, y), z) :=
  ⟨rfl, rfl⟩

example (u : U₅) (hu : u ∈ native p) :
    ∃ P : Run p, P.Exact u.val ∧ P.time = 1 ∧ P.size ≤ 5 ∧ P.space = 5 :=
  one_tick hu

example (hp : 3 < p) :
    Dense {u : U₅ | ∃ m : ℕ, 0 < m ∧ (printed p).Realizes
      (KrausFamily.single u.val : Device Q five five) m (5 * m)} :=
  theorem10_native hp

example : Alphabet.Replaces Gₚ (Target.alphabet (presentation p)) 3 15 := replaces

-- Same source and target. No installed synthesis or code hypotheses.
example (hp : 3 < p) :
    ∃ (g : Adapter Q₁ (words Q₁ Σₚ)) (a : Adapter Σₚ (words Σₚ Q₁))
      (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net Gₚ J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows Gₚ I (ports Σₚ r A) (ports Σₚ r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A Σₚ) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B Σₚ → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.net.Live Ω),
          (∀ i, law.rates i ≤ q) → ∀ d : ∀ mask, Ω → z.Fault mask,
          let out := z.law (Entrance.copies Sites Σₚ Q₁ r x) (f ∘ readQudits g a r B) law d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q →
          ∀ d : ∀ mask, z.Fault mask,
          let out := z.sampled (Entrance.copies Sites Σₚ Q₁ r x) (f ∘ readQudits g a r B) η d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate Gₚ I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (Entrance.copies Sites Σₚ Q₁ r x))
            (f ∘ readQudits g a r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := prime_mixed hp
  obtain ⟨C, hall⟩ := hs 3
  exact ⟨g, a, q, C, hq, hall Gₚ bounded⟩

example (hp : 3 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ C : Entrance.Budget,
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source (presentation p)) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℕ) (I : Ports) (z : Rows Gₚ I (ports Σₚ r A) (ports Σₚ r B)),
      C.Holds u z.net (Fintype.card A) ε := by
  obtain ⟨_, _, q, C, hq, hs⟩ := theorem14_prime hp (presentation p) (valid hp)
  refine ⟨q, hq, C, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, _, _, hc, _⟩ := hs J A B u ht ε he
  exact ⟨r, I, z, hc⟩

end

end FTQCLean.AharonovBenOr.PrimeGates
