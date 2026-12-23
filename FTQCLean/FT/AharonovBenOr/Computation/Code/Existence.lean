/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Definition
import FTQCLean.FT.AharonovBenOr.Computation.Code.Threshold
import FTQCLean.FT.AharonovBenOr.Computation.Code.Log

/-!
# Existence in Theorems 12 and 13 for computation codes

The statements use the elementary gate types of page 1223 and
Definition 19. The existential witness is built by the alternative
universal compilation argument. Its correctness is independent of
the proposed induction over the given code's own schedule.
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
local instance rcqudit3307Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open ComputationCode

/-- The independent path experiment of Definition 8 with arbitrary
joint noise on each tick, chosen using the entire path. -/
theorem theorem12 {T S : Ports} {e ℓ : ℕ} (G : Alphabet T) (W : Target.SetUp T)
    (hb : Basic W G) (c : Definition20 G W S e ℓ) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (q : ℝ), 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters b).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows G.clocked I (ports T r A) (ports T r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
        ∀ η : ℝ, 0 ≤ η → η < q →
          let y := Entrance.copies Sites T Q₁ r x
          let report := f ∘ readQudits g a r B
          η ≤ 1 → ∀ d : ∀ F, z.Fault F,
            let out := z.sampled y report η d
            IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨g, a, q, hq, hs⟩ := theorem12_13 G W c.universal c.uses hb c.clean
  refine ⟨g, a, q, hq, ?_⟩
  intro b
  obtain ⟨C, hC⟩ := hs b
  refine ⟨C, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, hn, hz, hc, hy⟩ := hC J A B u ht ε he
  refine ⟨r, I, z, hn, hz, hc, ?_⟩
  intro x O _ _ f η h₀ hr
  exact (hy x O f η h₀ hr).1

/-- The tensor-local general model of equations (2.3) and (2.4).
The regularized estimate holds for every positive tolerance. In
the large-ratio regime the bare printed powers also hold. -/
theorem theorem13 {T S : Ports} {e ℓ : ℕ} (G : Alphabet T) (W : Target.SetUp T)
    (hb : Basic W G) (c : Definition20 G W S e ℓ) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (q : ℝ), 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters b).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows G.clocked I (ports T r A) (ports T r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        (ε ≤ 2 → 2 ≤ Real.log (u.events.length / ε) →
          (z.net.space : ℝ) ≤ Fintype.card A *
            Real.log (u.events.length / ε) ^ C.space.exponent ∧
          (z.net.ticks : ℝ) ≤ u.ticks * Real.log (u.events.length / ε) ^ C.time.exponent ∧
          (z.net.events.length : ℝ) ≤ u.events.length *
            Real.log (u.events.length / ε) ^ C.size.exponent) ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
        ∀ η : ℝ, 0 ≤ η → η < q →
          let y := Entrance.copies Sites T Q₁ r x
          let report := f ∘ readQudits g a r B
          ∀ d : PostGate G.clocked I, d.Within η →
            let out := z.net.noisy d.after (Entrance.density y) report
            IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨g, a, q, hq, hs⟩ := theorem12_13 G W c.universal c.uses hb c.clean
  refine ⟨g, a, q, hq, ?_⟩
  intro b
  obtain ⟨C, hC⟩ := hs b
  refine ⟨C, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, hn, hz, hc, hy⟩ := hC J A B u ht ε he
  refine ⟨r, I, z, hn, hz, hc, hc.plain he, ?_⟩
  intro x O _ _ f η h₀ hr
  exact (hy x O f η h₀ hr).2
end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
