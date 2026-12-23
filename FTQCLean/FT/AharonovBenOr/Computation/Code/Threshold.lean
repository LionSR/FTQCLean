/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Facilities
import FTQCLean.FT.AharonovBenOr.Computation.Code.Source
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.RepeatedQuditThreshold

/-!
# Theorems 12 and 13 from clean correction and universal letters

The code used for execution may differ from the supplied one.
The existence proof needs only the latter's clean range clause.
It derives both laboratory operations and chooses a single clock
for the two stated physical models.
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
local instance rcqudit2019Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


open ComputationCode

/-- Both existential conclusions for a family consisting of
Definition 19 gates, the allowed ancillary operations and possibly
additional square unital gates. The supplied recovery has no noisy
correctness premise. The output alphabet is the input family with
the one-wire waits of Definition 5. -/
theorem theorem12_13 {T : Ports} (G : Alphabet T) (W : Target.SetUp T)
    (hw : W.Valid) (hu : Letters G W) (hb : Basic W G) (c : RangeWitness G.clocked) :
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
          (η ≤ 1 → ∀ d : ∀ F, z.Fault F,
            let out := z.sampled y report η d
            IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
          (∀ d : PostGate G.clocked I, d.Within η →
            let out := z.net.noisy d.after (Entrance.density y) report
            IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := repeated_mixed G.clocked (c.available hb hw hu)
  refine ⟨g, a, q, hq, ?_⟩
  intro b
  obtain ⟨C, hall⟩ := hs (max 1 b)
  refine ⟨C, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Alphabet.letters_ports u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (G.letters_bounded b) J A B u ht ε he
  rw [(Alphabet.letters_width u).1] at hc
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f η h₀ hr
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun h₁ => hs.sampled h₀ h₁ hr, hd.physical h₀ hr⟩
end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
