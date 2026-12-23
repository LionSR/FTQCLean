/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Universal

/-!
# Integer requests compile at every binary precision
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
local instance jrjoint2149Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


open Turing CircuitCode

attribute [local instance] jrjoint34one jrjoint34five

local notation "U" => LevelReduction.one
local notation "H" => (panel.gates G₁)

/-- Here even the interface uses only the circuit and a natural number.
The caller gives the number of accuracy bits, with error at most two to
the negative of that number. -/
theorem theorem14_bits (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q (FinitePrecision.radius k) := by
  obtain ⟨q, hq, hv⟩ := polytime_universal W hw
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, C, c, h⟩ := hv K hk hf ha
  exact ⟨M, C, c, fun J A B u ht k => h J A B u ht k _ (Precision.dyadic k)⟩

/-- The very same implementation recovers the paper's arbitrary positive
tolerances by choosing a logarithmic number of accuracy bits. -/
theorem theorem14_polytime (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, hv⟩ := polytime_universal _ (Target.complete W hw)
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, C, c, h⟩ := hv K hk hf ha
  refine ⟨M, C, c, fun J A B u ht ε he => ?_⟩
  have hp := Precision.request he
  exact ⟨hp.log u.events_pos, h J A B u ht _ _ hp⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
