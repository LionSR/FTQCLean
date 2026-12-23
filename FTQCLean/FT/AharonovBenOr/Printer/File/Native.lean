/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Bits
import FTQCLean.FT.AharonovBenOr.Printer.File.CSS

/-!
# The complete protected machine for native qubit hardware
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
local instance jrjoint2435Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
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

/-- Any inverse-closed universal presentation implemented by fixed
timed replacements over a pulsed hardware alphabet. -/
theorem theorem14_native_polytime {m t : ℕ} (P : Target.SetUp bit) (hp : P.Valid)
    (W : Alphabet bit) (h : W.Replaces (Target.alphabet P) m t)
    (ht : m ≤ t) (hn : 0 < t) (hs : W.Pulses) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q (FinitePrecision.radius k) :=
  theorem14_bits W (h.complete ht hn hs (Target.complete P hp))

theorem theorem14_css_polytime :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) CSSGates.alphabet) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q (FinitePrecision.radius k) :=
  theorem14_bits _ CSSGates.complete

/-- Fixed hardware on both sides, now with native source letters
including creation and destruction of wires. -/
theorem css_polytime :
    ∃ (q : ℝ) (M : Printer CSSGates.alphabet CSSGates.alphabet)
      (C : Entrance.Budget) (c : ℕ), 0 < q ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net CSSGates.alphabet J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        ProtectedFile M C u u.space k r z q (FinitePrecision.radius k) := by
  let : Finite CSSGates.alphabet.Symbol := inferInstanceAs (Finite CSSGates.Gate)
  obtain ⟨q, hq, hv⟩ := polytime_mixed _ CSSGates.complete
  obtain ⟨M, C, c, h⟩ := hv _ CSSGates.native_source
  exact ⟨q, M, C, c, hq, fun J A B _ _ u ht k =>
    h J A B u ht k _ (Precision.dyadic k)⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
