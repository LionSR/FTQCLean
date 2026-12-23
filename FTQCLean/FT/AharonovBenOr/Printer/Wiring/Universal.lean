/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Issued
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ComputableFourteen

/-!
# Theorem 14 on the file emitted by the compiler
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime jrjoint2321Inst1 jrjoint34one jrjoint34five
attribute [local irreducible] SignedClock.limit

open CircuitCode Turing FinitePrecision.BitTime

local notation "U" => LevelReduction.one
local notation "Sites" => positionsOf (Fin 13)
local notation "Q₁" => fieldPorts 17

/-- The fixed target implements the connected polynomial-code primitives.
Only the actual finite output of the printer is used to identify the
circuit that the classical processors and noise bound concern. -/
theorem theorem14_file (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) W) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, Issued M L R C u (Fintype.card A) k r l p q ε := by
  obtain ⟨q, hq, hv⟩ := executable_poly_universal W hw
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  refine ⟨M, L, R, C, c, fun J A B u ht ε he => ?_⟩
  have hp := Precision.request he
  obtain ⟨D, z, hz⟩ := h J A B u ht _ _ hp
  exact ⟨hp.log u.events_pos, hz.issue⟩

theorem theorem14_universal_file (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, Issued M L R C u (Fintype.card A) k r l p q ε :=
  theorem14_file _ (Target.complete W hw)

theorem theorem14_css_file :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) CSSGates.alphabet) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ l p, Issued M L R C u (Fintype.card A) k r l p q (FinitePrecision.radius k) := by
  obtain ⟨q, hq, hv⟩ := theorem14_css_polytime_entries
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  refine ⟨M, L, R, C, c, fun J A B u ht k => ?_⟩
  obtain ⟨D, z, hz⟩ := h J A B u ht k
  exact hz.issue

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
