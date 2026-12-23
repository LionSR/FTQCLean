/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Machines

/-!
# Theorem 14 from polynomial-time scalar entries to executed physical bits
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

/-- The hardware is fixed before the source. The only numerical requirement
on the finite source is polynomial-time approximation of its scalar entries.
The classical control programs use no real oracles. -/
theorem theorem14_polytime_entries (W : Target.SetUp bit) (hw : W.Valid) :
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
      ∃ (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, hv⟩ := executable_poly_universal _ (Target.complete W hw)
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  refine ⟨M, L, R, C, c, fun J A B u ht ε he => ?_⟩
  have hp := Precision.request he
  exact ⟨hp.log u.events_pos, h J A B u ht _ _ hp⟩

/-- Native hardware and a unary request for a number of binary digits. -/
theorem theorem14_css_polytime_entries :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) CSSGates.alphabet) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q (FinitePrecision.radius k) := by
  obtain ⟨q, hq, hv⟩ := executable_poly_universal _ CSSGates.complete
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  exact ⟨M, L, R, C, c, fun J A B u ht k => h J A B u ht k _ (Precision.dyadic k)⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
