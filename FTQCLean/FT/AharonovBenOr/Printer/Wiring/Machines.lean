/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Run
import FTQCLean.FT.AharonovBenOr.Printer.File.Native

/-!
# End-to-end uniformity of synthesis, protection, preparation and readout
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

theorem executable_entries (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ (K : Alphabet bit) [Finite K.Symbol], PolySource K →
    ∃ (M : Printer K W) (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Execution M L R C u u.space k r z q ε := by
  obtain ⟨q, hq, hv⟩ := polytime_entries W hw
  refine ⟨q, hq, ?_⟩
  intro K _ hk
  obtain ⟨M, C, c, h⟩ := hv K hk
  obtain ⟨L, R, hh⟩ := classical_endpoints K M.read c
  refine ⟨M, L, R, C, c, ?_⟩
  intro J A B _ _ u ht k ε hp
  obtain ⟨I, z, hz⟩ := h J A B u ht k ε hp
  exact ⟨I, z, hz.execute (hh u k).1 (hh u k).2⟩

theorem executable_mixed (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ (K : Alphabet bit) [Finite K.Symbol], Source K →
    ∃ (M : Printer K W) (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Execution M L R C u u.space k r z q ε := by
  obtain ⟨q, hq, h⟩ := executable_entries W hw
  exact ⟨q, hq, fun K _ hk => h K hk.poly⟩

theorem executable_poly_universal (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) W) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, hv⟩ := executable_entries W hw
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  let := source_finite hf
  obtain ⟨M, L, R, C, c, h⟩ := hv _ (source_poly hk ha)
  refine ⟨M, L, R, C, c, fun J A B u ht k ε hp => ?_⟩
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨I, z, hz⟩ := h J A B u ht k ε hp
  rw [(Target.source_width u).1] at hz
  exact ⟨I, z, hz⟩

theorem executable_universal (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) W) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, h⟩ := executable_poly_universal W hw
  exact ⟨q, hq, fun K hk hf ha => h K hk hf ha.poly⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
