/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Mixed

/-!
# The universal source and an exact bound on the size of the request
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
local instance jrjoint1767Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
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

theorem polytime_universal (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, hv⟩ := polytime_mixed W hw
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  let := source_finite hf
  obtain ⟨M, C, c, h⟩ := hv _ (source_valid hk ha)
  refine ⟨M, C, c, ?_⟩
  intro J A B u ht k ε hp
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨I, z, hz⟩ := h J A B u ht k ε hp
  rw [(Target.source_width u).1] at hz
  exact ⟨I, z, hz⟩

theorem ProtectedFile.run {K W : Alphabet bit} {M : Printer K W} {C : Entrance.Budget}
    {A B : Ports} {u : Net K J A B} {n k r : ℕ} {I : Ports}
    {z : Rows W I (bundle r A) (bundle r B)} {q ε : ℝ}
    (h : ProtectedFile M C u n k r z q ε) :
    ∃ l, OnMenu M.menu l ∧
      Nonempty (TM2OutputsInTime M.program.bundle (input M.read (query u k))
        (some (file M.write l))
        (M.cost.eval (4 * k + 4 * Fintype.card A + 2 * Fintype.card B +
          (file M.read (encode u)).length + 5))) ∧
      CircuitCode.count l = z.net.events.length ∧
        Scheduled z (orderBits r A) (orderBits r B) l := by
  obtain ⟨l, ⟨hl, ht⟩, hs⟩ := h.printed
  rw [query_length] at ht
  exact ⟨l, hl, ht, hs.occurrences, hs⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
