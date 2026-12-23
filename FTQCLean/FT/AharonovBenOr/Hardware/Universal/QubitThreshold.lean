/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.QubitCompiler
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Variation
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.SourceWidth

/-!
# Theorem 14 for timed qubit circuits

The target chooses just one positive threshold. The source chooses
three polynomial overheads. The circuit and its depth work for all
inputs, classical postprocessing and admissible noise simultaneously.
The first statement allows bounded mixed sources. The second gives
the input-qubit space bound for a Definition 19 source with waits.
The last bound uses the unhalved distance of footnote 3 on page 1223.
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
local instance dx2173Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


theorem theorem14_mixed (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet W) I (bundle r A) (bundle r B)),
        z.Numbered ∧ z.Timed ∧ C.Holds u z u.space ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
          z.LocalOutput (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q (ε / 2) := by
  obtain ⟨Y, hy, hs⟩ := universal_qubits W hw
  refine ⟨Y.threshold, hy, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs b
  refine ⟨(Entrance.charges w d Storage Period Count (5 * Y.width) Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.numbered, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩

theorem theorem14_qubits (K W : Target.SetUp bit) (hk : K.Valid) (hw : W.Valid) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet W) I (bundle r A) (bundle r B)),
        z.Numbered ∧ z.Timed ∧ C.Holds u z (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
        ∀ η : ℝ, 0 ≤ η → η < q →
        ∀ d : PostGate (Target.alphabet W) I, d.Within η →
          let out := z.noisy d.after (Entrance.density (supply r x)) (f ∘ tallyBits r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨q, hq, hs⟩ := theorem14_mixed W hw
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f η hη h d hd
  obtain ⟨ho, hδ⟩ := hz x O f η hη h d.after (hd.close hη)
  exact ⟨ho, Entrance.variation_le hδ⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
