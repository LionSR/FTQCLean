/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Deployment
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.ComputableAdapter
import FTQCLean.FT.AharonovBenOr.Printer.File.Output
import FTQCLean.FT.AharonovBenOr.Printer.File.Accuracy

/-!
# Polynomial-time fabrication for mixed inputs with polynomial-time entries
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
local instance jrjoint2321Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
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

structure ProtectedFile {K W : Alphabet bit} (M : Printer K W) (C : Entrance.Budget)
    {A B : Ports} (u : Net K J A B) (n k r : ℕ) {I : Ports}
    (z : Rows W I (bundle r A) (bundle r B)) (q ε : ℝ) : Prop where
  printed : M.Fabricates u k z (orderBits r A) (orderBits r B)
  once : z.net.events.Nodup
  timed : z.net.Timed
  cost : C.Holds u z.net n ε
  robust : ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
      (f : LevelReduction.Wire B bit → O),
    physicalAccuracy z (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q ε

/-- A single backend and a single error threshold work for all sources.
For each fixed finite source with polynomial-time entries, one machine outputs the
complete protected hardware circuit, including both boundary stages. -/
theorem polytime_entries (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ (K : Alphabet bit) [Finite K.Symbol], PolySource K →
    ∃ (M : Printer K W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u u.space k r z q ε := by
  obtain ⟨Y⟩ := JointBackend.exists_of_complete ⟨false⟩ hw
    (panel.bounded (polynomial_bounded 17)) Count
  refine ⟨Y.threshold, Y.positive, ?_⟩
  intro K _ hk
  let : Finite (liftBit.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨w, d, _, ⟨R⟩⟩ := installed_poly_bank (hk.gates liftBit)
  let c := offset w d
  obtain ⟨M, hm⟩ := hardware_machine liftBit panel R sourceBook sourceLoader sourceDecoder
    Y.compiler c
  let C := Entrance.charges (work w d) d Storage Period Count (5 * Y.width) Y.ticks Y.slots
  refine ⟨M, adjusted c C, c, ?_⟩
  intro J A B _ _ u ht k ε hp
  obtain ⟨I, z, hs, hz⟩ := deployed_file R Y u ht k
  have hc := hz.cost.budget (reserve_pos _ _ _)
  refine ⟨I, z, ⟨⟨_, hm (query u k), hs⟩, hz.once, hz.timed,
    bill hc hp.positive hp.efficient, ?_⟩⟩
  intro x O _ _ f
  obtain ⟨ho, hd⟩ := hz.robust x O f
  exact physical_of_reserve hp ho hd

theorem polytime_mixed (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ (K : Alphabet bit) [Finite K.Symbol], Source K →
    ∃ (M : Printer K W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u u.space k r z q ε := by
  obtain ⟨q, hq, h⟩ := polytime_entries W hw
  exact ⟨q, hq, fun K _ hk => h K hk.poly⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
