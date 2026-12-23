/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialRepairChecks
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialRule
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.SectorObstruction
import FTQCLean.FT.AharonovBenOr.Network.Response.PhysicalThreshold
import FTQCLean.FT.AharonovBenOr.Network.Induction.Allocation

/-!
# The full protected SUM as a member of a recursive gate library

A translation to the flat circuit language is required to agree
as a completely positive map, on all input matrices, at the same
marked physical addresses. It may use different internal records.
Both passes, private work wires and charged waits in the native
interpreter are retained in this test.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {G : Alphabet (fieldPorts p)} {m : ℕ} {w : Waits I p}

structure SumWiring (u : Stage G m Γi two two)
    (e : f.GuardClock (withTurns w) ↪ Fin m) where
  first : LevelReduction.Hardware G (Fin m) → f.NativeStation (withTurns w)
  second : LevelReduction.Hardware G (Fin m) → f.NativeStation (withTurns w)
  map_eq : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ a,
    (u.run h a).map =
      (f.protectedSUM hp e (slotSet h) (first a) (second a)).map

include hk in
theorem sum_from_wiring {u : Stage G m Γi two two}
    {e : f.GuardClock (withTurns w) ↪ Fin m} (a : f.SumWiring hp u e)
    (hd : u.events.Nodup) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    grouping (u.path h) ≤ f.sumContract := by
  have he : u.path h ≤ f.nativeResponse hp e (slotSet h) := by
    rw [u.path_eq_span_histories h hd]
    apply Submodule.span_le.mpr
    rintro _ ⟨d, i, rfl⟩
    refine channel_span (U := f.nativeResponse hp e (slotSet h)) (a.map_eq h ht d) ?_ i
    exact fun j => Submodule.subset_span ⟨a.first d, a.second d, j, rfl⟩
  rintro _ ⟨T, hT, rfl⟩
  exact f.native_local_rule hp e _ hk ((slot_hits e h).trans ht) (blocks_mem (he hT))

/-- A raw delay agrees on clean encoded inputs but is not a
substitute for a protected wait on the recursive boundary. -/
theorem raw_not_procedure {u : Stage G m Γi one one} {V : Device Σp one one}
    (hd : u.events.Nodup) (h : (1 : Act Ωb one one) ∈ grouping (u.path (fun _ => false))) :
    ¬ PhysicalProcedure (f.polynomialProbes hp hk) V u := by
  intro hv
  exact f.raw_delay_excluded hp _ ((hv.procedure hd).local_inclusion hd _
    (by rw [tally_false]; decide) h)

inductive RoutedRepair : {m : ℕ} → {A : Ports} → Stage G m Γi A A → Prop where
  | single {m : ℕ} {u : Stage G m Γi one one} {j : Bool} {z : Waits I p}
      {e : f.NativeClock (withTurns z) ↪ Fin m}
      (a : f.RepairWiring hp u j e) : RoutedRepair u
  | index {m n : ℕ} {A : Ports} {u : Stage G n Γi A A}
      (e : Fin n ↪ Fin m) (hu : RoutedRepair u) : RoutedRepair (u.index e)
  | pair {m : ℕ} {A B : Ports} {u : Stage G m Γi A A} {v : Stage G m Γi B B}
      (hu : RoutedRepair u) (hv : RoutedRepair v) : RoutedRepair (pairStages u v)
  | move {m : ℕ} {A B : Ports} {u : Stage G m Γi A A} (e : B ≃ A)
      (hu : RoutedRepair u) : RoutedRepair (moveStage e u)

theorem routed_repair {A : Ports} {u : Stage G m Γi A A}
    (h : f.RoutedRepair hp u) (hd : u.events.Nodup) :
    Repair (f.polynomialCoding hp hk) u := by
  induction h with
  | single a => exact f.repair_from_wiring hp hk a hd
  | index e _ a => exact .index (a (Net.only_once hd)) e
  | pair _ _ a b =>
    have hs := List.nodup_append.mp hd
    exact .pair (a hs.1) (b hs.2.1)
  | move e _ a => exact .move e (a hd)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
