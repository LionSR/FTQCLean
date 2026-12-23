/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Reset
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetGuard

/-!
# Recovery on the actual child occurrences

A numbered net and its erasure have identical histories after
forgetting occurrence names. Two such nets sharing one marked
budget give a handoff on all input states. The location law can
be arbitrarily correlated.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) {m : ℕ}

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

variable {u : Stage (polynomialAlphabet p) m (positionsOf I) one one}

theorem repair_run (he : u.forget = f.physicalRepair.net)
    (h : Fin m → Bool) (d : LevelReduction.Hardware G₁ (Fin m)) (i : (u.run h d).Index) :
    f.physicalRepair.act (u.fired h) (stripOne (LevelReduction.blocks ((u.run h d).op i))) := by
  have hb := Net.run_branch h d u i
  rw [he] at hb
  exact ⟨_, hb, rfl⟩

theorem installed_repair (he : u.forget = f.physicalRepair.net) (hd : u.events.Nodup) :
    Repair (f.polynomialCoding hp hk) u := by
  apply Repair.of_channels hd
  · intro d i
    have hb := f.repair_run he (fun _ => false) d i
    rw [Net.fired_false] at hb
    exact f.physical_repair_restores hk hb
  intro h ht d i
  exact f.physical_repair_confines hk ((u.fired_le h hd).trans ht) (f.repair_run he h d i)

def repairStage : Stage G₁ f.physicalRepair.size Γi one one :=
  Script.place f.physicalRepair.net le_rfl

theorem repair_stage : f.repairStage.events.Nodup ∧ f.repairStage.Timed ∧
    f.repairStage.ticks = f.physicalRepair.time ∧
    f.repairStage.space = f.physicalRepair.space ∧
    Repair (f.polynomialCoding hp hk) f.repairStage := by
  let P := f.physicalRepair
  have hd := Script.place_once P.net le_rfl
  exact ⟨hd, (Script.place_timed P.net le_rfl).mpr P.timed, Script.place_ticks _ _,
    Script.place_space _ _, f.installed_repair hp hk (Script.place_forget P.net le_rfl) hd⟩

theorem two_repair_handoff (hk : 0 < f.budget) {a b A B}
    (ha : f.physicalRepair.act a A) (hb : f.physicalRepair.act b B) (hn : a + b ≤ 1) :
    f.Handoff b (B * A) := by
  refine f.handoff_both (a := a) (by omega)
    (fun _ h => f.physical_repair_sector hk (by omega) ha h)
    (fun _ h => f.physical_repair_sector hk (by omega) hb h) ?_
  by_cases h : a = 0
  · subst a
    exact Or.inl ⟨rfl, f.physical_repair_reset ha⟩
  have hz : b = 0 := by omega
  subst b
  exact Or.inr ⟨rfl, f.physical_repair_reset hb⟩

private theorem strip_product {X : Ports} (A B : Act X one one) :
    stripOne (A * B) = stripOne A * stripOne B := by
  unfold stripOne
  rw [Matrix.submatrix_mul_equiv]

theorem installed_handoff (hk : 0 < f.budget) {v : Stage G₁ m Γi one one}
    (hu : u.forget = f.physicalRepair.net) (hv : v.forget = f.physicalRepair.net)
    (hd : (u.thenDo v).events.Nodup)
    (h : Fin m → Bool) (hh : tally h ≤ 1) (d : LevelReduction.Hardware G₁ (Fin m))
    (i : ((u.thenDo v).run h d).Index) :
    f.Handoff (v.fired h) (stripOne
      (LevelReduction.blocks (((u.thenDo v).run h d).op i))) := by
  have ht := ((u.thenDo v).fired_le h hd).trans hh
  rw [Net.fired, Net.events, List.filter_append, List.length_append] at ht
  have hor := f.two_repair_handoff hk (f.repair_run hu h d i.2) (f.repair_run hv h d i.1) ht
  change f.Handoff _ (stripOne (LevelReduction.blocks ((v.run h d).op i.1 * (u.run h d).op i.2)))
  rw [blocks_mul, strip_product]
  exact hor

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
