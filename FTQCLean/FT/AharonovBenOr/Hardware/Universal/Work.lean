/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Initialize
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Workspace

/-!
# Paid workspace operations before and after synthesis
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open PolynomialDensity

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

open PolynomialMachine (freshState report columnsOf selectRow)

variable (L : Layout Q X) (M : Layout Q Y) [Nonempty M.ports]
variable [Nonempty L.ports]

def allocate : Program T₁ L (L.pair M) :=
  ((hold T L).par (load T M) ((hold_time T L).trans (load_time T M).symm)).route
    (Wiring.addRight L) (Wiring.refl _)

def release : Program T₁ (L.pair M) L :=
  ((hold T L).par (unload T M) ((hold_time T L).trans (unload_time T M).symm)).route
    (Wiring.refl _) (Wiring.addRight L)

variable [DecidableEq X] [DecidableEq Y]

theorem allocate_matrix :
    (allocate T L M).Exact (columnsOf fun x => (x, origin T M)) := by
  intro W ht
  obtain ⟨A, ha, rfl⟩ := Program.route_act ht
  rw [(hold_exact T L).par (load_exact T M) _ _ ha]
  ext z x
  change ((1 : Matrix X X ℂ) z.1 x) * freshState (origin T M) z.2 () = _
  simp [Matrix.one_apply, freshState, columnsOf, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem release_matrix {W : Matrix X (X × Y) ℂ} (h : (release T L M).act 0 W) :
    ∃ y, W = selectRow X y := by
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  obtain ⟨B, C, hb, hc, rfl⟩ := Program.par_clean ha
  obtain ⟨y, rfl⟩ := unload_row T M hc
  rw [hold_exact _ _ _ hb]
  refine ⟨y, ?_⟩
  ext x z
  change ((1 : Matrix X X ℂ) x z.1) * report y () z.2 = _
  simp [Matrix.one_apply, report, selectRow, ite_and]
  split_ifs <;> rfl

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
