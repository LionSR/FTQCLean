/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.Checks

/-!
# Smaller sign-preserving classes for pipelined readout

Record all differences from the first symbol pair, omitting one bit.
The joint map with any one row label is still onto, while conditioning
on any two row labels still leaves an even fiber. Accordingly a row
can be scheduled in batches of only `2b` gates regardless of `u`.
-/

open Function Symp.Checks.Latin

namespace PauliReadout.Latin

variable {t : ℕ} {Y : Type*} [AddCommGroup Y]

/-- The omitted bit is in the second letter of the first difference. -/
abbrev Letters (Y : Type*) := Fin 2 × Y

abbrev Phases (t : ℕ) (Y : Type*) := Letters Y × Y × Site t (Letters Y)

/-- The difference class of a site, for `u = t+2`. -/
def differences : Site (t + 2) (Letters Y) →+ Phases t Y where
  toFun w := ((w 1).1 - (w 0).1, (w 1).2.2 - (w 0).2.2, fun j => w j.succ.succ - w 0)
  map_zero' := by simp; rfl
  map_add' w v := by
    ext <;> simp <;> abel_nf

theorem differences_const (x : Letters Y × Letters Y) :
    differences (fun _ : Fin (t + 2) => x) = 0 := by
  simp [differences]
  rfl

theorem differences_onto : Surjective (differences (t := t) (Y := Y)) := by
  rintro ⟨x, y, f⟩
  refine ⟨Fin.cases 0 (Fin.cases (x, (0, y)) f), ?_⟩
  simp only [differences, Fin.isValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.cases_zero,
    Prod.fst_zero, sub_zero, Prod.snd_zero, Fin.cases_succ, Prod.mk.injEq, and_true]
  exact ⟨rfl, rfl⟩

theorem joint_differences (i : Bank (t + 2)) :
    Surjective ((label i).prod (differences (Y := Y))) := by
  rintro ⟨x, y⟩
  obtain ⟨w, hw⟩ := differences_onto y
  obtain ⟨z, hz⟩ := address_onto i.2 (x - label i w)
  have hl : label i (fun _ => z) = x - label i w := hz
  refine ⟨w + fun _ => z, Prod.ext ?_ ?_⟩
  · exact (map_add (label i) _ _).trans (by rw [hl, add_sub_cancel])
  exact (map_add differences _ _).trans (by rw [differences_const, hw, add_zero])

/-- There are `b^(2u-2)/2` classes. -/
theorem phase_card (t : ℕ) (Y : Type*) [Fintype Y] :
    2 * Fintype.card (Phases t Y) = Fintype.card (Letters Y) ^ (2 * t + 2) := by
  rw [Fintype.card_prod, Fintype.card_prod (α := Y), site_card, pow_add]
  rw [show Fintype.card (Letters Y) = 2 * Fintype.card Y by
    rw [Fintype.card_prod, Fintype.card_fin]]
  ring

end PauliReadout.Latin
