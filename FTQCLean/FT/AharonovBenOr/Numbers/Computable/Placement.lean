/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Lift
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Placement

/-!
# Polynomial-time entries on a larger gate register
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open PolynomialDensity BitTime

variable {N A B : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]

theorem poly_placed (e : N ≃ A × B) {U : Matrix.unitaryGroup A ℂ}
    (h : PolyEntries U.val) : PolyEntries (located e U).val := by
  intro i j
  change PolyNumber (factor e U.val i j)
  rw [factor_entry]
  split
  · exact h _ _
  exact PolyNumber.zero

theorem PolySet.relabeling (e : N ≃ A) {S : Set (Matrix.unitaryGroup A ℂ)}
    (h : PolySet S) : PolySet (relabel e '' S) := by
  rintro _ ⟨u, hu, rfl⟩
  exact (h u hu).reindex e

theorem PolySet.placed {Q : Type} [Fintype Q] [DecidableEq Q]
    {S : Set (Matrix.unitaryGroup (A → Q) ℂ)} (h : PolySet S) :
    PolySet (placements N B S) := by
  rintro _ ⟨e, u, hu, rfl⟩
  exact poly_placed _ (h _ hu)

end

end FTQCLean.AharonovBenOr.FinitePrecision
