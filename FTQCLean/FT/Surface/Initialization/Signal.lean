/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Suffix

/-!
# Logical content at an open boundary

On a product input one family of checks has a known initial value.
For the other family the first value is a gauge choice. Its logical
Pauli acts trivially on the prepared state, so in this family only
the outgoing syndrome has to be reproduced.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

/-- A family of checks on a patch and the corresponding logical observable. -/
structure Checks (P Q : Type) [Fintype P] [Fintype Q] where
  H : Matrix Q P F2
  line : P → F2
  sectionOf : (Q → F2) → P → F2
  onto : ∀ u, H *ᵥ sectionOf u = u
  count : Fintype.card Q ≤ Fintype.card P
  row : H.RowWeightLe 4
  col : H.ColWeightLe 2
  distance : ℕ
  area : Fintype.card P ≤ 4 * distance ^ 2
  protects : ∀ x, H *ᵥ x = 0 → hammingNorm x < distance → line ⬝ᵥ x = 0

open FrameDem

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] (A : Checks P Q) (known : Bool)

abbrev Site (P Q : Type) [Fintype P] := Fault P Q (Fintype.card P)

def report (g : Site P Q → F2) := FrameDem.record A.H g 0

theorem report_eq (g : Site P Q → F2) : A.report g = A.H *ᵥ data g 0 + flip g 0 := by
  rw [report, FrameDem.record, acc_zero]
  rfl

theorem report_add (f g : Site P Q → F2) : A.report (f + g) = A.report f + A.report g := by
  rw [report_eq, report_eq, report_eq, add_add_add_comm (A.H *ᵥ data f 0)]
  change A.H *ᵥ (data f 0 + data g 0) + _ = _
  rw [Matrix.mulVec_add]
  rfl

def lineAt (x : P → F2) : F2 := if known then A.line ⬝ᵥ x else 0

def state : (P → F2) →+ ((Q → F2) × F2) where
  toFun x := (A.H *ᵥ x, A.lineAt known x)
  map_zero' := by simp [lineAt]
  map_add' x y := by
    simp only [lineAt, Matrix.mulVec_add, dotProduct_add, Prod.mk_add_mk]
    split <;> simp

def signal : (Site P Q → F2) →+ ((Q → F2) × F2) where
  toFun g := (A.H *ᵥ final g + A.report g, A.lineAt known (final g))
  map_zero' := by
    have a : final (0 : Site P Q → F2) = 0 := by simp [final, data, funext_iff]
    have b : A.report 0 = 0 := by
      rw [report_eq]
      change A.H *ᵥ 0 + 0 = 0
      simp
    simp [a, b, lineAt]
  map_add' f g := by
    simp only [lineAt, final_add, Matrix.mulVec_add, report_add, dotProduct_add,
      Prod.mk_add_mk, add_add_add_comm (A.H *ᵥ final f) (A.H *ᵥ final g)]
    split <;> simp

variable [DecidableEq P] [DecidableEq Q]

theorem realize (g : Site P Q → F2)
    (hg : (Detector.dem A.H known (Fintype.card P)).H *ᵥ g = 0) :
    ∃ x, A.state known x = A.signal known g ∧ F2.support x ⊆ EndLayer.foot (F2.support g) := by
  have zero (h : known = true) : A.report g = 0 := by
    subst known
    exact Detector.initial _ hg
  by_cases large : Fintype.card P ≤ (F2.support g).card
  · have full : EndLayer.foot (F2.support g) = univ := by
      rw [EndLayer.foot, ite_eq_left large]
    rw [full]
    by_cases h : known = true
    · exact ⟨final g, by simp [state, signal, zero h], subset_univ _⟩
    exact ⟨A.sectionOf (A.H *ᵥ final g + A.report g),
      by simp [state, signal, A.onto, lineAt, h], subset_univ _⟩
  by_cases long : known = true ∧ A.distance ≤ (F2.support g).card
  · exact ⟨final g, by simp [state, signal, zero long.1], EndLayer.whole _ A.area long.2⟩
  obtain ⟨i, hi, ht⟩ := EndLayer.quiet (le_of_not_ge large)
  have cut : A.H *ᵥ acc g i.castSucc = A.report g := by
    have e := Detector.constant _ _ hg i
    have f : flipE g i.castSucc = flip g i := by
      simp only [flipE, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
    change A.H *ᵥ acc g i.castSucc + flipE g i.castSucc = A.report g at e
    rwa [f, hi, add_zero] at e
  refine ⟨_, ?_, EndLayer.tail _ i ht⟩
  by_cases h : known = true
  · have hw := A.protects _ (cut.trans (zero h))
      ((EndLayer.prefix_size _ _).trans_lt (lt_of_not_ge (fun t => long ⟨h, t⟩)))
    simp [state, signal, Matrix.mulVec_add, cut, lineAt, h, dotProduct_add, hw]
  simp [state, signal, Matrix.mulVec_add, cut, lineAt, h]

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
