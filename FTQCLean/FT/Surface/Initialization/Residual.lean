/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Signal

/-!
# A residual independent of the private preparation record

Fix the fault marks before any of the random check outcomes.
The comparison may choose a representative using those marks.
The physical correction uses only the reported record. For every
compatible record they have the same syndrome and the same
relevant logical bit.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open FrameDem

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] (A : Checks P Q) (known : Bool)

variable [DecidableEq P] [DecidableEq Q]

noncomputable def error (g : Site P Q → F2) :=
  let D := Detector.dem A.H known (Fintype.card P)
  g + D.minWeightDecoder.decode (D.H *ᵥ g)

theorem covered (g : Site P Q → F2) :
    let D := Detector.dem A.H known (Fintype.card P)
    ∃ x, A.state known x = A.signal known (A.error known g) ∧
      (EndLayer.shadow P Q A.count).Covered D.adjGraph (F2.support g) univ (F2.support x) :=
  (EndLayer.shadow P Q A.count).divide (Detector.dem A.H known _)
    (A.signal known) (A.state known) (A.realize known) g

noncomputable def residual (g : Site P Q → F2) := (A.covered known g).choose

theorem distributed {Ω : Type} (g : Ω → Site P Q → F2) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (U : Finset P) :
    Witnessed (fun ω => F2.support (g ω)) (fun _ => loss r) univ
      (fun ω => U ⊆ F2.support (A.residual known (g ω))) (r ^ U.card) := by
  have w := (EndLayer.shadow P Q A.count).witnessed
    (Detector.dem A.H known _).adjGraph (Detector.degree _ _ A.row A.col)
    hr hr' (fun ω => F2.support (g ω)) univ U
  refine w.mono Subset.rfl (fun ω h => ?_) le_rfl
  obtain ⟨W, s, d, c⟩ := (A.covered known (g ω)).choose_spec.2
  exact ⟨W, s, d, h.trans c⟩

abbrev Reports (P Q : Type) [Fintype P] := Fin (Fintype.card P + 1) → Q → F2

def gauge (u : Q → F2) := if known then (0 : P → F2) else A.sectionOf u

noncomputable def correction (r : Reports P Q) :=
  let g := Detector.estimate A.H known r
  final g + A.gauge known (r 0 + A.report g)

omit [DecidableEq P] in
/-- The gauge calculation uses only the fitted syndrome and the
specified representative of the residual signal. -/
theorem correct_of {g f : Site P Q → F2} {u : Q → F2} {r : Reports P Q} {x : P → F2}
    (h : Detector.Matches A.H known g u r)
    (fit : (Detector.dem A.H known (Fintype.card P)).H *ᵥ (g + f) = 0)
    (rep : A.state known x = A.signal known (g + f)) :
    A.state known (final f + A.gauge known (r 0 + A.report f) + final g +
      A.gauge known u) = A.state known x := by
  have v : r 0 = A.report g + u := h.2 0
  rw [rep]
  have loc : A.report (g + f) = 0 ∨ known = false := by
    cases known with
    | false => exact Or.inr rfl
    | true => exact Or.inl (Detector.initial _ fit)
  cases known with
  | true =>
    have z : A.report (g + f) = 0 := loc.resolve_right (by decide)
    simp only [state, signal, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gauge, ↓reduceIte,
      add_zero, z, final_add, add_comm (final g) (final f)]
  | false =>
    simp only [state, signal, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lineAt, gauge, v,
      Bool.false_eq_true, ↓reduceIte, Matrix.mulVec_add, A.onto, final_add, report_add]
    have t := F2.vec_add_self u
    congr 1
    linear_combination (norm := abel) t

theorem correct {g : Site P Q → F2} {u : Q → F2} {r : Reports P Q}
    (h : Detector.Matches A.H known g u r) :
    A.state known (A.correction known r + final g + A.gauge known u) =
      A.state known (A.residual known g) := by
  have e : A.error known g = g + Detector.estimate A.H known r := by
    simp only [error, Detector.estimate, Detector.on_record _ _ h]
  refine A.correct_of known (f := Detector.estimate A.H known r) h ?_ ?_
  · rw [← e]
    let D := Detector.dem A.H known (Fintype.card P)
    change D.H *ᵥ (g + D.minWeightDecoder.decode (D.H *ᵥ g)) = 0
    rw [Matrix.mulVec_add, D.isMinWeight_minWeightDecoder.1, F2.vec_add_self]
  rw [← e]
  exact (A.covered known g).choose_spec.1

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
