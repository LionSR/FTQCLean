/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Pay
import FTQCLean.FT.Surface.Initialization.FinalFault

/-!
# Comparing a displaced supply to the existing controller interface

In the comparison only, place the displacement on the last pulse of
a fresh clean preparation. It cannot affect an earlier measurement.
This avoids identifying two choices of stabilizer representative.
The execution still uses the original noisy scans and sliding feedback.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open Register.Factory
open Memory.Extraction (Stamp Plan Reservation atRound frameOrder finalMark single)
open Bell (pa Mask)

theorem Charges.embed {Ω I J V : Type} {path : Ω → Finset I} {ρ : I → ℝ} {R : Finset I}
    {f : Ω → Finset J} {r : ℝ} (h : Charges path ρ R f r) (hr : 0 ≤ r) (e : J ↪ V) :
    Charges path ρ R (fun ω => (f ω).map e) r := by
  intro S
  by_cases hit : ∃ ω, S ⊆ (f ω).map e
  · obtain ⟨ω, fit⟩ := hit
    obtain ⟨U, _, rfl⟩ := subset_map_iff.mp fit
    rw [card_map]
    exact (h U).mono Subset.rfl (fun _ k => map_subset_map.mp k) le_rfl
  exact (Witnessed.bot _).mono Subset.rfl (fun ω k => hit ⟨ω, k⟩) (by positivity)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

def outputSlot : P ↪ B.Location := ⟨B.last, Sum.inr_injective⟩

def comparison (x : Mask P) := (support x).map B.outputSlot

def label (x : Mask P) : B.Location → Stamp
  | .inr p => ((x.1 p, x.2 p), 0)
  | .inl _ => 0

variable {Ω : Type} (x : Ω → Mask P) (ω : Ω)

noncomputable def comparisonDraw := B.draw (B.comparison ∘ x) (B.label ∘ x) ω

theorem quiet (i : Fin (Fintype.card P + 1)) :
    atRound (B.comparisonDraw x ω) i = atRound (0 : Pulse P X Z) i := by
  funext v t
  unfold comparisonDraw atRound draw Plan.draw
  refine ite_eq_right ?_
  intro h
  obtain ⟨a, ha, e⟩ := mem_map.mp h
  obtain ⟨p, _, rfl⟩ := mem_map.mp ha
  exact Sum.inr_ne_inl ((frameOrder P Z X (Fintype.card P)).injective (Prod.mk.inj e).1)

theorem final_mark : finalFault (B.comparisonDraw x ω) = x ω := by
  have val (p : P) : finalMark (B.comparisonDraw x ω) p = ((x ω).1 p, (x ω).2 p) := by
    have e := B.occurs (B.comparison ∘ x) (B.label ∘ x) ω (B.outputSlot p)
    change B.comparisonDraw x ω (.inl (Fin.last _, p)) single = _ at e
    rw [finalMark, e, Function.comp_apply, comparison]
    by_cases h : p ∈ support (x ω)
    · rw [ite_eq_left (mem_map_of_mem _ h)]
      rfl
    rw [ite_eq_right (fun k => h ((mem_map' _).mp k))]
    simp only [support, mem_union, F2.mem_support, not_or, not_not] at h
    rw [h.1, h.2]
    rfl
  exact Prod.ext (funext fun p => congrArg Prod.fst (val p))
    (funext fun p => congrArg Prod.snd (val p))

theorem comparison_act (r : Tape P X Z) :
    B.prepare plus (B.comparisonDraw x ω) r = pa (x ω) *ᵥ B.prepare plus 0 r := by
  have e : B.R.run (B.comparisonDraw x ω) r (Fin.last _) = B.R.run 0 r (Fin.last _) := by
    simp only [Memory.Extraction.Round.run, quiet]
  have z : finalFault (0 : Pulse P X Z) = 0 := rfl
  rw [prepare, op, final_mark, e, prepare, op, z, Bell.pa_zero, Matrix.one_mul,
    Matrix.mulVec_mulVec]

theorem comparison_phase :
    Scanned.Phase (pa (x ω) *ᵥ B.goal plus) (B.displaced plus (B.comparisonDraw x ω)) := by
  refine unit_phase ((Register.mass_isometry (Bell.pa_iso _) _).trans (B.unit plus))
    (B.displaced_mass plus _) ?_
  obtain ⟨a, total, eq⟩ := B.decomposition plus 0
  obtain ⟨r, _, ne⟩ := exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)
  have nonzero : a r ≠ 0 := fun h => ne (by rw [h, map_zero])
  obtain ⟨c, hc⟩ := B.pure plus (B.comparisonDraw x ω) r
  rw [comparison_act, eq, displaced, B.no_residual, Bell.pa_zero, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hc
  exact ⟨(a r)⁻¹ * c, by rw [← smul_smul, ← hc, inv_smul_smul₀ nonzero]⟩

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
