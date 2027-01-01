/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Flags

/-!
# Keep all positive-mass records under the physical path law

A deterministic slot certificate has to hold at every point of its
sample space. Remove exactly the impossible private histories, without
discarding a single positive-weight reject. Every physical event has
the same weight before and after this restriction. No division by
an acceptance or survival probability is performed.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Draw

variable {Ω Loc A : Type} (S : Ω → Draw A)

def possible (t : Joint S) : Prop := 0 < (S t.fst).weight t.snd

noncomputable instance possibleDecidable : DecidablePred (possible S) :=
  fun t => inferInstanceAs (Decidable (0 < (S t.fst).weight t.snd))

abbrev Observed := {t : Joint S // possible S t}

def seed (t : Observed S) : Ω := t.val.fst

def observed (t : Observed S) : A := (S t.val.fst).value t.val.snd

noncomputable def weightAt (μ : Ω → ℝ) (t : Observed S) : ℝ := law S μ t.val

theorem observed_good (t : Observed S) {P : A → Prop}
    (good : (S (seed S t)).Ensures P) : P (observed S t) :=
  good _ t.property

theorem weight_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (t : Observed S) :
    0 ≤ weightAt S μ t :=
  mul_nonneg (hμ _) ((S _).nonneg _)

variable [Fintype Ω]

/-- The removed summands are zero even for a general statistic of the
private record, with no assumption on the sign of the statistic. -/
theorem sum_observed (μ : Ω → ℝ) (g : Joint S → ℝ) :
    ∑ t : Observed S, weightAt S μ t * g t.val = ∑ t : Joint S, law S μ t * g t := by
  rw [← Fintype.sum_subtype_add_sum_subtype (possible S)]
  have hz : ∀ t : {t : Joint S // ¬ possible S t}, law S μ t.val * g t.val = 0 := by
    intro t
    have h := le_antisymm (le_of_not_gt t.property) ((S _).nonneg _)
    rw [law, h, mul_zero, zero_mul]
  simp only [hz, sum_const_zero, add_zero, weightAt]

theorem dist_observed {μ : Ω → ℝ} (hμ : IsProbDist μ) : IsProbDist (weightAt S μ) := by
  refine ⟨weight_nonneg S hμ.nonneg, ?_⟩
  simpa only [mul_one, (dist S hμ).sum_eq_one] using sum_observed S μ (fun _ => 1)

theorem path_eq [DecidableEq Loc] (path : Ω → Finset Loc) (μ : Ω → ℝ) :
    fiberWeight (path ∘ seed S) (weightAt S μ) = fiberWeight path μ := by
  classical
  funext W
  have h := sum_observed S μ (fun t => if path t.fst = W then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h
  refine h.trans ?_
  unfold fiberWeight
  convert marginal S μ (fun ω => path ω = W) using 2 <;> ext <;> simp

end Draw

variable {Ω Loc T : Type} {path : Ω → Finset Loc} {R : Finset Loc}
  {E : Ω → Prop} {ρ : Loc → ℝ} {b : ℝ}

theorem observed_witness (seed : T → Ω) (w : Witnessed path ρ R E b) :
    Witnessed (path ∘ seed) ρ R (E ∘ seed) b := by
  obtain ⟨F, reg, hit, cost⟩ := w
  exact ⟨F, reg, fun t => hit (seed t), cost⟩

end LatticeSurgery.Seam.Parallel.Register.Factory
