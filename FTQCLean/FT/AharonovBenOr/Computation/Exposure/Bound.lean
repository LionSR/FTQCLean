/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Lift

/-!
# A clean quantum comparison adds no signed variation cost
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Function

variable [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O] {η : ℝ}

omit [Fintype O] in
theorem vacant (u : Net G J A B) (d : Hardware G J)
    (M : Act Q A A) (D : KrausFamily (Wire B Q) (Wire C T))
    (f : Wire C T → O)
    (x : J → Mode) (F : Finset J) {i : J} (hi : i ∈ F)
    (hv : i ∉ u.events) : inclusive (paths (measuredAfter u d M D f) x) F = 0 := by
  let T := measuredAfter u d M D f
  have he : paths T (update x i .ideal) = paths T x := by
    funext S
    refine coefficients_congr fun U _ => ?_
    have hh : u.evaluate (Net.switches (enabled (mask (update x i .ideal) U)) d) =
        u.evaluate (Net.switches (enabled (mask x U)) d) := by
      apply Net.evaluate_eq
      intro j hj
      have hji : j ≠ i := fun h => hv (h ▸ hj)
      funext g
      simp [Net.switches, enabled, mask, hji]
    simp only [T, measuredAfter, ← Net.evaluate_run, hh]
  rw [← insert_eq_of_mem hi, toggle, he, sub_self]

theorem after_bound (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (h : d.Close η) (hq : 0 ≤ η) (M : Act Q A A)
    (D : KrausFamily (Wire B Q) (Wire C T))
    (hd : D.IsTP) (f : Wire C T → O) :
    SignedClock.Bounded (variation O) (paths (measuredAfter u d M D f) (active J))
      (rectangularTraceNorm M) η := by
  intro F
  change (variation O).size (inclusive (paths (measuredAfter u d M D f) (active J)) F) ≤ _
  by_cases ho : ∀ j ∈ F, j ∈ u.events
  · rw [included u hu _ _ _ _ (active J) F ho (fun _ _ => rfl)]
    exact (read_variation _ _).trans ((hd.rectangularTraceNorm_map_le _).trans
      ((Net.paid_bound h hq _ F u hu ho).plain M))
  push Not at ho
  obtain ⟨i, hi, hv⟩ := ho
  rw [vacant u _ _ _ _ _ _ hi hv, (variation O).zero]
  exact mul_nonneg (pow_nonneg hq _) (rectangularTraceNorm_nonneg _)

omit [DecidableEq O] in
theorem constant_bound (J : Type) [Fintype J] [DecidableEq J]
    {v : O → ℝ} (hv : IsProbDist v) (hη : 0 ≤ η) :
    SignedClock.Bounded (variation O) (paths (fun _ => v) (active J)) 1 η := by
  intro F
  change (variation O).size (inclusive (paths (fun _ => v) (active J)) F) ≤ _
  rcases F.eq_empty_or_nonempty with rfl | hf
  · rw [total, variation_prob hv, card_empty, pow_zero, mul_one]
  have hh : inclusive (paths (fun _ => v) (active J)) F = 0 := by
    exact sum_eq_zero fun T h => coefficients_zero (hf.mono (mem_filter.mp h).2)
      (fun _ _ => rfl)
  rw [hh, (variation O).zero]
  exact mul_nonneg (pow_nonneg hη _) zero_le_one

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
