/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Projection

/-!
# Uniform effective noise for a single physical selection interface
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

open SignedClock RecordChronology

def tolerance (Q : Ports) (w : ℕ) (η : ℝ) :=
  min Stored.ceiling ((η / 4 ^ (w + 1)) ^ (Fintype.card Q + 1) / 256)

theorem tolerance_pos (Q : Ports) (w : ℕ) {η : ℝ} (h : 0 < η) :
    0 < tolerance Q w η :=
  lt_min ceiling_pos (by positivity)

theorem tolerance_small (Q : Ports) (w : ℕ) (η : ℝ) :
    tolerance Q w η ≤ Stored.ceiling := min_le_left _ _

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ η : ℝ}
    [Fintype J] [DecidableEq J] (z : Relay x t)
    {W : Finset (Names z S J) → Z}

theorem projected_bound (u : Net G J C (grid Q S)) (hg : G.Bounded w)
    (hu : u.events.Nodup) (hz : Charge z.alarm δ (256 * δ))
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (h1 : η ≤ 1) (hp : δ ≤ tolerance Q w η)
    (hc : 0 ≤ c) (hw : Bounded g W c δ) :
    Bounded g (push (project z u hg hu) W) c η := by
  let ρ := η / 4 ^ (w + 1)
  have he : 256 * δ ≤ ρ ^ (Fintype.card Q + 1) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mp (hp.trans (min_le_right _ _))
  have hr : 0 ≤ ρ := by unfold ρ; positivity
  have hr' : ρ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (4 : ℝ) ^ (w + 1))).mpr
    rw [one_mul]
    exact h1.trans (one_le_pow₀ (by norm_num))
  have hh := (partition z S J).parallel (sensor_charge z S J hz hδ) hδ
    (by positivity) hc hw
  have h := (graph u hg hu).charge (Nat.succ_pos _) hc (by positivity) hr hr' he hh
  have hm : 4 ^ (w + 1) * ρ = η := by
    unfold ρ
    field_simp
  rw [push_comp, hm] at h
  exact h

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
