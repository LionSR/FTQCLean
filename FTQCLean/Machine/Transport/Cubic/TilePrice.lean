/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.CoherentLength
import FTQCLean.Machine.Transport.Network.WirePrice

/-!
# From a flight envelope to a price per surviving link

Uniform shifts of the tiling give a bounded separation statistic.
A contact pays its actual geometric bound. For a wire it suffices to
bound distance times survival, even if its endpoint is chosen later.
-/

open Real Finset

namespace AtomArray.Transport.PhaseNoise

variable {s T₂ D : ℝ} {l u : ℕ} {H : ℕ → ℕ}

/-- The same coherent length that controls fixed schedules also gives
a bound on every possible continuation of an adaptive flight. -/
theorem tile_price (params : Params) (hs : 0 ≤ s) (hl : 0 < l) (hu : 0 < u)
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D) :
    LinkPrice params u H T₂ (2 * s * contactLength params / l)
      ((exp (2 * s) - 1) * D / l) (tileWeight l s) := by
  refine ⟨fun p => by simp [tileWeight, separated, sq], fun e => (exp_pos _).le, ?_, ?_⟩
  · intro e he
    have ha := (separation (p := e) hl).2.trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg l))
    apply exp_le_exp.mpr
    convert mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * s) using 1 <;> ring
  intro e t ht
  let z := 2 * ((separated l e : ℝ) / (l : ℝ) ^ 2)
  have hz : z ≤ 2 := mul_le_of_le_one_right (by norm_num) (separation (p := e) hl).1
  have he : tileWeight l s e = exp (z * s) := by
    unfold tileWeight z
    congr 1
    ring
  have h₁ : length e * exp (-(t / T₂)) ≤ D := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (u : ℝ))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (exp_pos _).le).trans (hD t)
  have hw : z ≤ 2 * (length e / (l : ℝ)) :=
    mul_le_mul_of_nonneg_left (separation hl).2 (by norm_num)
  rw [he]
  refine (mul_le_mul_of_nonneg_right
    ((SiteLaw.unit_price s (by unfold z; positivity) hz).trans
      (mul_le_mul_of_nonneg_left hw (SiteLaw.slope_nonneg hs))) (exp_pos _).le).trans ?_
  have h₂ : 0 ≤ exp (2 * s) - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  unfold SiteLaw.slope
  convert mul_le_mul_of_nonneg_left h₁ (div_nonneg h₂ (Nat.cast_nonneg l)) using 1 <;> ring

end AtomArray.Transport.PhaseNoise
