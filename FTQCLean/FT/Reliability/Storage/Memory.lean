/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Rank
import FTQCLean.FT.Reliability.Storage.MemoryWeights
import FTQCLean.FT.Reliability.Storage.MemoryRisk

/-!
# The reversible memory bound

We bound a fractional moment for the finite process induced by the two
orderings of the basis vectors.
One bad pattern is counted as failure, without cancellation of later logical
errors. The law of the initial pattern is not required to be an equilibrium law.
-/

namespace Reliability.Storage.Allocation

open Finset Real

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
variable (A : Allocation X Y) {θ δ L : ℝ} {J : ℕ}

/-- The process when the prespecified transitions on the pattern are applied
between the encoding and decoding permutations. -/
noncomputable def process (θ : ℝ) (bad : X → Y → Bool) (J : ℕ) :
    Trial (Label X J) Y where
  law i := A.law (order (A.input θ) J i).1
  nonneg _ _ := A.nonneg _ _
  total _ := A.total _
  next i y := (order A.output J).symm (A.rep y, (order (A.input θ) J i).2)
  bad i := bad (order (A.input θ) J i).1

theorem next_bound (bad : X → Y → Bool) (i : Label X J) (y : Y) :
    number ((A.process θ bad J).next i y) ≤
      number (order (A.input θ) J i).2 / A.weight y := by
  apply le_trans (decode_le A.output_pos A.output_total
    (A.rep y, (order (A.input θ) J i).2))
  exact div_le_div_of_nonneg_left (number_pos _).le (A.positive _) (A.weight_le y)

theorem one_step (bad : X → Y → Bool) (hθ : 0 < θ) (h1 : θ ≤ 1) (i : Label X J)
    (hi : number i + Fintype.card X ≤ J) :
    (∑ y, (A.process θ bad J).law i y * number ((A.process θ bad J).next i y) ^ θ) ≤
      (A.capacity θ ^ θ)⁻¹ * (number i ^ θ + (Fintype.card X : ℝ) ^ θ) := by
  let z := order (A.input θ) J i
  have he : number z.2 ≤ A.input θ z.1 * (number i + Fintype.card X) :=
    encode_le (A.input_nonneg θ) (A.input_total θ) i hi
  have hb : z.1 ∈ A.band :=
    A.band_of_positive (encoded_pos (A.input_nonneg θ) (A.input_total θ) i hi)
  have hc := A.charge_pos θ z.1
  have hn := number_pos i
  calc
    _ ≤ ∑ y, A.law z.1 y * (number z.2 / A.weight y) ^ θ :=
      sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (rpow_le_rpow (number_pos _).le (A.next_bound bad i y) hθ.le) (A.nonneg _ _)
    _ = number z.2 ^ θ * A.charge θ z.1 := by
      rw [charge, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [div_rpow (number_pos _).le (A.positive _).le]
      ring
    _ ≤ (A.input θ z.1 * (number i + Fintype.card X)) ^ θ * A.charge θ z.1 :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow (number_pos _).le he hθ.le) hc.le
    _ = (A.capacity θ ^ θ)⁻¹ * (number i + Fintype.card X) ^ θ := by
      rw [mul_rpow (A.input_nonneg θ z.1) (by positivity), mul_right_comm,
        A.input_charge hθ hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_add_le_add_rpow hn.le (Nat.cast_nonneg _) hθ.le h1)
      (inv_nonneg.mpr (rpow_pos_of_pos (A.capacity_pos θ) θ).le)

/-- Fractional moment bound for an arbitrary starting label. The cutoff L may
be any positive value leaving room for the rounding in the encoder. -/
theorem rank_risk (bad : X → Y → Bool) (hθ : 0 < θ) (h1 : θ ≤ 1) (hd : 0 ≤ δ)
    (he : ∀ x ∈ A.band, (∑ y, A.law x y * (if bad x y then 1 else 0)) ≤ δ)
    (hL : 0 < L) (hJ : L + Fintype.card X ≤ J) (b : ℕ) (i : Label X J) :
    (A.process θ bad J).risk b i ≤ b * δ +
      (number i ^ θ + b * (Fintype.card X : ℝ) ^ θ) * ((A.capacity θ ^ θ)⁻¹) ^ b / L ^ θ := by
  have hh : 1 ≤ (A.capacity θ ^ θ)⁻¹ := by
    exact one_le_inv₀ (rpow_pos_of_pos (A.capacity_pos θ) θ) |>.mpr
      (rpow_le_one (A.capacity_pos θ).le (A.capacity_le_one hθ h1) hθ.le)
  have cut (j : Label X J) (hj : number j ^ θ ≤ L ^ θ) :
      number j + Fintype.card X ≤ J := by
    have hc := (rpow_le_rpow_iff (number_pos j).le hL.le hθ).mp hj
    exact (add_le_add_left hc _).trans hJ
  refine Trial.risk_le _ (fun j ↦ number j ^ θ)
    (fun j ↦ (rpow_pos_of_pos (number_pos j) θ).le) (rpow_pos_of_pos hL θ)
    hh (by positivity) hd ?_ ?_ b i
  · intro j hj
    exact he _ (A.band_of_positive
      (encoded_pos (A.input_nonneg θ) (A.input_total θ) j (cut j hj)))
  · intro j hj
    exact A.one_step bad hθ h1 j (cut j hj)

/-- A fractional moment bound on the risk. J is the number of
counter values. The maximum moment charge is independent of the number of rounds. -/
theorem fractional_moments (bad : X → Y → Bool) (hθ : 0 < θ) (h1 : θ ≤ 1) (hd : 0 ≤ δ)
    (he : ∀ x ∈ A.band, (∑ y, A.law x y * (if bad x y then 1 else 0)) ≤ δ)
    (hJ : 2 * Fintype.card X ≤ J) (b : ℕ) (i : Label X J) (hi : i.val = 0) :
    (A.process θ bad J).risk b i ≤ b * δ +
      (1 + b * (Fintype.card X : ℝ) ^ θ) * ((A.capacity θ ^ θ)⁻¹) ^ b / (J / 2 : ℝ) ^ θ := by
  have hi' : number i = 1 := by simp [number, hi]
  have hcard : 2 * (Fintype.card X : ℝ) ≤ J := by exact_mod_cast hJ
  have hp : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (by
    intro hz
    have := i.isLt
    simp [hz] at this)
  simpa only [hi', one_rpow] using
    A.rank_risk bad hθ h1 hd he (half_pos hp) (by linarith) b i


end Reliability.Storage.Allocation
