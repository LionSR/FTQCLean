/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Timing.ReadoutTail

/-!
# A finite readout requirement

An exponential test for survival of noncommuting pairs gives a
Poisson lower-tail exponent with intensity equal to charged time
times the required number of pairs, in units of coherence time.
The elementary inversion here retains the exact leading coefficient
and the Gaussian correction, even at zero redundancy.
-/

open Real FlatCircuit

namespace AtomArray.Transport.PhaseNoise

/-- Invert the Poisson test, including a zero count. -/
private theorem invert {R x A₀ : ℝ} (hr : 0 ≤ R)
    (h : ∀ b : ℝ, 1 ≤ b → (1 - 1 / b) * x ≤ R * log b + A₀) :
    x ≤ R + A₀ + √(2 * R * A₀) := by
  have ha : 0 ≤ A₀ := by simpa using h 1 le_rfl
  by_contra! hx
  have hx' : 0 < x - R - A₀ := by linarith only [hx, sqrt_nonneg (2 * R * A₀)]
  rcases hr.eq_or_lt with rfl | hr
  · have hx'' : 0 < x - A₀ := by linarith
    let b := x / (x - A₀) + 1
    have hb : 1 ≤ b := le_add_of_nonneg_left (div_nonneg (by linarith) hx''.le)
    have hi := h b hb
    rw [zero_mul, zero_add, sub_mul, one_mul, one_div, ← div_eq_inv_mul] at hi
    have hd : x / (x - A₀) < b := lt_add_one _
    rw [div_lt_iff₀ hx''] at hd
    have hu : x - A₀ ≤ x / b := by linarith
    rw [le_div_iff₀ (by linarith)] at hu
    linarith
  let t := (x - R - A₀) / R
  have ht : 0 < t := div_pos hx' hr
  have he : R * t = x - R - A₀ := mul_div_cancel₀ _ hr.ne'
  have hi := h (exp t) (one_le_exp ht.le)
  rw [log_exp, he, sub_mul, one_mul, one_div, ← div_eq_inv_mul] at hi
  have hu : R ≤ x / exp t := by linarith
  rw [le_div_iff₀ (exp_pos _)] at hu
  have hl := (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg ht.le) hr.le).trans hu
  have ht' : R * t ^ 2 ≤ 2 * A₀ := by linarith only [he, hl]
  have hs : (x - R - A₀) ^ 2 ≤ 2 * R * A₀ := by
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_left ht' hr.le]
  linarith only [hx, le_sqrt_of_sq_le hs]

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {l σ r : List (Op A)} {ν : PhaseNoise A}
  {M : B → Pauli δ} {C : StabCode δ} {T₂ η : ℝ} {τ : Op A → ℕ}
  {g f : δ ↪ A} {a : A → F2}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

/-- **Readout requirement on every interval.** Keep `d + 1` pairs.
Then `R` is the physical redundancy plus the number of recorded
bits in the interval, plus two for every logical qubit we give up.
For a score above `1/2`, take `d + 1 = k` to eliminate that last cost.
Arbitrary side information from the rest of the same run is allowed
in the terminal syndrome report and Pauli frame. -/
theorem DephasesFor.readout_demand (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F))
    {d : ℕ} (hd : d < C.numLogical) (hη : 2 ^ d / 2 ^ C.numLogical < η) :
    let R := (Fintype.card A : ℝ) + C.numLogical + readouts params c σ - 2 * (d + 1 : ℝ)
    let A₀ := -log ((η - 2 ^ d / 2 ^ C.numLogical) / (1 - 2 ^ d / 2 ^ C.numLogical))
    (d + 1 : ℝ) * (σ.map τ).sum ≤ (R + A₀ + √(2 * R * A₀)) * T₂ := by
  have hk : C.numLogical ≤ Fintype.card A :=
    (Nat.sub_le _ _).trans (Fintype.card_le_of_embedding g)
  dsimp only
  rw [← div_le_iff₀ hT]
  refine invert (by
    have h₁ : (d : ℝ) + 1 ≤ C.numLogical := by exact_mod_cast hd
    have h₂ : (C.numLogical : ℝ) ≤ Fintype.card A := by exact_mod_cast hk
    linarith only [h₁, h₂, Nat.cast_nonneg (α := ℝ) (readouts params c σ)]) ?_
  intro b hb
  let w := fun t : ℕ => (1 - 1 / b) * (t / T₂) * (d + 1 : ℕ)
  have hw : MaskRate A T₂ b (d + 1) w := by
    intro t V
    unfold w
    rw [← neg_mul, ← neg_mul]
    exact Symp.mask_contraction hb (by positivity) _ _
  have hw' (L : List ℕ) :
      (L.map w).sum = (1 - 1 / b) * ((d + 1 : ℝ) * L.sum / T₂) := by
    induction L with
    | nil => simp
    | cons t L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.sum_cons, Nat.cast_add]
      unfold w
      push_cast
      ring
  simpa only [hw', sub_eq_add_neg] using hν.rate_bound hT hM hs hd hη hb hw

end AtomArray.Transport.PhaseNoise
