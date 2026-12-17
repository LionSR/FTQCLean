/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Positional encodings: sinusoidal and rotary

**Sinusoidal encodings.** Position `p` is encoded by the pairs `(sin ωᵢ p, cos ωᵢ p)` for
frequencies `ω₁, …, ω_d`.

* `PositionalEncoding.sin_shift`, `PositionalEncoding.cos_shift`: shifting the position by `k`
  acts on each pair by a fixed rotation by `ωᵢ k`, independent of `p`; a linear layer can
  therefore attend by relative offset.
* `PositionalEncoding.inner_pe`: `⟨PE(p), PE(q)⟩ = ∑ᵢ cos(ωᵢ (p - q))` depends only on the
  offset, and `PositionalEncoding.norm_pe` : every encoding has squared norm `d`.

**Rotary encodings (RoPE).** Each two-dimensional feature pair is viewed as a complex number and
rotated by `e^{i m θ}` at position `m`.

* `PositionalEncoding.rope_inner` (**relative positions**): the attention score between a query
  at position `m` and a key at position `n` is `Re(conj(q e^{imθ}) · k e^{inθ}) =
  Re(conj(q) k e^{i(n-m)θ})`: it depends on the positions only through `n - m`.
* `PositionalEncoding.rope_norm`: rotation preserves the feature norms.

## References

* A. Vaswani et al., *Attention is all you need*, NeurIPS 30 (2017), §3.5.
* J. Su, Y. Lu, S. Pan, A. Murtadha, B. Wen, Y. Liu, *RoFormer: enhanced transformer with
  rotary position embedding*, Neurocomputing 568 (2024).
-/

open Real Finset

namespace PositionalEncoding

theorem sin_shift (ω p k : ℝ) :
    sin (ω * (p + k)) = cos (ω * k) * sin (ω * p) + sin (ω * k) * cos (ω * p) := by
  rw [mul_add, sin_add]; ring

theorem cos_shift (ω p k : ℝ) :
    cos (ω * (p + k)) = cos (ω * k) * cos (ω * p) - sin (ω * k) * sin (ω * p) := by
  rw [mul_add, cos_add]; ring

variable {d : ℕ}

/-- The inner product of two sinusoidal encodings. -/
noncomputable def inner (ω : Fin d → ℝ) (p q : ℝ) : ℝ :=
  ∑ i, (sin (ω i * p) * sin (ω i * q) + cos (ω i * p) * cos (ω i * q))

/-- **Sinusoidal similarities depend only on the offset.** -/
theorem inner_pe (ω : Fin d → ℝ) (p q : ℝ) : inner ω p q = ∑ i, cos (ω i * (p - q)) := by
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sub, cos_sub]; ring

theorem norm_pe (ω : Fin d → ℝ) (p : ℝ) : inner ω p p = d := by
  simp [inner, ← sq, sin_sq_add_cos_sq]

/-- The real inner product of two feature pairs viewed as complex numbers. -/
noncomputable def score (q k : ℂ) : ℝ := ((starRingEnd ℂ) q * k).re

/-- The rotary embedding of a feature pair at position `m`. -/
noncomputable def rope (θ : ℝ) (m : ℝ) (q : ℂ) : ℂ := q * Complex.exp (↑(m * θ) * Complex.I)

/-- **RoPE scores depend only on the relative position.** -/
theorem rope_inner (θ m n : ℝ) (q k : ℂ) :
    score (rope θ m q) (rope θ n k) = score q (k * Complex.exp (↑((n - m) * θ) * Complex.I)) := by
  simp only [score, rope, map_mul]
  congr 1
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have : Complex.exp (↑(m * θ) * -Complex.I) * Complex.exp (↑(n * θ) * Complex.I) =
      Complex.exp (↑((n - m) * θ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (starRingEnd ℂ) q * Complex.exp (↑(m * θ) * -Complex.I) *
        (k * Complex.exp (↑(n * θ) * Complex.I))
      = (starRingEnd ℂ) q * (k * (Complex.exp (↑(m * θ) * -Complex.I) *
          Complex.exp (↑(n * θ) * Complex.I))) := by ring
    _ = (starRingEnd ℂ) q * (k * Complex.exp (↑((n - m) * θ) * Complex.I)) := by rw [this]

/-- The multi-frequency RoPE score is a sum of per-pair scores, again relative. -/
theorem rope_inner_sum (θ : Fin d → ℝ) (m n : ℝ) (q k : Fin d → ℂ) :
    ∑ i, score (rope (θ i) m (q i)) (rope (θ i) n (k i)) =
      ∑ i, score (q i) (k i * Complex.exp (↑((n - m) * θ i) * Complex.I)) :=
  sum_congr rfl fun i _ => rope_inner (θ i) m n (q i) (k i)

/-- **Rotation preserves norms.** -/
theorem rope_norm (θ m : ℝ) (q : ℂ) : ‖rope θ m q‖ = ‖q‖ := by
  rw [rope, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

end PositionalEncoding
