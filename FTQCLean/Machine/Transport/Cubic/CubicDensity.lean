/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.CubicKernel

/-!
# Paying for a crowded tile by the outputs it contains

Charge a fraction `1/d` to each output. Inside any square at which
refinement is necessary, at least `d` of the terms supply the same
lower bound. The final placement enters only through this density.
-/

open Finset Real

namespace AtomArray.Transport.Cubic

variable {ι : Type*} [Fintype ι] {d t j : ℕ}

/-- Extra charge at a physical launch site. -/
noncomputable def density (pos : ι → Point) (d t : ℕ) (p : Point) : ℝ :=
  scale t ^ 3 * ((∑ i, kernel t (pos i) p) / d)

theorem density_nonneg (pos : ι → Point) (d t : ℕ) (p : Point) :
    0 ≤ density pos d t p :=
  mul_nonneg (pow_nonneg (scale_pos t).le _) (div_nonneg
    (sum_nonneg fun _ _ => kernel_nonneg ..) (Nat.cast_nonneg d))

theorem sum_density (pos : ι → Point) (d t : ℕ) (U : Finset Point) :
    ∑ p ∈ U, density pos d t p ≤
      (Fintype.card ι / (d : ℝ)) * (25 * scale t ^ 3 * (scale t - 1)) := by
  simp only [density, ← Finset.mul_sum, ← sum_div]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => sum_kernel U (pos i) t) (Nat.cast_nonneg d))
    (pow_nonneg (scale_pos t).le _)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- A dense square supplies the three-halves power of the ratio of
the outer scale to the subdivision scale. -/
theorem density_near (pos : ι → Point) (hd : 0 < d) (hj : j < t) {p x : Point}
    (hc : d ≤ (sites pos (square p (2 ^ (j + 1)))).card)
    (hx : x ∈ square p (2 ^ (j + 1))) :
    (scale t / scale j) ^ 3 ≤ 1 + density pos d t x := by
  have h : 1 / scale j ^ 3 - 1 / scale t ^ 3 ≤ (∑ i, kernel t (pos i) x) / d := by
    rw [le_div_iff₀ (by positivity)]
    obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq hc
    rw [mul_comm, ← hcard, ← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun i hi => sub_le_iff_le_add'.mpr
      (kernel_near hj (span_of_mem_square (mem_sites.mp (hJ hi)) hx))) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => kernel_nonneg ..
  have hs := scale_pos t
  refine le_trans (le_of_eq ?_) (add_le_add_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ scale t ^ 3)) 1)
  rw [div_pow, mul_sub, mul_one_div, mul_one_div, div_self (by positivity)]
  ring

end AtomArray.Transport.Cubic
