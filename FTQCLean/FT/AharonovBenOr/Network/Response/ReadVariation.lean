/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Diamond
import FTQCLean.FT.AharonovBenOr.Foundation.SignedOutput

/-!
# Variation of a signed classical observation

For an arbitrary complex matrix the real measurement vector has
one-norm bounded by the trace norm. Taking diagonal signs avoids
a positivity assumption on any intermediate matrix.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}


variable {q a b : ℝ}
open scoped Matrix.Norms.L2Operator
open SupportedChannel SignedClock

variable [Fintype X] [DecidableEq X]

theorem real_diagonal_bound (M : Matrix X X ℂ) :
    ∑ i, |(M i i).re| ≤ rectangularTraceNorm M := by
  let d : X → ℂ := fun i => if 0 ≤ (M i i).re then 1 else -1
  have hd : ‖diagonal d‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    dsimp only [d]
    split <;> simp
  have ht : (Mᴴ * diagonal d).trace.re = ∑ i, |(M i i).re| := by
    rw [Matrix.trace, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    dsimp only [d]
    split
    · rename_i hi
      rw [abs_of_nonneg hi]
      simp
    · rename_i hi
      rw [abs_of_neg (lt_of_not_ge hi)]
      simp
  rw [← ht]
  exact (Complex.re_le_norm _).trans
    (norm_trace_conjTranspose_mul_le_rectangularTraceNorm M _ hd)

variable {O : Type} [Fintype O] [DecidableEq O]

theorem read_variation (f : X → O) (M : Matrix X X ℂ) :
    (variation O).size (born f M) ≤ rectangularTraceNorm M := by
  refine le_trans ?_ (real_diagonal_bound M)
  rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro i _
  rw [born, mass, Complex.re_sum]
  exact Finset.abs_sum_le_sum_abs _ _

omit [DecidableEq X] [Fintype O] in
theorem read_sub (f : X → O) (M N : Matrix X X ℂ) :
    born f (M - N) = born f M - born f N := by
  ext i
  simp only [born, mass, Matrix.sub_apply, sum_sub_distrib, Complex.sub_re, Pi.sub_apply]

end

end FTQCLean.AharonovBenOr.LevelReduction
