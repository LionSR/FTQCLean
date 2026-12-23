/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Diamond

/-!
# Triangle and scaling estimates on the stabilized trace norm
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}


variable {q a b : ℝ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {L H : Process X Y}

theorem Diamond.add (h : Diamond L a) (g : Diamond H b) : Diamond (L + H) (a + b) := by
  intro R _ _ M
  have he : tensorMapIdLM (L + H) M = tensorMapIdLM L M + tensorMapIdLM H M := by
    ext i j
    rfl
  rw [he, add_mul]
  exact (rectangularTraceNorm_add_le _ _).trans (add_le_add (h R M) (g R M))

theorem Diamond.scale (h : Diamond L q) (z : ℂ) : Diamond (z • L) (‖z‖ * q) := by
  intro R _ _ M
  have he : tensorMapIdLM (z • L) M = z • tensorMapIdLM L M := by
    ext i j
    rfl
  rw [he, rectangularTraceNorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h R M) (norm_nonneg z)

theorem Diamond.neg (h : Diamond L q) : Diamond (-L) q := by
  simpa using h.scale (-1)

theorem Diamond.sub (h : Diamond L a) (g : Diamond H b) : Diamond (L - H) (a + b) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Diamond.triangle {K : Process X Y} (h : Diamond (L - H) a)
    (g : Diamond (H - K) b) : Diamond (L - K) (a + b) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem Diamond.refl (L : Process X Y) : Diamond (L - L) 0 := by
  intro R _ _ M
  have he : tensorMapIdLM (L - L) M = 0 := by
    rw [sub_self]
    ext i j
    rfl
  rw [he, rectangularTraceNorm_zero, zero_mul]

end

end FTQCLean.AharonovBenOr.LevelReduction
