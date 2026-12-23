/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Post.Lift

/-!
# Spanning arbitrary rectangular path operators with scheduled faults
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def played (z : Rows G J A B) (h : J → Bool) : Set (Act Q B A) :=
  {M | ∃ (d : z.Noise h) (i : (z.operate h d).Index), M = (z.operate h d).op i}

theorem played_spans (z : Rows G J A B) (h : J → Bool) :
    z.net.path h ≤ Submodule.span ℂ (played z h) := by
  induction z with
  | last u ht =>
    refine (slice_spans u ht h).trans (Submodule.span_mono ?_)
    rintro _ ⟨d, i, j, rfl⟩
    exact ⟨d, (i, j), rfl⟩
  | cons u ht z ih =>
    let W := Submodule.span ℂ (played (.cons u ht z) h)
    rw [Rows.net, Net.path]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    refine Submodule.span_induction₂ (p := fun m n _ _ => m * n ∈ W)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (ih hm) (slice_spans u ht h hn)
    · rintro _ _ ⟨e, k, rfl⟩ ⟨d, i, j, rfl⟩
      exact Submodule.subset_span ⟨(d, e), (k, i, j), rfl⟩
    · simp
    · simp
    · intro x y z _ _ _ hx hy
      rw [Matrix.add_mul]
      exact W.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [Matrix.mul_add]
      exact W.add_mem hy hz
    · intro c x y _ _ hx
      rw [Matrix.smul_mul]
      exact W.smul_mem c hx
    · intro c x y _ _ hx
      rw [Matrix.mul_smul]
      exact W.smul_mem c hx

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
