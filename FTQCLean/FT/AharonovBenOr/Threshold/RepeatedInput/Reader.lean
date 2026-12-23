/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Cut
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Test
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Sparse

/-!
# Reading a pointwise response through a physical terminal circuit

The prefix may have only pointwise normalization. The terminal
channel still pulls identity back to identity at the temporal cut.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open SupportedChannel

theorem Terminal.point_before [Finite O] [DecidableEq O]
    {v : Terminal G J B} {u w : Net G J A B} {x : Wire A Q}
    {f g : Wire B Q → O} {h : J → Bool}
    (hv : v.Records u h f g) (hu : w.path h ≤ serial (u.path h) ⊤)
    {M : Pull Q A B} (hm : (v.finish w).AtInput h x M) :
    ∃ K ∈ w.full (G.intact _) h, K 1 x x = 1 ∧
      Point.outcome x g M = Point.outcome x f K := by
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    refine ⟨M, hm.mem, hm.norm, ?_⟩
    funext b
    have he := hv.complete_before
      (cross_pull D fun _ => Submodule.subset_span (Set.mem_singleton _))
      (pull_one _ (Coding.identity_tp _ _)) hu (w.full_le _ hm.mem) b
    have hd (Y) : D.adjoint.map Y = Y := by
      change (KrausFamily.single (1 : Act Q B B)ᴴ).map Y = _
      simp [KrausFamily.map_single]
    rw [hd] at he
    rw [Point.outcome, Point.outcome, he]
  obtain ⟨K, hk, D, hd, he, rfl⟩ := hm.cut
  refine ⟨K, hk, ?_, ?_⟩
  · have hh := hm.norm
    rw [LinearMap.comp_apply, he] at hh
    exact hh
  funext b
  rw [Point.outcome, Point.outcome, LinearMap.comp_apply,
    hv.complete_before (t.full_le _ hd) he hu (w.full_le _ hk)]

end

end FTQCLean.AharonovBenOr.LevelReduction
