/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Boundary
import FTQCLean.FT.AharonovBenOr.Network.Response.Changes

/-!
# Local replacement masks as a special case of joint responses

Each signed-expansion comparison uses actual trace preserving
channels on the exposed sites. The proof here checks that it
therefore satisfies the same sparse readout criterion.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Net

variable (u : Net G J A B) (h : J → Bool) (d : Hardware G J)

theorem run_supports : u.Supports (G.intact J) h (u.run h d) := by
  refine ⟨u.run_tp h d, ?_⟩
  induction u with
  | gate j g =>
    rw [run, full]
    split
    · exact Submodule.mem_top
    exact Submodule.subset_span rfl
  | thenDo u v hu hv =>
    have he : ((v.run h d).comp (u.run h d)).adjoint.map =
        (u.run h d).adjoint.map.comp (v.run h d).adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    exact he.symm ▸ full_seq hu hv
  | both u v hu hv =>
    rw [run, ← pullPair_pull]
    exact full_both hu hv
  | wires u i o hu =>
    rw [run, ← realign_pull]
    exact full_wires i o hu

theorem run_accounts : u.Accounts (G.intact J) h (u.run h d) := by
  cases u with
  | thenDo u v => exact (u.run_supports h d).seq (v.run_supports h d)
  | _ => exact ⟨run_supports _ h d, True.intro⟩

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
