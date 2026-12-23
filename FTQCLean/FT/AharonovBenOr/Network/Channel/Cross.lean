/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Paired
import FTQCLean.FT.AharonovBenOr.Network.Channel.Align

/-!
# Two independent histories of a linear pullback

The path space is used twice. Cross terms from a joint Kraus
operator over several faulty locations are therefore allowed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
abbrev PullSpace (Q A B : Ports) := Submodule ℂ (Pull Q A B)

def cross (U : Space Q B A) : PullSpace Q A B :=
  Submodule.span ℂ {T | ∃ L ∈ U, ∃ R ∈ U, T = sandwich L R}

variable {U : Space Q B A} {V : Space Q D C}

theorem cross_mem {L R : Act Q B A} (h : L ∈ U) (k : R ∈ U) : sandwich L R ∈ cross U :=
  Submodule.subset_span ⟨_, h, _, k, rfl⟩

theorem cross_comp {W : Space Q C B} {L : Pull Q A B} {R : Pull Q B C}
    (h : L ∈ cross U) (k : R ∈ cross W) : L.comp R ∈ cross (serial W U) := by
  refine paired_of_span (f := cascade) ?_ h k
  rintro _ ⟨L, hl, R, hr, rfl⟩ _ ⟨M, hm, N, hn, rfl⟩
  change (sandwich L R).comp (sandwich M N) ∈ _
  rw [sandwich_comp]
  exact cross_mem (serial_mem hm hl) (serial_mem hn hr)

theorem cross_both {L : Pull Q A B} {R : Pull Q C D}
    (h : L ∈ cross U) (k : R ∈ cross V) : pullPair L R ∈ cross (parallel U V) := by
  refine paired_of_span (f := weaving) ?_ h k
  rintro _ ⟨L, hl, R, hr, rfl⟩ _ ⟨M, hm, N, hn, rfl⟩
  change pullPair (sandwich L R) (sandwich M N) ∈ _
  rw [pullPair_sandwich]
  exact cross_mem (parallel_mem hl hm) (parallel_mem hr hn)

theorem cross_wires (i : C ≃ A) (o : D ≃ B) {L : Pull Q A B} (h : L ∈ cross U) :
    realign i o L ∈ cross (route o i U) := by
  have he : cross U ≤ (cross (route o i U)).comap (realign i o) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    change realign i o (sandwich M N) ∈ cross (route o i U)
    rw [realign_sandwich]
    exact cross_mem (route_mem o i hm) (route_mem o i hn)
  exact he h

theorem cross_top (K : Device Q A B) (L R : Act Q B B) :
    K.adjoint.map.comp (sandwich L R) ∈ cross (⊤ : Space Q B A) := by
  change cascade.flip (sandwich L R) K.adjoint.map ∈ _
  rw [pull_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  change (sandwich (K.op i) (K.op i)).comp (sandwich L R) ∈ _
  rw [sandwich_comp]
  exact cross_mem Submodule.mem_top Submodule.mem_top

theorem cross_pull (K : Device Q A B) (h : ∀ i, K.op i ∈ U) :
    K.adjoint.map ∈ cross U := by
  rw [pull_sum]
  exact Submodule.sum_mem _ fun i _ => cross_mem (h i) (h i)

end

end FTQCLean.AharonovBenOr.LevelReduction
