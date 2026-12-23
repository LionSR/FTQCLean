/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Space
import FTQCLean.FT.AharonovBenOr.Network.Channel.RowResponse

/-!
# Temporal cuts of the replacement space

Tensor interchanges are identities of linear maps. They permit
correlation across the simultaneous gates in a layer.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Reorders
variable {u v : Net G J A B}

theorem assoc_full (d : Hardware G J) (a : J → Bool) (u : Net G J A B) (v : Net G J B C)
    (w : Net G J C D) :
    (u.thenDo (v.thenDo w)).full d a ≤ ((u.thenDo v).thenDo w).full d a := by
  refine paired_le fun L hl R hr => ?_
  let W := ((u.thenDo v).thenDo w).full d a
  have he : (v.thenDo w).full d a ≤ W.comap (cascade L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact Net.full_seq (Net.full_seq hl hm) hn
  exact he hr

theorem swap_full (d : Hardware G J) (a : J → Bool) (u : Net G J A B)
    (v : Net G J B C) (w : Net G J D E) (z : Net G J E F) :
    ((u.both w).thenDo (v.both z)).full d a ≤ ((u.thenDo v).both (w.thenDo z)).full d a := by
  refine paired_le fun L hl R hr => ?_
  refine paired_of_span (f := cascade) ?_ hl hr
  rintro _ ⟨M, hm, N, hn, rfl⟩ _ ⟨X, hx, Y, hy, rfl⟩
  change (pullPair M N).comp (pullPair X Y) ∈ _
  rw [← pullPair_comp]
  exact Net.full_both (Net.full_seq hm hx) (Net.full_seq hn hy)

theorem full (h : Reorders u v) (d : Hardware G J) (a : J → Bool) : v.full d a ≤ u.full d a := by
  induction h with
  | refl => exact le_rfl
  | trans _ _ f g => exact g.trans f
  | seq _ _ f g =>
    exact paired_le fun _ hl _ hr => Net.full_seq (f hl) (g hr)
  | par _ _ f g =>
    exact paired_le fun _ hl _ hr => Net.full_both (f hl) (g hr)
  | ports _ i o f =>
    rintro _ ⟨L, hl, rfl⟩
    exact Net.full_wires i o (f hl)
  | assoc u v w => exact assoc_full d a u v w
  | swap u v w z _ _ => exact swap_full d a u v w z
  | spread u v i o =>
    refine paired_le ?_
    rintro _ ⟨M, hm, rfl⟩ _ ⟨N, hn, rfl⟩
    change (realign i (Equiv.refl _) M).comp (realign (Equiv.refl _) o N) ∈ _
    rw [← realign_comp]
    exact Net.full_wires i o (Net.full_seq hm hn)

end Reorders

namespace Net

theorem full_widen {d e : Hardware G J} {h k : J → Bool}
    (hl : ∀ j, k j = false → h j = false)
    (he : ∀ j, k j = false → ∀ g, (d.replace j g).adjoint.map = (e.replace j g).adjoint.map)
    (u : Net G J A B) : u.full d h ≤ u.full e k := by
  induction u with
  | gate j g =>
    rw [full, full]
    cases hk : k j
    · rw [hl j hk, he j hk]
    exact le_top
  | thenDo u v hu hv => exact paired_le fun _ hm _ hn => full_seq (hu hm) (hv hn)
  | both u v hu hv => exact paired_le fun _ hm _ hn => full_both (hu hm) (hv hn)
  | wires u i o hu =>
    rintro _ ⟨M, hm, rfl⟩
    exact full_wires i o (hu hm)

theorem full_ideal (h : J → Bool) (u : Net G J A B) :
    u.ideal.adjoint.map ∈ u.full (G.intact J) h := by
  induction u with
  | gate j g =>
    rw [full]
    split
    · exact Submodule.mem_top
    exact Submodule.subset_span rfl
  | thenDo u v hu hv =>
    have he : (v.ideal.comp u.ideal).adjoint.map = u.ideal.adjoint.map.comp v.ideal.adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    exact he.symm ▸ full_seq hu hv
  | both u v hu hv =>
    rw [← show tensorDevice u.ideal v.ideal = (u.both v).ideal from rfl, ← pullPair_pull]
    exact full_both hu hv
  | wires u i o hu =>
    rw [← show u.ideal.reindex (move Q i) (move Q o) = (u.wires i o).ideal from rfl,
      ← realign_pull]
    exact full_wires i o hu

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
