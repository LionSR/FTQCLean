/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Reorder

/-!
# Pullbacks follow the clock

The interchange law is applied to arbitrary pairs of linear
maps. Thus a joint error term crossing a parallel cut can be
expanded before returning to the original circuit syntax.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Reorders

variable {u v : Net G J A B}

theorem assoc_response (a : J → Bool) (u : Net G J A B) (v : Net G J B C) (w : Net G J C D) :
    (u.thenDo (v.thenDo w)).response a ≤ ((u.thenDo v).thenDo w).response a := by
  refine paired_le fun L hl R hr => ?_
  let W := ((u.thenDo v).thenDo w).response a
  have he : (v.thenDo w).response a ≤ W.comap (cascade L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact Net.response_seq (Net.response_seq hl hm) hn
  exact he hr

theorem swap_response (a : J → Bool) (u : Net G J A B) (v : Net G J B C)
    (w : Net G J D E) (z : Net G J E F) :
    ((u.both w).thenDo (v.both z)).response a ≤ ((u.thenDo v).both (w.thenDo z)).response a := by
  refine paired_le fun L hl R hr => ?_
  refine paired_of_span (f := cascade) ?_ hl hr
  rintro _ ⟨M, hm, N, hn, rfl⟩ _ ⟨X, hx, Y, hy, rfl⟩
  change (pullPair M N).comp (pullPair X Y) ∈ _
  rw [← pullPair_comp]
  exact Net.response_both (Net.response_seq hm hx) (Net.response_seq hn hy)

theorem response (h : Reorders u v) (a : J → Bool) : v.response a ≤ u.response a := by
  induction h with
  | refl => exact le_rfl
  | trans _ _ f g => exact g.trans f
  | seq _ _ f g =>
    exact paired_le fun _ hl _ hr => Net.response_seq (f hl) (g hr)
  | par _ _ f g =>
    exact paired_le fun _ hl _ hr => Net.response_both (f hl) (g hr)
  | ports _ i o f =>
    rintro _ ⟨L, hl, rfl⟩
    exact Net.response_wires i o (f hl)
  | assoc u v w => exact assoc_response a u v w
  | swap u v w z _ _ => exact swap_response a u v w z
  | spread u v i o =>
    refine paired_le ?_
    rintro _ ⟨M, hm, rfl⟩ _ ⟨N, hn, rfl⟩
    change (realign i (Equiv.refl _) M).comp (realign (Equiv.refl _) o N) ∈ _
    rw [← realign_comp]
    exact Net.response_wires i o (Net.response_seq hm hn)

end Reorders

end

end FTQCLean.AharonovBenOr.LevelReduction
