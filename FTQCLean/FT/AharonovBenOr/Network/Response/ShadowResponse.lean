/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.VisibleTerms
import FTQCLean.FT.AharonovBenOr.Network.Response.Alignment

/-!
# Transporting the joint response to a circuit retaining its wires

All intervening tensor products and ports respect the comparison.
The spare wires used only in the proof carry noiseless vertices.
A response space always allows those vertices even at a marked label.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
variable {R : Companion G} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Shadow.response (e : Shadow R i o u v) (a : J → Bool) :
    u.response a ≤ visible i o (v.response a) := by
  induction e with
  | same => exact fun _ h => visible_mem h (Tied.refl _)
  | sink j h => exact visible_sink a j _ _ _ _ (R.empty h)
  | thenDo _ _ l n =>
    refine paired_le ?_
    intro M hm N hn
    obtain ⟨_, hL, hM⟩ := l hm
    obtain ⟨_, hR, hN⟩ := n hn
    exact visible_mem (Net.response_seq hL hR) (hM.thenDo hN)
  | both _ _ l n =>
    refine paired_le ?_
    intro M hm N hn
    obtain ⟨_, hL, hM⟩ := l hm
    obtain ⟨_, hR, hN⟩ := n hn
    exact visible_mem (Net.response_both hL hR) (hM.both hN)
  | attach _ w l =>
    intro M hm
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.response_both hL (w.response_ideal a))
      (hM.attach _ (pull_one _ w.ideal_tp))
  | wires _ j k p q x y l =>
    rintro _ ⟨M, hm, rfl⟩
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.response_wires p q hL) (hM.wires j k p q x y)
  | reroute _ j k x y l =>
    intro M hm
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.response_wires j k hL) (hM.reroute j k x y)

theorem Shadow.project {v : Net G J A D} (e : Shadow R id o u v)
    (hp : P.Aligned R) (a : J → Labels m r) {L : Pull Q (region S r A) (region S r B)}
    (hl : L ∈ (P.compile r u).response (flatten m r a)) :
    ∃ N ∈ (P.compile r v).response (flatten m r a),
      ∀ M, N (expose (regionMap S r o) M) = L M := by
  have he := (e.compile hp r).response _ hl
  rw [regionMap_id] at he
  obtain ⟨N, hn, hN⟩ := he
  exact ⟨N, hn, fun M => (hN M).trans (expose_id _)⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
