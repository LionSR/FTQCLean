/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Clock
import FTQCLean.FT.AharonovBenOr.Network.Response.ShadowResponse
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Guard

/-!
# Comparing arbitrary joint replacements with the pure completion

At a damaged discard even the Kraus vectors of the sink may change.
On the extended circuit a linear functional evaluating the new
register at a basis state gives the required lift. Trace preservation
will be needed only for the actual prefix.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

theorem visible_full_sink (q : Q) (a : J → Bool) (j : J) (g f : G.Symbol)
    (i : G.input g → G.input f) (o : G.output g → G.output f) (he : IsEmpty (G.output g)) :
    (Net.gate (G := G) j g).full (G.intact J) a ≤
      visible i o ((Net.gate (G := G) j f).full (G.intact J) a) := by
  have hn : (G.gate f).adjoint.map ∈ (Net.gate (G := G) j f).full (G.intact J) a :=
    Net.full_ideal a _
  rw [Net.full]
  split
  · rename_i h
    intro L _
    let x : Wire (G.output f) Q := fun _ => q
    let N : Pull Q (G.input f) (G.output f) :=
      { toFun := fun X => X x x • expose i (L 1)
        map_add' := by intros; simp [add_smul]
        map_smul' := by intros; simp [mul_smul] }
    refine visible_mem (N := N) (by simp [Net.full, h]) ?_
    intro M
    obtain ⟨z, hM, hL⟩ := expose_sink o he M
    have ho : N 1 = expose i (L 1) := by
      change (1 : Act Q (G.output f) (G.output f)) x x • expose i (L 1) = _
      rw [Matrix.one_apply_eq, one_smul]
    rw [hM, hL, map_smul, map_smul, map_smul, ho]
  apply Submodule.span_le.mpr
  rintro _ rfl
  exact visible_post_sink i o he (G.gate g) (G.complete g) (G.gate f) (G.complete f) hn LinearMap.id

variable {R : Companion G} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Shadow.full (q : Q) (e : Shadow R i o u v) (a : J → Bool) :
    u.full (G.intact J) a ≤ visible i o (v.full (G.intact J) a) := by
  induction e with
  | same => exact fun _ h => visible_mem h (Tied.refl _)
  | sink j h => exact visible_full_sink q a j _ _ _ _ (R.empty h)
  | thenDo _ _ l n =>
    refine paired_le ?_
    intro M hm N hn
    obtain ⟨_, hL, hM⟩ := l hm
    obtain ⟨_, hR, hN⟩ := n hn
    exact visible_mem (Net.full_seq hL hR) (hM.thenDo hN)
  | both _ _ l n =>
    refine paired_le ?_
    intro M hm N hn
    obtain ⟨_, hL, hM⟩ := l hm
    obtain ⟨_, hR, hN⟩ := n hn
    exact visible_mem (Net.full_both hL hR) (hM.both hN)
  | attach _ w l =>
    intro M hm
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.full_both hL (w.full_ideal a))
      (hM.attach _ (pull_one _ w.ideal_tp))
  | wires _ j k p q x y l =>
    rintro _ ⟨M, hm, rfl⟩
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.full_wires p q hL) (hM.wires j k p q x y)
  | reroute _ j k x y l =>
    intro M hm
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.full_wires j k hL) (hM.reroute j k x y)

variable {T : Ports} (a : Adapter Q T)

def Companion.guard (R : Companion G) : Companion (G.guard a) where
  paired := R.paired
  empty := R.empty

theorem Shadow.guard (h : Shadow R i o u v) :
    Shadow (R.guard a) i o (u.guard a) (v.guard a) := by
  induction h with
  | same => exact Shadow.same _
  | sink j h => exact Shadow.sink j h
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach (w.guard a)
  | wires _ j k l m x y e => exact e.wires j k l m x y
  | reroute _ j k x y e => exact e.reroute j k x y

end

end FTQCLean.AharonovBenOr.LevelReduction
