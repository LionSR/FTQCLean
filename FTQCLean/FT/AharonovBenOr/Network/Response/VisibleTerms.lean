/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Tied

/-!
# A marked discard is still a scalar trace

Noise in Definition 8 acts after the gate. At a zero-output gate,
a term of the joint expansion is a scalar, possibly complex. The
matching idle is multiplied by that scalar, without any positivity
or local trace-preservation assumption on the term.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
def visible (i : A → C) (o : B → D) (V : PullSpace Q C D) : PullSpace Q A B where
  carrier := {L | ∃ N ∈ V, Tied i o L N}
  zero_mem' := ⟨0, V.zero_mem, fun _ => by simp⟩
  add_mem' := by
    rintro L R ⟨M, hm, a⟩ ⟨N, hn, b⟩
    exact ⟨_, V.add_mem hm hn,
      fun X => by rw [LinearMap.add_apply, LinearMap.add_apply, a, b, map_add]⟩
  smul_mem' := by
    rintro z L ⟨M, hm, a⟩
    exact ⟨_, V.smul_mem z hm,
      fun X => by rw [LinearMap.smul_apply, LinearMap.smul_apply, a, map_smul]⟩

theorem visible_mem {i : A → C} {o : B → D} {V : PullSpace Q C D}
    {L : Pull Q A B} {N : Pull Q C D} (hn : N ∈ V) (he : Tied i o L N) :
    L ∈ visible i o V := ⟨_, hn, he⟩

theorem visible_post_sink (i : A → C) (o : B → D) (h : IsEmpty B) (L : Device Q A B)
    (hl : L.IsTP) (N : Device Q C D) (hn : N.IsTP) {V : PullSpace Q C D}
    (hv : N.adjoint.map ∈ V) (Z : Pull Q B B) :
    L.adjoint.map.comp Z ∈ visible i o V := by
  obtain ⟨z, _, hz⟩ := expose_sink o h (Z 1)
  refine visible_mem (V.smul_mem z hv) ?_
  intro M
  obtain ⟨a, he, hM⟩ := expose_sink o h M
  rw [he, hM, LinearMap.smul_apply, LinearMap.comp_apply]
  simp only [map_smul, hz, pull_one N hn, pull_one L hl, expose_one]
  exact smul_comm _ _ _

theorem visible_sink (a : J → Bool) (j : J) (g f : G.Symbol)
    (i : G.input g → G.input f) (o : G.output g → G.output f) (he : IsEmpty (G.output g)) :
    (Net.gate (G := G) j g).response a ≤
      visible i o ((Net.gate (G := G) j f).response a) := by
  have hn : (G.gate f).adjoint.map ∈ (Net.gate (G := G) j f).response a :=
    Net.response_ideal a _
  have hs := visible_post_sink i o he (G.gate g) (G.complete g) (G.gate f) (G.complete f) hn
  rw [Net.response]
  split
  · apply Submodule.span_le.mpr
    rintro _ ⟨X, Y, rfl⟩
    exact hs _
  apply Submodule.span_le.mpr
  rintro _ rfl
  exact hs LinearMap.id

end

end FTQCLean.AharonovBenOr.LevelReduction
