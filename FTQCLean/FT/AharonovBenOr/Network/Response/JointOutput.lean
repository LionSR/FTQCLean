/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Completion
import FTQCLean.FT.AharonovBenOr.Network.Response.SparseResponse

/-!
# Sparse responses with source discards

A complex term has the ideal event mass times its own total mass.
In particular, no separate normalization of locations or expansion
terms is needed under a joint quantum fault.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {R : Companion G} {u : Net G J start B} {v : Net G J start D}
  {o : B → D} [DecidableEq O] {a : J → Labels m r}
  {L : Pull Q (region S r start) (region S r B)}

theorem Extension.mass (e : Extension id o u v) (f : Wire B Q → O) (x : O) :
    SupportedChannel.mass (project o f) (v.ideal.map 1) x =
      SupportedChannel.mass f (u.ideal.map 1) x := by
  have he : test (project o f) x = expose o (test f x) := by
    rw [test, test, expose_diagonal]
    rfl
  have ht : Link id o u.ideal v.ideal := e.run _ _
  rw [trace_dual, trace_dual, he, ht, expose_id]

theorem Coding.project_test (c : Coding Q S) (r : ℕ) (o : B → D)
    (f : Wire B Q → O) (x : O) :
    test (project o f ∘ c.outcome r D) x =
      expose (regionMap S r o) (test (f ∘ c.outcome r B) x) := by
  have hf : project o f ∘ c.outcome r D = project (regionMap S r o) (f ∘ c.outcome r B) := by
    funext y
    change _ = f (c.outcome r B (y ∘ regionMap S r o))
    rw [c.outcome_regionMap]
    rfl
  rw [hf, test, test, expose_diagonal]
  rfl

theorem Book.LocalRule.response_test (h : P.LocalRule c.cut k) (hp : P.Aligned R)
    (hu : Completed R u) (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) (f : Wire B Q → O) (x : O) :
    (L (test (f ∘ c.outcome r B) x)).trace = (L 1).trace * mass f (u.ideal.map 1) x := by
  obtain ⟨_, o, v, hv, e⟩ := hu
  obtain ⟨N, hn, he⟩ := e.project hp a hl
  have hk := he 1
  rw [expose_one] at hk
  have hs := h.pure_test hv ha hn (project o f) x
  rwa [c.project_test, he, hk, e.extension.mass] at hs

theorem region_identity (S Q : Ports) (r : ℕ) :
    (1 : Act Q (region S r start) (region S r start)).trace = 1 := by
  have he := region_empty S start r ⟨fun x => Empty.elim x⟩
  let : Unique (Wire (region S r start) Q) :=
    ⟨⟨fun i => (he.false i).elim⟩, fun _ => funext fun i => (he.false i).elim⟩
  rw [Matrix.trace_one, Fintype.card_unique, Nat.cast_one]

theorem Book.LocalRule.joint_output (h : P.LocalRule c.cut k) (hp : P.Aligned R)
    (hu : Completed R u) (ha : ∀ j, Labels.Sparse k (a j))
    {K : Device Q (region S r start) (region S r B)} (ht : K.IsTP)
    (hl : K.adjoint.map ∈ (P.compile r u).response (flatten m r a)) (f : Wire B Q → O) :
    born (f ∘ c.outcome r B) (K.map 1) = u.expected f := by
  funext x
  rw [born, Net.expected, born, trace_dual, h.response_test hp hu ha hl, pull_one _ ht,
    region_identity, one_mul]

end

end FTQCLean.AharonovBenOr.LevelReduction
