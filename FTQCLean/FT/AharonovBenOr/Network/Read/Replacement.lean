/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Joint
import FTQCLean.FT.AharonovBenOr.Network.Channel.ExtendBorn

/-!
# Decoded outputs for arbitrary marked replacements

A marked vertex can replace the entire ideal operation. The path
argument therefore also supports the masked terms used in the
signed expansion of coherent noise.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

namespace Terminal

variable {v : Terminal G J B} {u : Net G J A B}
    {f g : Wire B Q → O} {h : J → Bool} [Finite O] [DecidableEq O]

theorem Records.replaced (hv : v.Records u h f g) (d : Hardware G J) :
    born g (((v.finish u).run h d).map 1) = born f ((u.run h d).map 1) := by
  have hf := cross_pull (u.run h d) (u.run_mem h d)
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    have he := hv.output (D := D) hf
      (cross_pull D fun _ => Submodule.subset_span (Set.mem_singleton _))
      (Coding.identity_tp _ _)
    rwa [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
  exact hv.output hf (cross_pull (t.run h d) (t.run_mem h d)) (t.run_tp h d)

variable [Nonempty S] [Nonempty B] {R : Reader G S m} {D : Companion G}

theorem sparse_replaced (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    {u : Net G J start B} (hu : Completed D u)
    (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j))
    (d : Hardware G (sites m r J)) :
    let v := (root G e).compile P R r
    let b := P.compile r u
    born (f ∘ R.ballot r B) (((v.finish b).run (flatten m r a) d).map 1) = u.expected f := by
  obtain ⟨_, _, w, hw, he⟩ := hu
  exact ((sparse l hc hr u e f ha).replaced d).trans
    (l.output_of_extension he.extension hw f a d ha)

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
