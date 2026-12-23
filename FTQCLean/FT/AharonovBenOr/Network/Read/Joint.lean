/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Timeline

/-!
# Exact readout for sparse joint faults

Every draw of the physical time-slice channels has a complete
operation before and after the cut. Neither the time-slice law
nor the product path distribution is used in this step.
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

theorem timeline_cut (v : Terminal G J B) (u : Net G J A B) (ht : (v.finish u).Timed)
    (h : J → Bool) (d : (v.timeline u ht).Noise h) :
    ∃ (K : Device Q A B) (D : Device Q B B), K.IsTP ∧ D.IsTP ∧
      K.adjoint.map ∈ u.response h ∧ D.adjoint.map ∈ cross (v.directions h) ∧
        ((v.timeline u ht).operate h d).map 1 = (D.comp K).map 1 := by
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    refine ⟨u.adversarial ht h d, D, u.adversarial_tp _ _ _, Coding.identity_tp _ _,
      u.adversarial_mem _ _ _, cross_pull D ?_, ?_⟩
    · intro i
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  obtain ⟨a, b, he⟩ := (u.timeline ht.1).append_cut (t.timeline ht.2) h d
  refine ⟨u.adversarial ht.1 h a, t.adversarial ht.2 h b,
    u.adversarial_tp _ _ _, t.adversarial_tp _ _ _, u.adversarial_mem _ _ _,
    t.response_le h (t.adversarial_mem _ _ _), ?_⟩
  rw [KrausFamily.map_comp]
  exact he 1

variable [Nonempty S] [Nonempty B] [Finite O] [DecidableEq O]
    {R : Reader G S m} {D : Companion G}

def root (G : Alphabet Q) (e : B ↪ J) : Terminal G J B := ⟨none, e⟩

theorem sparse_joint (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J start B} (hu : Completed D u)
    (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    let v := (root G e).compile P R r
    let b := P.compile r u
    ∀ (ht : (v.finish b).Timed) (d : (v.timeline b ht).Noise (flatten m r a)),
      born (f ∘ R.ballot r B) (((v.timeline b ht).operate (flatten m r a) d).map 1) =
        u.expected f := by
  intro v b ht d
  obtain ⟨K, T, hk, ht', hk', hm, he⟩ := v.timeline_cut b ht _ d
  have hv := sparse l hc hr u e f ha
  rw [he, hv.output (b.response_le _ hk') hm ht']
  exact l.joint_output hp hu ha hk hk' f

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
