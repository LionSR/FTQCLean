/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisReadout

/-!
# Physical cut with a general input

A time-slice history splits at the boundary into two complete
channels. For marked local replacements we need the analogous
matrix identity even when the locations are selected adversarially.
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

theorem factor (v : Terminal G J B) (u : Net G J A B) (ht : (v.finish u).Timed)
    (h : J → Bool) (d : (v.timeline u ht).Noise h) :
    ∃ (K : Device Q A B) (D : Device Q B B), K.IsTP ∧ D.IsTP ∧
      K.adjoint.map ∈ u.response h ∧ D.adjoint.map ∈ cross (v.directions h) ∧
        ∀ M, ((v.timeline u ht).operate h d).map M = (D.comp K).map M := by
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    refine ⟨u.adversarial ht h d, D, u.adversarial_tp _ _ _, Coding.identity_tp _ _,
      u.adversarial_mem _ _ _, cross_pull D ?_, ?_⟩
    · intro i
      exact Submodule.subset_span (Set.mem_singleton _)
    intro M
    rw [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  obtain ⟨a, b, he⟩ := (u.timeline ht.1).append_cut (t.timeline ht.2) h d
  refine ⟨u.adversarial ht.1 h a, t.adversarial ht.2 h b,
    u.adversarial_tp _ _ _, t.adversarial_tp _ _ _, u.adversarial_mem _ _ _,
    t.response_le h (t.adversarial_mem _ _ _), ?_⟩
  intro M
  rw [KrausFamily.map_comp]
  exact he M

theorem replaced_before [Finite O] [DecidableEq O]
    {v : Terminal G J B} {u w : Net G J A B} {f g : Wire B Q → O} {h : J → Bool}
    (hv : v.Records u h f g) (hu : w.path h ≤ serial (u.path h) ⊤)
    (d : Hardware G J) (M : Act Q A A) :
    born g (((v.finish w).run h d).map M) = born f ((w.run h d).map M) := by
  have hf := cross_pull (w.run h d) (w.run_mem h d)
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    have he := hv.output_before (D := D) hu hf
      (cross_pull D fun _ => Submodule.subset_span (Set.mem_singleton _))
      (Coding.identity_tp _ _) M
    rwa [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
  exact hv.output_before hu hf (cross_pull (t.run h d) (t.run_mem h d)) (t.run_tp h d) M

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
