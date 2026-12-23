/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionReadPopulation

/-!
# A stronger invariant after each substitution

On every populated word, changing a letter cannot change the
composed report. Iteration along the free coordinates then proves
the cut invariant for the next reduction.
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


theorem Coding.Margin.agree (hc : c.Margin) {R : B → Mat (words S Q) Q}
    (hr : Allows c.cut.write β R) {a : Wire B Q} {x : Wire B (words S Q)}
    (hx : bank R x a ≠ 0) : Off β a (c.report ∘ x) :=
  fun i hi => (hc.same _ (hr i hi) _ _ (bank_nonzero hx i)).symm

theorem Fits.report_stable {W : Space Q (grid B S) (grid A S)}
    (h : Fits c.cut U (grouping W)) (hc : c.Margin)
    {f : Wire B Q → O} (hf : Insensitive U h.output f) :
    Stable W (f ∘ c.classicalRead B) := by
  apply stable_of_adjacent
  intro x y hx _ hxy
  obtain ⟨i, hi⟩ := hxy
  have hx' : Populated (grouping W) (collect B S Q x) := by
    obtain ⟨M, hm, z, hz⟩ := hx
    refine ⟨_, blocks_mem hm, collect A S Q z, ?_⟩
    simpa only [blocks, Matrix.submatrix_apply, Equiv.symm_apply_apply] using hz
  obtain ⟨R, a, hr, ha, he⟩ := h.population hx'
  have hy : Off h.output a (c.classicalRead B y) := by
    intro j hj
    refine (hc.extra _ (hr j hj) _ _ (bank_nonzero he j) _ ⟨i.2, fun t ht => ?_⟩).symm
    exact hi (j, t) (fun e => ht (congrArg Prod.snd e))
  exact (hf _ _ ha (hc.agree hr he)).symm.trans (hf _ _ ha hy)

end

end FTQCLean.AharonovBenOr.LevelReduction
