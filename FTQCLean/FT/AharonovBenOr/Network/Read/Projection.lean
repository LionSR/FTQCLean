/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Selection
import FTQCLean.FT.AharonovBenOr.Network.Read.Insensitive

/-!
# Passing a report projector through a complete recursive level

The projector is moved through each writer in the interface span.
Damaged writes may be arbitrary. On populated rows the coarser
report is insensitive to the damaged outputs.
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


variable [DecidableEq O] {f : Wire B Q → O} {W : Space Q (grid B S) (grid A S)}

theorem Fits.selected_terms (h : Fits c.cut U V) (hc : c.Margin)
    (hf : Insensitive U h.output f) (z : O) {M : Act (words S Q) B A}
    (hm : M ∈ V) :
    test (fun x : Wire B (words S Q) => f (c.report ∘ x)) z * M ∈
      c.cut.through h.input h.output (selected f z U) := by
  let T := c.cut.through h.input h.output (selected f z U)
  let D : Act (words S Q) B B := test (fun x : Wire B (words S Q) => f (c.report ∘ x)) z
  refine Submodule.span_induction (p := fun (N : Act (words S Q) B A) _ => D * N ∈ T)
    ?_ ?_ ?_ ?_ (h.inside hm)
  · rintro _ ⟨L, R, G, hl, hr, hg, rfl⟩
    have he : D * (bank R * G) = bank R * (test f z * G) := by
      refine test_through (f := fun x : Wire B (words S Q) => f (c.report ∘ x)) ?_
      intro x y a hx hy
      exact hf _ _ ⟨G, hg, a, hy⟩ (hc.agree hr hx)
    rw [← Matrix.mul_assoc, he]
    exact c.cut.factor hl hr (selected_mem _ _ hg)
  · rw [Matrix.mul_zero]
    exact T.zero_mem
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add]
    exact T.add_mem hx hy
  · intro a X _ hx
    rw [Matrix.mul_smul]
    exact T.smul_mem _ hx

theorem blocks_selected (c : Coding Q S) (f : Wire B Q → O) (z : O)
    (M : Act Q (grid B S) (grid A S)) :
    blocks (test (f ∘ c.classicalRead B) z * M) =
      test (fun x : Wire B (words S Q) => f (c.report ∘ x)) z * blocks M := by
  ext x y
  rw [blocks, Matrix.submatrix_apply, test, test, Matrix.diagonal_mul, Matrix.diagonal_mul]
  rfl

def Fits.project (h : Fits c.cut U (grouping W)) (hc : c.Margin)
    (hf : Insensitive U h.output f) (z : O) :
    Fits c.cut (selected f z U) (grouping (selected (f ∘ c.classicalRead B) z W)) where
  input := h.input
  output := h.output
  before := RightClosed.selected h.before f z
  after := LeftClosed.selected h.after hf z
  inside := by
    rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
    change blocks (test (f ∘ c.classicalRead B) z * M) ∈ _
    rw [blocks_selected]
    exact h.selected_terms hc hf z (blocks_mem hm)

end

end FTQCLean.AharonovBenOr.LevelReduction
