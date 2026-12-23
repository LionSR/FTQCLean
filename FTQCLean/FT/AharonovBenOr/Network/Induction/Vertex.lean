/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ProgramLine
import FTQCLean.FT.AharonovBenOr.Network.Induction.Monomial

/-!
# Reading one physical symbol in register coordinates

The matrix convention follows the declared basis isomorphisms.
The inverse permutation occurs only in the pullback of amplitudes.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

open ReversibleArithmetic

namespace Program

def vertex (g : G.Symbol)
    (x : Wire (G.input g) Q ≃ X) (y : Wire (G.output g) Q ≃ Y) :
    Program G ⟨_, x⟩ ⟨_, y⟩ :=
  ⟨.gate () g, trivial⟩

theorem vertex_act (g : G.Symbol) (x : Wire (G.input g) Q ≃ X) (y : Wire (G.output g) Q ≃ Y)
    {F : Matrix Y X ℂ} (h : (vertex g x y).act 0 F) :
    ∃ i, F = ((G.gate g).op i).submatrix y.symm x.symm := by
  obtain ⟨a, ha, rfl⟩ := h
  change (0 = (0 : ℕ) ∧ ∃ i, a = (G.gate g).op i) ∨ 0 = (1 : ℕ) at ha
  rcases ha with ⟨_, i, rfl⟩ | he
  · exact ⟨i, rfl⟩
  cases he

theorem vertex_exact (g : G.Symbol)
    (x : Wire (G.input g) Q ≃ X) (y : Wire (G.output g) Q ≃ Y)
    (A : Act Q (G.output g) (G.input g)) (h : G.gate g = KrausFamily.single A) :
    (vertex g x y).Exact (A.submatrix y.symm x.symm) := by
  intro F hF
  have hh := vertex_act _ _ _ hF
  rw [h] at hh
  obtain ⟨i, rfl⟩ := hh
  rfl

theorem exposed_perm [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (a : Equiv.Perm Y) :
    (forwardMatrix (e.trans (a.trans e.symm))).submatrix e.symm e.symm =
      forwardMatrix a := by
  ext x y
  simp only [Matrix.submatrix_apply, forward_entry]
  apply ite_congr
  · apply propext
    change e.symm (a.symm (e (e.symm x))) = e.symm y ↔ a.symm x = y
    rw [e.apply_symm_apply, e.symm.injective.eq_iff]
  · exact fun _ => rfl
  exact fun _ => rfl

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
