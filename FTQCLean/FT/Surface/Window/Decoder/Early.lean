/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Stream

/-!
# The first symptom of an isolated readout error

For a word with one fault, a nonzero earlier detector forces the
single fitted correction to lie before the cut. Its endpoint must
then account for the entire next detector, whatever the tie rule.
-/

open Finset Matrix

namespace SurfaceComputation.Window

namespace Band

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
  {P : DistProblem J O V} (B : Band P)

theorem early {b i : ℕ} (hb : 4 ≤ b) {f : V → F2} (one : (F2.support f).card ≤ 1)
    {y : J → F2} (eq : y = P.H *ᵥ f) {j : J} (left : B.row j < i) (hit : y j ≠ 0)
    (z : B.Edge i) : B.state b y i z = y z.val := by
  classical
  have sparse : ¬ Dense P b f := by
    rintro ⟨C, h, -, third⟩
    have le := (card_le_card (inter_subset_right (s₁ := C))).trans one
    omega
  have opt := B.optimal sparse
  rw [← eq] at opt
  let g := B.decode b y
  have small : (F2.support g).card ≤ 1 := (opt.2 f eq.symm).trans one
  have e : B.past i g = g := by
    funext v
    by_cases h : B.time v < i
    · exact ite_eq_left h
    have zero : g v = 0 := by
      by_contra ne
      apply hit
      have same : (P.H *ᵥ g) j = (P.H *ᵥ 0) j := by
        apply check_congr
        intro u hu
        by_contra nu
        have uv := card_le_one.mp small u (F2.mem_support.mpr nu) v (F2.mem_support.mpr ne)
        exact h (uv ▸ (B.span j u hu).1.trans_lt left)
      exact (congrFun opt.1.symm j).trans (same.trans (by simp))
    rw [past, zero, ite_self]
  rw [state_eq, carry, show B.past i (B.decode b y) = g from e]
  exact congrFun opt.1 _

end Band

end SurfaceComputation.Window
