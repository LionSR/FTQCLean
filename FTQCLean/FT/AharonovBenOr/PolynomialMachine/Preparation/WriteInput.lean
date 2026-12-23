/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.WriteLane

/-!
# A repeated basis word with damaged input sites

The damage mask for the incoming word becomes a window of arbitrary
operators on those sites. No distribution on the damaged symbols
is required.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

theorem fresh_column [DecidableEq X] [Fintype X] (x : X) (M : Matrix Y X ℂ)
    (y : Y) (i : Unit) : (M * freshState x) y i = M y x := by
  simp [Matrix.mul_apply, freshState]

theorem fresh_agrees (a : κ) {x : Wd} {s : Finset I}
    (hx : ∀ i ∉ s, x i = a) :
    freshState x ∈ Window s (freshState (fun _ : I => a)) := by
  let e := fun i => Equiv.addRight (x i - a)
  refine Submodule.subset_span ⟨fun i => forwardMatrix (e i), ?_, ?_⟩
  · intro i hi
    ext u v
    by_cases h : u = v <;> simp [fwd, Matrix.one_apply, e, hx i hi, h]
  ext y j
  rw [fresh_column, perm_tensor, fwd]
  have he : Equiv.piCongrRight e (fun _ => a) = x := by
    funext i
    change a + (x i - a) = x i
    exact add_sub_cancel _ _
  rw [he]
  rfl

theorem erase_moves [Nonempty I] {U V : Matrix Wd Unit ℂ} :
    Moves (eraseRight C₁ C₁ I) 1 (besideFresh U V) U := by
  intro n A _ ha
  obtain ⟨t, ht, he⟩ := erase_cols C₁ C₁ ha
  refine ⟨t, ht, ?_⟩
  intro s T _ hT
  rw [resolve]
  refine Submodule.sum_mem _ fun v _ => ?_
  rcases he v with hv | ⟨E, hE, hv⟩
  · simp [hv]
  rw [hv]
  exact window_site hE (keep_rows hT v)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
