/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Stochastic

/-!
# Checking coherent routing and the cost of a shared selector
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

#check connected_input
#check Converts.parents
#check Converts.distance
#check packed_result
#check junction_full
#check router_tp

/-- Distinct input words really require different comparison permutations. -/
example (x : Q) (b c : Wire S Q) (h : b ≠ c) : choice x b ≠ choice x c := by
  intro he
  apply h
  funext i
  have hh : (b i, i) = (c i, i) := (choice_default x b i).symm.trans
    ((congrArg (fun e : grid Q S ≃ grid Q S => e (x, i)) he).trans (choice_default x c i))
  exact congrArg Prod.fst hh

/-- One Kraus index carries both sides of any off-diagonal entry. -/
example (x a : Q) (y z : Wire Q Q) :
    (router x).op a y (decode x (a, y)) * star ((router x).op a z (decode x (a, z))) = 1 := by
  simp [router]

/-- A single alarm marking two different producers cannot in general
preserve the input strength. This counterexample uses a positive law. -/
example : ¬ Converts
    (fun F : Finset Unit => if F.Nonempty then (univ : Finset Bool) else ∅)
    (1 / 2) (1 / 2) := by
  let W (_ : Finset Unit) : ℝ := 1 / 2
  have he : (univ : Finset (Finset Unit)) = {∅, {()}} := by decide
  have hs (g : Finset Unit → ℝ) : ∑ i, g i = g ∅ + g {()} := by
    rw [he, sum_insert (by decide), sum_singleton]
  intro h
  have hw : SignedClock.Bounded Seam.absolute W 1 (1 / 2) := by
    intro S
    have hm : S ∈ (univ : Finset (Finset Unit)) := mem_univ S
    rw [he] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> rw [sum_filter, hs] <;> norm_num [Seam.absolute, W]
  have hx := h ℝ Seam.absolute W zero_le_one hw univ
  rw [SignedClock.push_sum, sum_filter, hs] at hx
  norm_num [Seam.absolute, W] at hx

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
