/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Weight

/-!
# Splitting a symplectic vector between a region and its complement

Both the vector and its site weight are additive under this split.
-/

namespace Symp

variable {ι K : Type*} [Semiring K] (A : Set ι) [DecidablePred (· ∈ A)]

theorem restrict_add_compl (p : Symp ι K) : restrict A p + restrict Aᶜ p = p := by
  funext i
  cases i with
  | inl j | inr j => by_cases hj : j ∈ A <;> simp [hj]

variable [Fintype ι] [DecidableEq K]

theorem support_restrict (p : Symp ι K) :
    support (restrict A p) = (support p).filter (· ∈ A) := by
  ext i
  by_cases hi : i ∈ A <;> simp [hi]

theorem weight_restrict_add_compl (p : Symp ι K) :
    weight (restrict A p) + weight (restrict Aᶜ p) = weight p := by
  rw [weight, weight, weight, support_restrict, support_restrict]
  exact Finset.card_filter_add_card_filter_not _

end Symp
