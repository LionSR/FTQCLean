/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Data.Finset.Powerset

/-!
# Binary Hamming ball as a collection of supports
-/

namespace Finset

variable {ι : Type*} {A U : Finset ι} {t : ℕ}

/-- All supports in `A` of size at most `t`. -/
def supportBall (A : Finset ι) (t : ℕ) := A.powerset.filter fun U => #U ≤ t

@[simp] theorem mem_supportBall : U ∈ supportBall A t ↔ U ⊆ A ∧ #U ≤ t := by
  simp [supportBall]

theorem card_supportBall (A : Finset ι) (t : ℕ) :
    #(supportBall A t) = hammingBallCard 2 #A t := by
  classical
  rw [hammingBallCard, card_eq_sum_card_fiberwise (f := Finset.card)
    (t := range (t + 1)) (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_supportBall.mp hS).2))]
  refine sum_congr rfl fun i hi => ?_
  have he : ((supportBall A t).filter fun S => #S = i) = A.powersetCard i := by
    ext S
    simp only [mem_filter, mem_supportBall, mem_powersetCard]
    have := mem_range.mp hi
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.symm ▸ Nat.le_of_lt_succ this⟩, h.2⟩
  rw [he, card_powersetCard]
  simp

@[simp] theorem supportBall_univ [Fintype ι] (t : ℕ) :
    supportBall (univ : Finset ι) t = univ.filter fun U : Finset ι => #U ≤ t := by
  ext
  simp

end Finset
