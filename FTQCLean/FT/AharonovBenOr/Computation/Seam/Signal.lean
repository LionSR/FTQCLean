/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Final

/-!
# Separating early and late costs before composing adjacent rectangles
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

inductive Signal (A : Ports)
  | quiet
  | early
  | late (i : A)
  | failed
deriving DecidableEq

namespace Signal

def cost : Signal A → ℕ
  | .quiet => 0
  | .early | .late _ => 1
  | .failed => 2

def demand (ℓ : ℕ) : Signal A → ℕ
  | .early => 1
  | _ => ℓ

def sends : Signal A → A → Bool
  | .late i, j => decide (i = j)
  | _, _ => false

def radius (ℓ : ℕ) (s : Signal A) (i : A) := if s.sends i then ℓ else 1

theorem single {s : Signal A} {i j : A} (hi : s.sends i) (hj : s.sends j) : i = j := by
  cases s with
  | late p => exact (of_decide_eq_true hi).symm.trans (of_decide_eq_true hj)
  | _ => cases hi

theorem classify (hl : 1 < ℓ) (n b : ℕ) (w : A → ℕ) :
    ∃ s : Signal A, s.cost ≤ n + ∑ i, w i + b ∧
      (s.cost < 2 → n + ∑ i, w i + b ≤ 1 ∧ s.demand ℓ ≤ ℓ ∧
        (n = 0 ∨ s.demand ℓ = 1) ∧ ∀ i, w i * ℓ + b ≤ s.radius ℓ i) := by
  by_cases hn : n + ∑ i, w i + b ≤ 1
  · have hx (i : A) := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    by_cases hw : ∃ i, 0 < w i
    · obtain ⟨i, hi⟩ := hw
      have h := hx i
      refine ⟨.late i, show 1 ≤ _ by omega, fun _ => ⟨hn, le_rfl, .inl (by omega), ?_⟩⟩
      intro j
      by_cases he : i = j
      · subst j
        simp [radius, sends, show w i = 1 by omega, show b = 0 by omega]
      have h₂ : w i + w j ≤ ∑ t, w t := by
        have hle := sum_le_sum_of_subset_of_nonneg (f := w)
          (subset_univ ({i, j} : Finset A)) (fun _ _ _ => Nat.zero_le _)
        simpa [he] using hle
      simp [radius, sends, he, show w j = 0 by omega, show b = 0 by omega]
    have h0 (i : A) : w i = 0 := Nat.eq_zero_of_not_pos fun hi => hw ⟨i, hi⟩
    by_cases hz : n = 0
    · refine ⟨.quiet, Nat.zero_le _, fun _ => ⟨hn, le_rfl, .inl hz, fun i => ?_⟩⟩
      simpa [radius, sends, h0] using (show b ≤ 1 by omega)
    refine ⟨.early, show 1 ≤ _ by omega, fun _ => ⟨hn, hl.le, .inr rfl, fun i => ?_⟩⟩
    simpa [radius, sends, h0] using (show b ≤ 1 by omega)
  exact ⟨.failed, show 2 ≤ _ by omega, fun h => False.elim ((lt_irrefl 2) h)⟩

end Signal

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
