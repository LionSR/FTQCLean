/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.PowerScaling
import FTQCLean.Quantum.Code.Qudit.RedundancyCheck

/-!
# Checked single-error optima and higher-distance savings

Each budget is measured in whole registers. The old column is the
projective existence test at the same block length and distance.
-/

open QCode QCode.Redundancy QCode.PowerChecks

namespace PowerTest

private theorem two : IsPrimePow 2 := Nat.prime_two.isPrimePow
private theorem three : IsPrimePow 3 := (by decide : Nat.Prime 3).isPrimePow

example : optimal 2 1000 1 = 12 ∧ Feasible 2 1000 988 1 ∧ sufficient 2 1000 1 = 23 := by
  have h : optimal 2 1000 1 = 12 :=
    single_exact (m := 10) two (by decide) (by decide) (by decide) (by decide)
  exact ⟨h,feasible_of_le (m := 12) two.one_lt h.le,
    (checked (n := 1000) (t := 1) (r := 12) (u := 23) two (by decide +kernel)).2.1⟩

example : optimal 2 1000000 1 = 22 ∧ Feasible 2 1000000 999978 1 ∧
    sufficient 2 1000000 1 = 43 := by
  have h : optimal 2 1000000 1 = 22 :=
    single_exact (m := 20) two (by decide) (by decide) (by decide) (by decide)
  exact ⟨h,feasible_of_le (m := 22) two.one_lt h.le,
    (checked (n := 1000000) (t := 1) (r := 22) (u := 43) two (by decide +kernel)).2.1⟩

example : optimal 3 729 1 = 8 ∧ Feasible 3 729 721 1 := by
  have h : optimal 3 729 1 = 8 := single_power (m := 6) three (by decide)
  exact ⟨h,feasible_of_le (m := 8) three.one_lt h.le⟩

private theorem budgets {q n t r new old : ℕ} (hq : IsPrimePow q)
    (h : check q n t r old) (hnew : splitCost q n t = new) :
    r ≤ optimal q n t ∧ optimal q n t ≤ new ∧ sufficient q n t = old ∧
      Feasible q n (n - new) t := by
  have hc := checked hq h
  have hu := (optimal_le_splitCost hq n t).trans hnew.le
  exact ⟨hc.2.2.1,hu,hc.2.1,feasible_of_le hq.one_lt hu⟩

example : 23 ≤ optimal 2 1024 2 ∧ optimal 2 1024 2 ≤ 32 ∧ sufficient 2 1024 2 = 42 ∧
    Feasible 2 1024 992 2 :=
  budgets two (by decide +kernel) (by decide +kernel)

example : 33 ≤ optimal 2 1024 3 ∧ optimal 2 1024 3 ≤ 42 ∧ sufficient 2 1024 3 = 60 ∧
    Feasible 2 1024 982 3 :=
  budgets two (by decide +kernel) (by decide +kernel)

example : 16 ≤ optimal 3 729 2 ∧ optimal 3 729 2 ≤ 20 ∧ sufficient 3 729 2 = 29 ∧
    Feasible 3 729 709 2 :=
  budgets three (by decide +kernel) (by decide +kernel)

example : 62 ≤ optimal 2 1000001 3 ∧ optimal 2 1000001 3 ≤ 83 ∧
    sufficient 2 1000001 3 = 120 ∧ Feasible 2 1000001 999918 3 :=
  budgets two (by decide +kernel) (by decide +kernel)

-- This length uses the second encoder on a nonempty 31-site remainder.
example : 51 ≤ optimal 2 65535 3 ∧ optimal 2 65535 3 ≤ 96 ∧
    sufficient 2 65535 3 = 97 ∧ Feasible 2 65535 65439 3 :=
  budgets two (by decide +kernel) (by decide +kernel)

example : 302 ≤ optimal 2 1048576 16 ∧ optimal 2 1048576 16 ≤ 482 ∧
    sufficient 2 1048576 16 = 574 ∧ Feasible 2 1048576 1048094 16 :=
  budgets two (by decide +kernel) (by decide +kernel)

end PowerTest
