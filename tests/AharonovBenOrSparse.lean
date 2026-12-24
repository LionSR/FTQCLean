import FTQCLean.FT.AharonovBenOr.Foundation.BadRectangles
import FTQCLean.FT.AharonovBenOr.Foundation.Majority

open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.Labels

-- Three bad children with budget two, each backed by three leaves.
example : bad 2 (extremizer (m := 7) 2 2) = true := by decide
example : weight (extremizer (m := 7) 2 2) = 9 := by decide

-- All seven faults are confined to one child.
def concentrated : Labels 7 2 :=
  fun i => constant (i == 0) 1

example : weight concentrated = 7 := by decide
example : bad 2 concentrated = false := by decide

-- Different fault dispersions at the same weight do not behave alike.
def dispersed : Labels 7 2 :=
  fun i j => decide ((i.val < 3 ∧ j.val < 2) ∨ (i.val = 2 ∧ j.val = 2))

example : weight dispersed = 7 := by decide
example : bad 1 concentrated = false := by decide
example : bad 1 dispersed = true := by decide

-- The base case never treats a faulty leaf as sparse, even with a huge budget.
example : bad (m := 7) (r := 0) 100 true = true := by decide

-- A tie is decoded as zero; the strict radius cannot be weakened uniformly.
example : majority (m := 2) (r := 1) (fun i => i == 0) = false := by decide

-- Overlapping supports obey the sum bound, not a disjointness hypothesis.
example :
    Sparse 2 (zip (· || ·) concentrated concentrated) :=
  sparse_union (k₁ := 1) (k₂ := 1) rfl rfl
