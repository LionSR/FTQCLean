import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedReadout
import FTQCLean.FT.Counting.RectangleExpansion
import FTQCLean.FT.Counting.RectangleOrdering

open FTQCLean.OrderedFaultExpansion
open FTQCLean.AharonovBenOr

def splits : List (Split ℤ) := [⟨3, 1⟩, ⟨4, 2⟩]

example : pathMass splits 0 = 12 := by decide
example : pathMass splits 1 = 8 := by decide
example : pathMass splits 2 = 2 := by decide
example : pathMass splits 3 = 0 := by decide

example : ∃ (a b : Bool → Bool), a (b (a false)) ≠ a (a (b false)) :=
  interleaving_can_change_result
