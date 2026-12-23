/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Headline

/-!
# End-to-end program checks for the supplied code
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Press CircuitCode

#check Definition20.theorem14_selected_executable
#check Definition20.theorem12_13_selected_executable
#check Definition20.theorem14_selected_effective
#check Press.Compiles
#check Press.synthesis
#check Press.protected_script
#check Press.install
#check Press.Installed.certified
#check Press.Delivery.printed
#check Press.Delivery.install
#check Press.Delivery.resources
#check Press.Delivery.unique

/-- Two source wires, two labels, two sites. Each selector takes one
control and two candidates. Restoring the bank order matters. -/
example : layoutIn 2 4 2 = [0, 3, 6, 9, 1, 4, 2, 5, 7, 10, 8, 11] ∧
    layoutOut 2 4 2 = [0, 2, 1, 3, 4, 6, 5, 7] ∧
    layoutOut 2 4 2 ≠ List.range 8 := by decide

/-- Counting copies alone does not ensure the right input is broadcast.
Two distinct letters cannot have interchanged source addresses. -/
example {p : A → ℕ} {a : X → ℕ} {f g : X → A}
    (hi : Raw A X p f a n) (hp : Numbering (A := A) p) {i : X} (h : f i ≠ g i) :
    ¬ Raw A X p g a n := by
  intro he
  exact h (hp.inj ((hi.rank i).symm.trans (he.rank i)))

/-- The extra tick after a full base period needs a new memory level. -/
example : copies 3 = 1 ∧ copies 4 = 5 ∧ copies 12 = 5 ∧ copies 13 = 25 := by
  simp [copies, unfoldPlan, pinch, prior]

/-- Every realization of one legal file yields the same parsed table.
An altered gate count cannot pass the same parser. -/
example {M : Printer G H} {L R : Processor} {C : Launch.Cost}
    {u : Net G J A B} {l : List (Token H.Symbol)} {p p' : CircuitCode.Wiring H}
    {z : Seam.Panel H A B} {μ ε : ℝ} (hd : Delivery M L R C u k n l p z μ ε)
    (hne : p'.size ≠ p.size) : ¬ p'.Parses l := by
  intro ht
  exact hne (ht.count_eq.symm.trans hd.table.count_eq)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
