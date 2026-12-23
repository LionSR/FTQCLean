/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Threshold

/-!
# Testing a nonuniform column permutation and the physical boundaries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open Selector

#check selected_threshold
#check strong_compiler
#check columns_select
#check layout_cost
#check Trial.connected
#check Panel.Gives.transfer

/-- At depth zero the reader has no physical body. -/
example (G : Alphabet Q) (o : B ↪ J) [Nonempty B] [Nonempty S] (P : Book G S m)
    (R : Reader G S m) : ¬ ∃ a, ((Terminal.root G o).compile P R 0).body = some a := by
  rintro ⟨a, he⟩
  change none = some a at he
  cases he

/-- The selected candidate depends on the source wire even two
levels down. Choosing one value for the entire grid is unsound. -/
example (x : Q) (b : Wire A Q) (i j : A) (s t : S) (h : b i ≠ b j) :
    ¬ ∃ a : Q, ∀ k : A, choice x (Entrance.repetition S 2 b)
      (x, ((k, s), t)) = (a, ((k, s), t)) := by
  rintro ⟨a, ha⟩
  have hh (k : A) : b k = a := by
    have hc := (choice_default x (Entrance.repetition S 2 b) ((k, s), t)).symm.trans (ha k)
    exact congrArg Prod.fst hc
  exact h ((hh i).trans (hh j).symm)

/-- There is no physical copy of an arbitrary auxiliary constant in
the closed preparation input. -/
example (S : Ports) (r : ℕ) {x : Q} (z : Stored.Relay x t) (b : Wire A Q)
    (y : Wire (region S r start) Q) (i) :
    ∃ j, Sum.elim (z.coding _ (Entrance.repetition S r b)) y i = b j := by
  exact ⟨fromPin S A r z i, congrFun (atPins S r z b y) i⟩

example (d t : ℕ) (hd : 1 ≤ d) (ht : 1 ≤ t) (r : ℕ) :
    0 < Stored.allowance (t * d ^ r) := by
  have h := pow_pos (show 0 < d from hd) r
  have h' : 0 < t := ht
  unfold Stored.allowance
  positivity

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
