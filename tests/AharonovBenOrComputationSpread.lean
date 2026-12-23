/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.SpreadControl
import FTQCLean.FT.AharonovBenOr.Computation.Code.StateSpread

/-!
# An old path bound must hold uniformly before an additional strike
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

-- A bound for one lucky old channel need not survive an unrelated second choice.
example {a b : Q} (hab : a ≠ b) :
    ¬∀ (d : Q) (e : Q × Q) (n : Unit → ℕ),
      Deviation (oneBlock two) n (BasisCase.state (doublet d a))
        (BasisCase.state (doublet a a)) →
      Deviation (oneBlock two) (fun i => n i + 1) (BasisCase.state (doublet e.1 e.2))
        (BasisCase.state (doublet a a)) := BasisCase.pairwise_false hab

-- Once a first-site reset is available the uniform bound handles any joint state.
example {a b : Q} (hab : a ≠ b) (M : L → Act Q (side two start) (side two start))
    (ht : ∀ l, (M l).trace = 1) :
    Grows (oneBlock two) 1 (BasisCase.state (doublet a a))
      (fun z => BasisCase.state (doublet z a)) M :=
  BasisCase.joint_growth hab ⟨b, rfl⟩ _ ht

-- Any pointwise proof retaining an old choice is sufficient for the new rule.
example {goal : Act Q (side A R) (side A R)} {part : A → J}
    {ρ : I → Act Q (side A R) (side A R)} {σ : L → Act Q (side A R) (side A R)}
    (h : ∀ l, ∃ i, ∀ n, Deviation part n (ρ i) goal →
      Deviation part (fun j => n j + ℓ) (σ l) goal) :
    Grows part ℓ goal ρ σ := Grows.of_coupling h

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
