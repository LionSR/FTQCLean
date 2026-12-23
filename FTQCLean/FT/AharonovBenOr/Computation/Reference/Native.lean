/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Resources

/-!
# A native diamond threshold and actual measurements of the same physical prefix
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target Entrance

variable {W : SetUp Q}

/-- Before physical readout, the timed prefix approximates the whole channel
in diamond norm at ideal encoding and comparison boundaries. The full
timeline also satisfies the two measured bounds with the actual decoder. -/
theorem Definition20.theorem12_13_channel
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ (μ : ℝ) (C : Budget) (E : Polylog), 0 < μ ∧ μ ≤ 1 ∧
    ∀ (J : Type) (A B : Ports) [Nonempty B]
      (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.level = PhysicalClock.depth 1 (Release.volume u) (precision ε) ∧
      z.Costed u C E ε ∧ Seam.Encoded z h.code u μ ε ∧
      ∃ x, Seam.Initial x z.rows ∧ C.Holds u x.net u.space ε ∧
        Seam.EncodedMap x h.code h.recovery u μ (ε / 2) := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := Seam.certified h hf hq
  refine ⟨Seam.strength Y.slots w, Y.budget, Seam.boundary W S, Seam.strength_pos _ _,
    Seam.strength_le _ _, ?_⟩
  intro J A B _ u ht ε hε
  exact ⟨_, hy.both u ht hε⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
