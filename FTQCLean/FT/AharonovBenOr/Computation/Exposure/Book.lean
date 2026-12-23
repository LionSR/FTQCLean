/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Output
import FTQCLean.FT.AharonovBenOr.Computation.Input.CodeSynthesis

/-!
# Choosing a finite physical library uniformly for all positive spreads
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance Target

variable {W : SetUp Q}

theorem Definition20.paired_compiler (h : Definition20 (alphabet W) W S q ℓ)
    (hf : W.letters.Finite) (hq : 2 * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    let _ := h.sites
    ∃ (Y : InputCompiler W S 1) (μ : ℝ), 0 < μ ∧ μ ≤ 1 ∧
      ∀ (I : Type) [Fintype I] (A B : Ports) [Nonempty A] [Nonempty B]
        (y : Net (alphabet W).clocked I A B) (hn : y.Numbered) (ht : y.Timed)
        (ε : ℝ), 0 < ε → (Y.issue Nat.one_pos y hn ht ε).Output y μ ε := by
  let _ := h.sites
  by_cases he : ℓ = 1
  · subst ℓ
    let Y := h.library D hf hq
    refine ⟨Y, Y.rate, Y.rate_pos, Y.rate_le, ?_⟩
    intro I _ A B _ _ y hn ht ε hε
    exact Y.issued_output Nat.one_pos y hn ht h (h.library_verified D hf hq hd) hq hε
  have hl : 1 < ℓ := by have := h.positive; omega
  let Y := Seam.library h D hf hl hq
  obtain ⟨w, hw⟩ := Seam.library_valid h D hf hl hq hd
  refine ⟨Y, Seam.strength Y.slots w, Seam.strength_pos _ _, Seam.strength_le _ _, ?_⟩
  intro I _ A B _ _ y hn ht ε hε
  exact hw.issued hl hq y hn ht hε

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
