/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Transfer
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Synthesis

/-!
# Universal compilation in diamond distance and implementation of the physical vote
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

/-- The gate compiler acts on arbitrary bounded source channels.
The initial rows of the physical computation approximate the logical
channel at ideal coding boundaries, including every reference system.
The same timeline ends with a protected measurement of the output. -/
theorem Definition20.theorem14_channel
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
    ∀ (K : Alphabet Q), K.Bounded b →
    ∀ (J : Type) (A B : Ports) [Nonempty B]
      (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.Costed u C E ε ∧ Seam.Encoded z h.code u μ ε ∧
      ∃ x, Seam.Initial x z.rows ∧ C.Holds u x.net u.space ε ∧
        Seam.EncodedMap x h.code h.recovery u μ ε := by
  let _ := h.sites
  obtain ⟨Y, j, hy⟩ := Seam.certified h hf hq
  refine ⟨Seam.strength Y.slots j, Seam.strength_pos _ _, ?_⟩
  intro b
  obtain ⟨w, d, _, all⟩ := (clocked_complete h.universal).libraries b
  let C := (Seam.compiledBudget Y w d).increase
  let E := (InputCompiler.copies W S w d).increase
  refine ⟨C, E, ?_⟩
  intro K hK J A B _ u ht ε hε
  obtain ⟨I, y, he⟩ := translate (all K hK) u ht (by positivity : 0 < min (ε / 2) 1)
  have he' : 0 < ε / 2 := by positivity
  let z := Seam.stage Y y he.numbered he.timed (ε / 2)
  have hc : z.Costed u C E ε :=
    (Seam.compiled_cost Y he.numbered he.timed he' (price_translation he)).half hε
  have hm := hy.encoded y he.numbered he.timed he'
  obtain ⟨x, hx, hp⟩ := hy.implies y he.numbered he.timed he'
  exact ⟨z, hc, hm.translate he, x, hx, hx.cost hc.cost, hp.translate he hε⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
