/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Native
import FTQCLean.FT.AharonovBenOr.Computation.Press.Headline

/-!
# Polynomial-time compilation for the supplied alphabet with its own symbols
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target Recast

variable {W : SetUp Q}

open CircuitCode

theorem Definition20.theorem12_13_recast_executable (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    let _ := nonempty_sites h
    ∃ (t : Definition20 (alphabet W) W S q ℓ) (Z : Seam.Installation W S G.clocked),
      Follows h t ∧ Z.Ready t ∧ 0 < Z.device.threshold ∧
      (∀ (K : Alphabet Q) [Finite K.Symbol], PolySource K → Press.Compiles Z K) ∧
      (∀ [Finite G.Symbol], PolySource G → Press.Compiles Z G.clocked) := by
  let _ := nonempty_sites h
  obtain ⟨t, ht⟩ := hi.native
  obtain ⟨Z, hz, hm, hall⟩ :=
    t.theorem14_selected_executable hf hq hp G.clocked (Recast.hardware (h := h) hi.recovery)
  refine ⟨t, Z, ht, hz, hm, hall, ?_⟩
  intro hG hg
  let _ : Finite G.clocked.Symbol := inferInstanceAs (Finite (Option G.Symbol))
  exact hall _ (PolySource.clocked hg)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
