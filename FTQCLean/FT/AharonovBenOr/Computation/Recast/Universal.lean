/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Program
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Hardware

/-!
# The supplied procedures with raw inputs on any universal target dimension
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

theorem Definition20.theorem14_recast_executable (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    let _ := nonempty_sites h
    ∃ (t : Definition20 (alphabet W) W S q ℓ)
      (Z : Seam.Installation W S (alphabet W).clocked), Follows h t ∧ Z.Ready t ∧
    ∀ (T : Ports) (Y : Alphabet T) (hw : Y.UniversalFamily),
      let _ := @Nontrivial.to_nonempty T hw.dimension
      ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
        (D : Transit.Backend Z g Y), 0 < D.threshold ∧ DigitPress.Vacant D.compiler ∧
      ∀ (V : Alphabet T) [Finite V.Symbol], PolySource V → DigitPress.Compiles D a V := by
  let _ := nonempty_sites h
  obtain ⟨t, ht⟩ := hi.native
  obtain ⟨Z, hz, hall⟩ := t.theorem14_selected_hardware_executable hf hq hp
  exact ⟨t, Z, ht, hz, hall⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
