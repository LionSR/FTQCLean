/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Hardware
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Headline

/-!
# Both physical laws on the original gate menu under the local inventory condition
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

/-- The device may have unused symbols, and its symbol and port types
need not be those of the canonical menu. Its actual procedures are
represented site by site in the recursive construction. -/
theorem Definition20.theorem12_13_recast (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hb : G.Bounded k) :
    let _ := nonempty_sites h
    ∃ (t : Definition20 (alphabet W) W S q ℓ) (Z : Seam.Installation W S G.clocked),
      Follows h t ∧ Z.Ready t ∧ 0 < Z.device.threshold ∧
      ∃ (w d : ℕ) (C : Launch.Cost),
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
        (u : Net G.clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Launch.Built Z (max 1 k) w d u ε z) ∧
        ∀ z, Launch.Built Z (max 1 k) w d u ε z →
          C.Holds u z ε ∧ Launch.Physical z u Z.device.threshold ε := by
  let _ := nonempty_sites h
  obtain ⟨t, ht⟩ := hi.native
  obtain ⟨Z, hz, hp, hall⟩ :=
    t.theorem14_selected hf hq G.clocked (Recast.hardware (h := h) hi.recovery)
  obtain ⟨w, d, C, hc⟩ := hall (max 1 k)
  exact ⟨t, Z, ht, hz, hp, w, d, C, hc _ (Alphabet.clocked_bound hb)⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
