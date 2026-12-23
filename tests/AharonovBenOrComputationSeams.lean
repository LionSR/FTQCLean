/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Reduction

/-!
# A collision moves a mark without duplicating a charge
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Seam Target

variable {W : SetUp Q}

-- Only one of the two successor gates receives the outstanding charge.
example :
    let s : Signal (.of Bool) := .late true
    let e : Signal one := .early
    e.mark (s.sends false).toNat = false ∧ e.mark (s.sends true).toNat = true ∧
      e.sends () = false := by decide

-- A second fault at the predecessor makes that gate bad. Its successor
-- loses the old charge. Per-gate upward closure would be unsound.
example :
    let e : Signal one := .early
    let s : Signal one := .late ()
    let b : Signal one := .failed
    s.mark 0 = false ∧ b.mark 0 = true ∧
      e.mark (s.sends ()).toNat = true ∧ e.mark (b.sends ()).toNat = false := by decide

-- With two outputs, attributing one late fault to both permits overcharging.
example : ¬ (2 * 2 ≤ 1 + 1 + 1 : Prop) := by decide

-- The two-spread bound applies at a value excluded by the uniform-radius schedule.
example (h : Definition20 (alphabet W) W S 5 2) (hf : W.letters.Finite)
    [DecidableEq J] (u : Net (alphabet W).clocked J A B) (hd : u.events.Nodup) :
    ∃ (m w : ℕ) (P : Book (alphabet W).clocked S m) (z : J → Rule J m w),
    ∀ a : Record J m,
      2 * paid (flags z a) u.events.toFinset ≤ strikes a u.events.toFinset ∧
      ∀ M ∈ (P.grow u).path a, ∀ i,
        (compareBlocks h.code h.recovery B).op i * M * h.code.columns A ∈
          u.path (flags z a) := by
  obtain ⟨m, _, _, w, P, _, _, _, _, _, hh⟩ :=
    one_level h hf (by decide) (by decide)
  obtain ⟨z, hz⟩ := hh J A B u hd
  exact ⟨m, w, P, z, hz⟩

#check Seam.Trace.single
#check Seam.one_level

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
