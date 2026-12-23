/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Slice
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Order

/-!
# Transporting a time cut without choosing independent fault channels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

/-- For every mask the set of whole channels agrees. A slice error is
an arbitrary TP operation on the joint collection of struck outputs. -/
theorem align (u : Rows G J A B) {v : Net H J A B} (h : SameSites u.net v) :
    ∃ z : Rows H J A B, z.net = v ∧
      ∀ a L, Permitted u a L ↔ Permitted z a L := by
  induction u with
  | last s hs =>
    have hv := h.ticks.symm.trans hs
    refine ⟨.last v hv, rfl, fun a L => ?_⟩
    rw [last_step, last_step]
    change SameSites s v at h
    rw [h.strikes, h.ideal]
  | cons s hs t ih =>
    change SameSites (s.thenDo t.net) _ at h
    cases h with
    | seq p q =>
      obtain ⟨z, rfl, hk⟩ := ih q
      refine ⟨.cons _ (p.ticks.symm.trans hs) z, rfl, fun a L => ?_⟩
      simp only [next_step, p.strikes, p.ideal, hk]

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
