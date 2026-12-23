/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Cut

/-!
# Physical resource charges for the prefix of a measured run
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

open Target Entrance

variable {W : SetUp Q} {Y : NativeCompiler W S 1}
    {h : Definition20 (alphabet W) W S q ℓ} {ε : ℝ} [Nonempty S] [Nonempty B]

omit [Nonempty B] in
theorem Initial.cost {x y : Rows H I C F} (h : Initial x y)
    {u : Net G J A B} {D : Budget} (hc : D.Holds u y.net u.space ε) :
    D.Holds u x.net u.space ε := by
  obtain ⟨hl, ht, hs⟩ := h.bound
  exact ⟨(Nat.cast_le.mpr hs).trans hc.space, (Nat.cast_le.mpr ht).trans hc.time,
    (Nat.cast_le.mpr hl).trans hc.size⟩

theorem Certified.both (hy : Certified Y h w)
    (u : Net (alphabet W).clocked J A B) (ht : u.Timed) (hε : 0 < ε) :
    let z := output Y u ht ε
    let μ := strength Y.slots w
    z.level = PhysicalClock.depth 1 (Release.volume u) (precision ε) ∧
      z.Costed u Y.budget (boundary W S) ε ∧ Encoded z h.code u μ ε ∧
      ∃ x, Initial x z.rows ∧ Y.budget.Holds u x.net u.space ε ∧
        EncodedMap x h.code h.recovery u μ (ε / 2) := by
  obtain ⟨he, hc, hm⟩ := hy.schedule u ht hε
  obtain ⟨x, hx, hp⟩ := hy.channel u ht hε
  exact ⟨he, hc, hm, x, hx, hx.cost hc.cost, hp⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
