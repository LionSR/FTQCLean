/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Native
import FTQCLean.FT.AharonovBenOr.Computation.Input.LoadedTransfer
import FTQCLean.FT.AharonovBenOr.Computation.Input.Budget

/-!
# Universal input translation and the physical register charges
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

open Entrance Target

variable {W : SetUp Q} {ε μ : ℝ} {Y : NativeCompiler W S 1}
    {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

def compiledBudget (Y : NativeCompiler W S 1) (w d : ℕ) :=
  charges (registerPrice W w) d (max Y.width Y.reader.body.space)
    (Y.period + Y.reader.body.ticks) Y.slots 1 1 1

theorem volume_covered (h : PriceBound u y w d ε) :
    Release.volume y ≤ u.events.length * scale (registerPrice W w) d u.events.length (min ε 1) :=
  le_trans (by unfold Release.volume volume; omega) h.volume_bound

theorem compiled_charge (h : PriceBound u y w d ε)
    (hε : 0 < ε) (hb : 1 ≤ b)
    {a n : ℕ} (ha : a ≤ n * scale (registerPrice W w) d u.events.length (min ε 1)) :
    allowance 1 (Release.volume y) (precision ε) a b ≤
      n * (charge (registerPrice W w) d b 1).cost u.events.length ε := by
  have hs := overhead_bound (volume_covered h) ha (lt_min hε zero_lt_one) hb
  have ht := absorb u.events_pos hε (registerPrice W w) d b 1 n
  rw [Nat.cast_one, mul_one] at ht
  exact hs.trans ht

theorem compiled_cost [Fintype I] [Nonempty B] [Nonempty S] (Y : NativeCompiler W S 1)
    (hn : y.Numbered) (ht : y.Timed) (hε : 0 < ε) (h : PriceBound u y w d ε) :
    (stage Y y hn ht ε).Costed u (compiledBudget Y w d) (InputCompiler.copies W S w d) ε := by
  let ho := expense Y y hn ht ε
  have he := Release.fullTimeline_spec Y.book Y.reader _ y ho.timed
  have hl := register_mono W w d u.events.length (min ε 1)
  have hc := costed Y y hn ht hε
  refine ⟨hc.once, hc.timed, ?_, ?_⟩
  · have hs := (Nat.cast_le.mpr he.space).trans (ho.space.trans
      (compiled_charge h hε (Y.goodWidth.trans (le_max_left _ _))
        (h.space.trans (Nat.mul_le_mul_left _ hl))))
    have ht' := ho.time.trans (compiled_charge h hε (Y.goodPeriod.trans (Nat.le_add_right _ _))
      (h.time.trans (Nat.mul_le_mul_left _ hl)))
    have hn' := ho.size.trans (compiled_charge h hε Y.goodSlots (volume_covered h))
    rw [he.ticks] at ht'
    rw [he.events.length_eq] at hn'
    exact ⟨hs, ht', hn'⟩
  intro X
  rw [region_count]
  exact (resource_at_depth _ Nat.one_pos _ _ _ Fintype.card_pos).trans
    (compiled_charge h hε Fintype.card_pos (flat_bound _ _ _ _ _))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
