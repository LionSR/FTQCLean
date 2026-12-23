/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.TranslationCost
import FTQCLean.FT.AharonovBenOr.Network.Basis.Volume
import FTQCLean.FT.AharonovBenOr.Computation.Run.Execution

/-!
# Resource factors in terms of the original source volume and tolerance
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

variable {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

theorem register_mono (W : SetUp Q) (w d n : ℕ) (ε : ℝ) :
    scale w d n ε ≤ scale (registerPrice W w) d n ε :=
  (Nat.le_mul_of_pos_left _ (show 0 < 1 + 2 * maxPorts W by omega)).trans
    (register_scale _ _ _ _ _)

theorem PriceBound.price_bound (h : PriceBound u y w d ε)
    (hk : 0 < k) (hε : 0 < ε) (hb : 1 ≤ b)
    {a n : ℕ} (ha : a ≤ n * scale (registerPrice W w) d u.events.length (min ε 1)) :
    allowance k (volume y) (precision ε) a b ≤
      n * (charge (registerPrice W w) d b 1).cost u.events.length ε := by
  refine (allowance_one hk hb _ _ _).trans ?_
  have hs := overhead_bound h.volume_bound ha (lt_min hε zero_lt_one) hb
  have ht := absorb u.events_pos hε (registerPrice W w) d b 1 n
  rw [Nat.cast_one, mul_one] at ht
  exact hs.trans ht

theorem PriceBound.register (h : PriceBound u y w d ε)
    (hk : 0 < k) (hε : 0 < ε) (S X : Ports) [Nonempty S]
    (he : r = depth k (volume y) (precision ε)) :
    (Fintype.card (region S r X) : ℝ) ≤ Fintype.card X *
      (charge (registerPrice W w) d (Fintype.card S) 1).cost u.events.length ε := by
  rw [region_count, he]
  exact (resource_at_depth _ hk _ _ _ Fintype.card_pos).trans
    (h.price_bound hk hε Fintype.card_pos (flat_bound _ _ _ _ _))

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
