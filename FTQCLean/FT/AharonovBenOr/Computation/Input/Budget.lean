/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Allowance

/-!
# Input and output overhead in the same three resource bounds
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

namespace InputCompiler

variable (Y : InputCompiler W S k)

def budget (w d : ℕ) : Budget :=
  charges (registerPrice W w) d (max Y.loader.body.space (max Y.width Y.reader.body.space))
    (Y.loader.body.ticks + (Y.period + Y.reader.body.ticks)) Y.slots 1 1 1

def copies (W : SetUp Q) (S : Ports) (w d : ℕ) : Polylog :=
  charge (registerPrice W w) d (Fintype.card S) 1

variable [Nonempty S] [Nonempty A] [Nonempty B]

theorem costs (hk : 0 < k) (hε : 0 < ε) (h : PriceBound u y w d ε)
    (ho : Cost Y.book Y.loader Y.reader Y.period Y.width k (precision ε) r y) :
    (Y.budget w d).Holds u (fullTimeline Y.book Y.loader Y.reader r y ho.timed).net u.space ε := by
  have he := fullTimeline_spec Y.book Y.loader Y.reader r y ho.timed
  have hl := register_mono W w d u.events.length (min ε 1)
  constructor
  · exact (Nat.cast_le.mpr he.space).trans (ho.space.trans
      (h.price_bound hk hε (Y.goodWidth.trans ((le_max_left _ _).trans (le_max_right _ _)))
        (h.space.trans (Nat.mul_le_mul_left _ hl))))
  · rw [← he.ticks]
    exact ho.time.trans (h.price_bound hk hε
      (Y.goodPeriod.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))
      (h.time.trans (Nat.mul_le_mul_left _ hl)))
  rw [← he.events.length_eq]
  exact ho.size.trans (h.price_bound hk hε Y.goodSlots h.volume_bound)

end InputCompiler

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
