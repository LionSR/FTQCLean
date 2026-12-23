/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.LoaderBook
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Machine

/-!
# A single charge through damage to the repeated input and noisy loading
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

variable (D : Control (alphabet W).clocked)

theorem radius_loader [Nonempty S] (m : ℕ) (hq : ℓ ≤ q) (hd : D.Acts h.code W.blank) :
    Loads (Reader.install (h.loader D) m (h.loader_time D) W.blank) h.code 1 ℓ := by
  refine Loads.install_loads (u := h.loader D) ?_ ?_
  · change ((Script.place (h.loader D) _).index (Reader.bodySlot (h.loader D) m)).forget = _
    rw [Net.forget_index, Script.place_forget]
  intro n s hn M hm x a hx
  exact h.loader_scaled D hd hq ((Nat.mul_le_mul_right ℓ hn).trans (one_mul ℓ).le) hm hx

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
