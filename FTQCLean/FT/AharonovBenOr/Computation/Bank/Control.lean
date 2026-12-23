/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Time

/-!
# Control the time for which the raw words must be stored
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Target

variable (Z : Installation W S H) {u : Net G J A B}

theorem columns_bound (k w d n r : ℕ) (ε : ℝ) :
    Fintype.card S ^ r ≤ multiplier Z k w d n r ε := by
  simpa only [one_mul] using dominates Z k w d n r ε (scale_pos _ _ _ _ _)
    (b := Fintype.card S) (by unfold radix; omega)

theorem compiled_volume (hs : s ≤ volume k n * scale k w d n ε) (r : ℕ) :
    s * Z.code.slots ^ r ≤ volume k n * multiplier Z k w d n r ε := by
  have hh := Nat.mul_le_mul_right (Z.code.slots ^ r) hs
  rw [Nat.mul_assoc] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (dominates Z _ _ _ _ _ _ le_rfl (by unfold radix; omega)))

variable [Nonempty A] {L : Implementation (symbols G W.blank) (alphabet W).clocked s}

theorem compiled_bank (hs : L.Fits (duration k w d n ε) w)
    (A : Ports) [Nonempty A] (J : Type) (r : ℕ) :
    (L.expand (first G J W.blank A)).ticks * Z.code.period ^ r ≤
      multiplier Z k w d n r ε := by
  rw [hs.ticks_expand, first_tick, Nat.one_mul]
  exact dominates Z _ _ _ _ _ _ (Entrance.period_scale _ _ _ _) (by unfold radix; omega)

theorem compiled_ticks (hs : L.Fits (duration k w d n ε) w) (r : ℕ) (u : Net G J A B) :
    (L.expand (program W.blank u)).ticks * (Z.code.period + Z.code.reader.body.ticks) ^ r ≤
      (1 + (1 + u.ticks)) * multiplier Z k w d n r ε := by
  rw [hs.ticks_expand, program_ticks, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (dominates Z _ _ _ _ _ _
    (Entrance.period_scale _ _ _ _) (by unfold radix; omega))

theorem compiled_space (hs : L.Fits (duration k w d n ε) w) (r : ℕ) (u : Net G J A B) :
    (L.expand (program W.blank u)).space * max Z.code.width Z.code.reader.body.space ^ r ≤
      u.space * Fintype.card Q * multiplier Z k w d n r ε := by
  have hh := (hs.space_expand _).trans (Nat.mul_le_mul_right _ (program_space W.blank u))
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (dominates Z _ _ _ _ _ _
    (Entrance.width_scale _ _ _ _) (by unfold radix; omega))

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
