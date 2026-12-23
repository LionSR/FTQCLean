/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.RecoverySpread

/-!
# Serial correction with a shared physical occurrence count

The argument r adds r passes after the first one. The input sector
only needs room for its existing errors and the new occurrences.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def passes (u : Script G S S) : ℕ → Script G S S
  | 0 => u
  | r + 1 => (passes u r).thenDo u

variable {c : Code Q S} {u : Script G S S}

theorem passes_timed (hu : u.Timed) (r : ℕ) : (passes u r).Timed := by
  induction r with
  | zero => exact hu
  | succ _ ih => exact ⟨ih, hu⟩

theorem passes_time (u : Script G S S) (r : ℕ) : (passes u r).ticks = (r + 1) * u.ticks := by
  induction r with
  | zero => rw [passes, Nat.zero_add, one_mul]
  | succ r ih => rw [passes, Net.ticks, ih, Nat.succ_mul (r + 1) u.ticks]

theorem passes_size (u : Script G S S) (r : ℕ) :
    (passes u r).events.length = (r + 1) * u.events.length := by
  induction r with
  | zero => rw [passes, Nat.zero_add, one_mul]
  | succ r ih =>
    rw [passes, Net.events, List.length_append, ih, Nat.succ_mul (r + 1) u.events.length]

theorem passes_space (u : Script G S S) (r : ℕ) : (passes u r).space = u.space := by
  induction r with
  | zero => rfl
  | succ r ih => rw [passes, Net.space, ih, max_self]

variable {W : Target.SetUp Q}

theorem Definition20.contained [Nonempty Q] (h : Definition20 G W S q 1) (r : ℕ)
    (hb : k + n ≤ q) {M : Act Q S S} (hm : Branch (passes h.recovery r) n M)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    M * T ∈ sector h.code n := by
  induction r generalizing n M with
  | zero => exact h.unit_spread hb hm ht
  | succ r ih =>
    obtain ⟨a, b, L, R, rfl, hl, hr, rfl⟩ := hm
    rw [Matrix.mul_assoc]
    exact sector_mono h.code (show b ≤ a + b by omega)
      (h.unit_spread (by omega) hr (ih (by omega) hl))

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
