/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Mixture

/-!
# The unmeasured rows are a prefix of the measured schedule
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

variable {c : Code Q S} {v : Script H S S} {P : Book G S m}
    {u : Net G J A B} [DecidableEq J] [Fintype J] {η : ℝ}

def Initial (x y : Rows G J A B) : Prop :=
  x = y ∨ ∃ z : Rows G J B B, x.append z = y

omit [DecidableEq J] [Fintype J] in
theorem Initial.bound {x y : Rows G J A B} (h : Initial x y) :
    x.net.events.length ≤ y.net.events.length ∧ x.net.ticks ≤ y.net.ticks ∧
      x.net.space ≤ y.net.space := by
  rcases h with rfl | ⟨z, rfl⟩
  · exact ⟨le_rfl, le_rfl, le_rfl⟩
  have hh := x.append_spec z
  have hs : (x.append z).net.space = max x.net.space z.net.space := by
    clear hh
    induction x with
    | last => rfl
    | cons t _ a ih => simp only [Rows.append, Rows.net, Net.space, ih, max_assoc]
  rw [← hh.events.length_eq, ← hh.ticks, hs, Net.events, Net.ticks, List.length_append]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, le_max_left _ _⟩

omit [DecidableEq J] [Fintype J] in
theorem first_periods (T : Terminal G J B) (u : Net G J A B) (ht : (T.finish u).Timed) :
    ∃ h : u.Timed, Initial (u.timeline h) (T.timeline u ht) := by
  rcases T with ⟨_ | t, e⟩
  · exact ⟨ht, .inl rfl⟩
  exact ⟨ht.1, .inr ⟨t.timeline ht.2, rfl⟩⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
