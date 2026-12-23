/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Address

/-!
# Unused rows never become logical events
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

variable [DecidableEq J] {z : J → Rule J m w} {U : Finset J}

def confine (U : Finset J) (z : J → Rule J m w) (i : J) :=
  if i ∈ U then z i else Rule.zero

theorem confine_on {i : J} (hi : i ∈ U) : confine U z i = z i := ite_eq_left hi

variable [Fintype J]

theorem paid_confine (U : Finset J) (z : J → Rule J m w) (a : Record J m) :
    paid (flags (confine U z) a) univ = paid (flags z a) U := by
  rw [paid, ← sum_subset (subset_univ U)]
  · exact sum_congr rfl fun i hi => by rw [flags, confine_on hi]; rfl
  intro i _ hi
  simp [confine, flags, hi, Rule.zero]

theorem mass_univ (F : Finset J) : mass univ F = 2 * paid (bits F) univ := by
  rw [split_mass, two_mul]

theorem gain_internal (h : ∀ a, 2 * paid (flags z a) U ≤ strikes a U) :
    Gain (confine U z) univ univ := by
  intro F
  rw [mass_univ, mass_univ, selected, paid_confine]
  have hh := (h (bits F)).trans (strikes_mono (bits F) (subset_univ U))
  rw [strikes_rows, univ_product_univ] at hh
  omega

variable {P : Book G S m} {c : Code Q S} {u : Net G J A B}

theorem Trace.gain (t : Trace P c ℓ w u (fun _ => Rule.zero)) :
    Gain (confine u.events.toFinset t.marks) univ univ :=
  gain_internal fun a => (Nat.le_add_right _ _).trans (t.calm a)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
