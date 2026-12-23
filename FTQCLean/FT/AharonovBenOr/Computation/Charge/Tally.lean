/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Push

/-!
# The relation between the weighted set and the actual row counts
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

variable [DecidableEq J]

theorem paid_bits (F T : Finset J) : paid (bits F) T = (F ∩ T).card := by
  rw [paid, inter_comm]
  simp [bits, Bool.toNat]

theorem split_mass [Fintype J] (H F : Finset J) :
    mass H F = paid (bits F) univ + paid (bits F) H := by
  simp [mass, paid_bits]

theorem split_paid (z : J → Bool) {L M : Finset J} (hd : Disjoint L M) :
    paid z (L ∪ M) = paid z L + paid z M :=
  sum_union hd

omit [DecidableEq J] in
theorem paid_mono (z : J → Bool) {L M : Finset J} (h : L ⊆ M) : paid z L ≤ paid z M :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq J] in
theorem strikes_rows (a : Record J m) (T : Finset J) :
    strikes a T = paid a (T ×ˢ univ) := by
  rw [strikes, paid, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [tally_eq_filter_card]
  simp [Bool.toNat, slot]
  rfl

omit [DecidableEq J] in
theorem paid_injection (z : J → Bool) (e : A ↪ J) :
    paid z (univ.map e) = ∑ i, (z (e i)).toNat :=
  sum_map _ e _

omit [DecidableEq J] in
theorem strikes_injection (a : Record J m) (e : A ↪ J) :
    strikes a (univ.map e) = ∑ i, tally (slot a (e i)) :=
  sum_map _ e _

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
