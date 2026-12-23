/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Tally
import FTQCLean.FT.AharonovBenOr.Network.Read.Majority

/-!
# The external symbols are distinct from the gate slots at every depth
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

variable [DecidableEq J] [Fintype J]

def gates (e : A ↪ J) : Finset J := (univ.map e)ᶜ

theorem gates_iff (e : A ↪ J) (i : J) : i ∈ gates e ↔ ∀ j, e j ≠ i := by
  simp [gates]

theorem gates_le {e : A ↪ J} {U : Finset J} (h : ∀ i, e i ∉ U) : U ⊆ gates e :=
  fun _ hi => (gates_iff _ _).mpr fun j he => h j (he.symm ▸ hi)

theorem whole (e : A ↪ J) (z : J → Bool) :
    paid z univ = paid z (gates e) + ∑ i, (z (e i)).toNat := by
  rw [← paid_injection]
  exact (sum_compl_add_sum _ _).symm

theorem mass_eq (e : A ↪ J) (F : Finset J) :
    mass (gates e) F = 2 * paid (bits F) (gates e) + ∑ i, (bits F (e i)).toNat := by
  rw [split_mass, whole e]
  omega

omit [DecidableEq J] [Fintype J] in
theorem lower_sum (e : A ↪ J) (R : Reader G S m) (a : Record J m) :
    (∑ i, (a (R.below e i)).toNat) = ∑ j, (R.damaged (slot a (e j))).card := by
  change (∑ i : A × S, (a (e i.1, R.last i.2)).toNat) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp [Reader.damaged, slot, Bool.toNat]
  rfl

theorem whole_strikes (e : A ↪ J) (a : Record J m) :
    paid a univ = strikes a (gates e) + ∑ i, tally (slot a (e i)) := by
  rw [← strikes_injection, strikes_rows, strikes_rows, ← split_paid]
  · rw [← union_product, gates, union_comm, union_compl, univ_product_univ]
  exact disjoint_product.mpr (.inl disjoint_compl_left)

theorem mass_below (e : A ↪ J) (R : Reader G S m) (F : Finset (J × Fin m)) :
    mass (gates (R.below e)) F + (∑ i, (R.damaged (slot (bits F) (e i))).card) =
      2 * strikes (bits F) (gates e) + 2 * ∑ i, tally (slot (bits F) (e i)) := by
  have hh := whole (R.below e) (bits F)
  rw [lower_sum, whole_strikes e] at hh
  rw [split_mass, whole_strikes e]
  omega

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
