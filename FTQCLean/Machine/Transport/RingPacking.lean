/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.RingTiling
import FTQCLean.Machine.Transport.SparsePacking

/-!
# Logical dimension at the collar scale

Count all odd rings together and all even rings together. The interior is separated
from the outside by the outermost even rings. A single union estimate then bounds
the logical dimension in terms of shared shift rank, independently of the number
of rings. Squares can now have side proportional to distance divided by gap.
-/

open Finset LocalCode

namespace AtomArray.Transport

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {pos : ι → Point}
  {C : StabCode ι} {M : B → Pauli ι} {w p d R : ℕ} {A U : Finset ι}

/-- Split the region into two families of isolated small pieces. Only the first
family has to be separated from the outside of the region. -/
theorem two_families (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 0 < d)
    (hu : U ⊆ A) (h₁ : Pieces (spacing pos) (w + 1) d U)
    (h₂ : Pieces (spacing pos) (w + 1) d (A \ U))
    (he : IsSeparated (spacing pos) (w + 1) U Aᶜ)
    (hr : ∀ X Y, Disjoint X Y → IsSeparated (spacing pos) (w + 1) X Y →
      shiftRank C M X Y ≤ R) :
    d * C.logicalDim A ≤
      min (2 * A.card + d) (d * (2 * C.checkWeightBound + 1)) * R := by
  have hc := (hM.logicalDim_collar hu).trans
    (Nat.add_le_add_left (hr _ _ (disjoint_compl_right.mono_left hu) he) _)
  rw [← min_mul_mul_right]
  refine le_min ?_ ?_
  · have hl := hM.logicalDim_pieces hd hd' h₁ hr
    have ht := hM.logicalDim_pieces hd hd' h₂ hr
    nlinarith only [hl, ht, Nat.mul_le_mul_left d hc,
      congrArg (fun n => 2 * n * R) (card_sdiff_add_card_eq_card hu)]
  · have hl := hM.logicalDim_pieces_weight (spacing_comm pos) hd h₁ hr
    have ht := hM.logicalDim_pieces_weight (spacing_comm pos) hd h₂ hr
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith only [hl, ht, hc])

/-- **One collar estimate for every ring.** The contribution per shared shift is
bounded by both the number of groups of size `d/2` and twice the check weight plus one. -/
theorem ring_dimension (hinj : Function.Injective pos) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hp : 0 < p) (hwp : w ≤ p)
    (hdw : 4 * w ^ 2 < d) (hL : 4 * w * (p - w - w) < d) (h0 : w = 0 → p ^ 2 < d)
    (hr : ∀ X Y, Disjoint X Y → IsSeparated (spacing pos) (w + 1) X Y →
      shiftRank C M X Y ≤ R) (s : ℕ × ℕ) :
    d * C.logicalDim (trim pos p w s) ≤
      min (2 * Fintype.card ι + d) (d * (2 * C.checkWeightBound + 1)) * R := by
  have hd' : 0 < d := by omega
  refine le_trans ?_ (Nat.mul_le_mul_right R (min_le_min
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_univ (trim pos p w s))) _) le_rfl))
  by_cases hw : w = 0
  · apply two_families hM hd hd' (empty_subset _) _ _ _ hr
    · exact fun i hi => (notMem_empty i hi).elim
    · rw [sdiff_empty]
      exact pieces_trim hinj hp hwp (by rw [hw, Nat.sub_zero]; exact h0 hw) s
    · simp [IsSeparated]
  have hu : oddRings pos p w s ⊆ trim pos p w s := filter_subset _ _
  refine two_families hM hd hd' hu ?_ ?_ (oddRings_separated pos hp (by omega) s) hr
  · exact level_pieces hinj hp (by omega) hwp hdw hL hu (b := 1)
      (fun _ hi => (mem_filter.mp hi).2)
  · refine level_pieces hinj hp (by omega) hwp hdw hL (s := s) sdiff_subset
      (b := 0) ?_
    intro i hi
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    have : level p w s (pos i) % 2 ≠ 1 := fun h => hn (mem_filter.mpr ⟨hi, h⟩)
    omega

end AtomArray.Transport
