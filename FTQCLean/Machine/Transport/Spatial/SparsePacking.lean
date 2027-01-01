/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.ShiftPacking
import FTQCLean.Codes.Quantum.ExtractionLimits.ColorPieces

/-!
# A cut-rank converse for bounded-weight stabilizer codes

The number of interiors in the tiling no longer incurs a cost. Sampling one bit
per tile produces one separated cut. Every bounded-weight check touches a bounded
number of bits. Only one bounded-weight presentation of the stabilizer is needed.
-/

open Finset LocalCode

namespace AtomArray.Transport

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {pos : ι → Point}
  {C : StabCode ι} {M : B → Pauli ι} {w d R : ℕ}

/-- **Syndrome shift bound for sparse checks.** A shared rank at least of order
`k/D` is necessary at gaps of squared width below a small constant times `kd/n`. -/
theorem sparse_packing (hinj : Function.Injective pos) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hr : ∀ U V, Disjoint U V → IsSeparated (spacing pos) (w + 1) U V →
      shiftRank C M U V ≤ R) :
    d * C.numLogical ≤ d * C.checkWeightBound * R + 2 * w ^ 2 * Fintype.card ι := by
  obtain ⟨p, hp, hw, hdp, h₂⟩ := exists_shift_pitch hd' w
  have hb (s : ℕ × ℕ) :
      1 * C.logicalDim (trim pos p w s) ≤ C.checkWeightBound * R +
        0 * (trim pos p w s).card := by
    simpa only [one_mul, zero_mul, add_zero] using
      hM.logicalDim_pieces_weight (spacing_comm pos) hd (pieces_trim hinj hp hw hdp s) hr
  have h := paired_dimension hp hw hb
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  nlinarith only [Nat.mul_le_mul_left d h, Nat.mul_le_mul_right (2 * Fintype.card ι) h₂]

/-- Combine the distance and check-weight arguments. The physical device may
return different, even redundant, generators of the same stabilizer. -/
theorem intrinsic_packing (hinj : Function.Injective pos) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hr : ∀ U V, Disjoint U V → IsSeparated (spacing pos) (w + 1) U V →
      shiftRank C M U V ≤ R) :
    d * C.numLogical ≤ min (2 * Fintype.card ι) (d * C.checkWeightBound) * R +
      2 * w ^ 2 * Fintype.card ι := by
  rcases le_total (2 * Fintype.card ι) (d * C.checkWeightBound) with h | h
  · rw [min_eq_left h]
    exact (shift_packing hinj hM hd hd' hr).trans_eq (by ring)
  rw [min_eq_right h]
  exact sparse_packing hinj hM hd hd' hr

end AtomArray.Transport
