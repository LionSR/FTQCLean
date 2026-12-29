/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.ShiftPacking
import FTQCLean.Codes.Quantum.CutColors

/-!
# A cut-rank converse for bounded-weight stabilizer codes

The number of interiors in the tiling no longer incurs a cost. Sampling one bit
per tile produces one separated cut. Every bounded-weight check touches a bounded
number of bits. Only one bounded-weight presentation of the stabilizer is needed.
-/

open Finset LocalCode

namespace AtomArray.Transport

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {pos : ι → Point}
  {C : StabCode ι} {M : B → Pauli ι} {w p d D R : ℕ}

/-- A tiling of individually correctable interiors. The estimate is independent
of the number of tiles and of the number of checks touching each site. -/
theorem logicalDim_trim (hM : C.IsGeneratedBy M) (hD : 0 < D)
    (hwt : ∀ j, (M j).weight ≤ D) (hp : 0 < p) (hw : w ≤ p)
    (hc : ∀ z, C.CorrectsErasure (sites pos (square z (p - w))))
    (hr : ∀ U V, Disjoint U V → IsSeparated (spacing pos) (w + 1) U V →
      shiftRank C M U V ≤ R) (s : ℕ × ℕ) :
    C.logicalDim (trim pos p w s) ≤ D * R := by
  let c : ι → occupied pos p s := fun i =>
    ⟨tile p s (pos i), mem_image_of_mem _ (mem_univ i)⟩
  have he (i) (hi : i ∈ trim pos p w s) :
      i ∈ sites pos (square (corner p s (c i).val) (p - w)) :=
    mem_sites.mpr ((mem_trimmed_square hp _ _ _ _).mpr ⟨rfl, (mem_trim.mp hi).symm⟩)
  refine hM.logicalDim_colors hD hwt c ?_ ?_
  · intro t
    have h : (trim pos p w s).filter (fun i => c i = t) =
        sites pos (square (corner p s t.val) (p - w)) := by
      ext i
      rw [mem_filter, mem_sites, mem_trimmed_square hp, mem_trim, Subtype.ext_iff]
      exact ⟨fun ⟨h, h'⟩ => ⟨h', h.symm.trans h'⟩,
        fun ⟨h, h'⟩ => ⟨h.trans h'.symm, h⟩⟩
    rw [h]
    exact hc _
  · intro x
    apply hr _ _ disjoint_sdiff
    intro i hi j hj
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
    have hn : (c i).val ≠ (c j).val := by
      intro h
      exact hj' (mem_filter.mpr ⟨hj, by rw [← Subtype.ext h]; exact hi'⟩)
    exact interiors_separated pos hp hw s hn i (he i hi) j (he j hj)

/-- **Syndrome shift bound for sparse checks.** A shared rank at least of order
`k/D` is necessary at gaps of squared width below a small constant times `kd/n`. -/
theorem sparse_packing (hinj : Function.Injective pos) (hM : C.IsGeneratedBy M)
    (hD : 0 < D) (hwt : ∀ j, (M j).weight ≤ D) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hr : ∀ U V, Disjoint U V → IsSeparated (spacing pos) (w + 1) U V →
      shiftRank C M U V ≤ R) :
    d * C.numLogical ≤ d * D * R + 2 * w ^ 2 * Fintype.card ι := by
  obtain ⟨p, hp, hw, hdp, h₂⟩ := exists_shift_pitch hd' w
  have hc (z) : C.CorrectsErasure (sites pos (square z (p - w))) := by
    apply StabCode.correctsErasure_of_card_lt hd
    exact (card_sites_le hinj _).trans_lt (by rw [card_square]; exact hdp)
  have hb (s : ℕ × ℕ) :
      1 * C.logicalDim (trim pos p w s) ≤ D * R + 0 * (trim pos p w s).card := by
    simpa only [one_mul, zero_mul, add_zero] using logicalDim_trim hM hD hwt hp hw hc hr s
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
  obtain ⟨hD, _, G, hG, hw⟩ := C.checkWeightBound_spec
  refine sparse_packing hinj hG hD hw hd hd' (fun U V h₁ h₂ => ?_)
  rw [hG.shiftRank_eq hM]
  exact hr U V h₁ h₂

end AtomArray.Transport
