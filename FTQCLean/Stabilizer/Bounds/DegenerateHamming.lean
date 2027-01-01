/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.LocalHamming
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Quantum.Code.Preparation.PuncturedVolume
import FTQCLean.Quantum.Code.Rains.Final

/-!
# The degenerate stabilizer Hamming bound at every length

Nemec and Tansuwannont, *A Hamming-Like Bound for Degenerate
Stabilizer Codes* (arXiv:2306.00048), Corollary 1, eq. (18), prove
the inequality for sufficiently large `n` and ask in the conclusion
about all lengths for `t > 1`. Here it holds for every `n,t`.

* Delete the support of one low-weight check when `n ≥ 8t − 1`.
  The remaining checks need not commute. The arbitrary check-space
  Hamming bound is what permits this step.
* For `k > 0`, Rains gives `n ≥ 6t − 1`. The short intervening range
  follows from ordinary packing by comparing volumes for `t ≥ 3`,
  rounding for `t = 2`, and excluding equality at `n = 5, t = 1`.
* The case `k = 0` does not rely on Rains' bound.

The proof does not use the finite list of shadow certificates in
`DegenerateHammingTwo`, which provides an independent check for `t = 2`.
-/

open QCode Finset

namespace StabCode

variable {ι : Type*} [Fintype ι] {t : ℕ} {S : StabCode ι}

/-- Rains (quant-ph/9611001, Theorem 15) for an arbitrary binary
stabilizer with nonzero logical dimension. -/
theorem rains_odd_all (hk : 1 ≤ S.numLogical) (hd : S.DistGE (2 * t + 1)) :
    6 * t ≤ Fintype.card ι + 1 := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · omega
  have hK : 2 ≤ Module.finrank ℂ S.codeSpace := by
    rw [S.finrank_codeSpace]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have := S.codeSpace.six_mul_sub_one_le_card_of_distGE t ht hK (distGE_codeSpace_iff.mpr hd)
  omega

/-- The ordinary Hamming bound in check-rank form, allowing arbitrary
degeneracy (Zhang–Chen, arXiv:2606.15558, Theorem 1). -/
theorem hamming_bound_rank (hk : 1 ≤ S.numLogical) (hd : S.DistGE (2 * t + 1)) :
    volume t (Fintype.card ι) ≤ 2 ^ S.rank :=
  Symp.hamming_bound_binary (rains_odd_all hk hd) (distGE_iff_symp.mp hd)

/-- No low-weight stabilizer can occur at equality for radii one and two.
This also handles the five-qubit endpoint without a classification. -/
theorem not_isDegenerateFor_of_perfect (ht : t ≤ 2)
    (hn : 6 * t ≤ Fintype.card ι + 1) (hd : S.DistGE (2 * t + 1))
    (he : volume t (Fintype.card ι) = 2 ^ S.rank) : ¬ S.IsDegenerateFor t := by
  intro hdeg
  obtain ⟨v, hv, hv0, hw⟩ := exists_small_check hdeg
  have hp : 0 < Symp.weight v := Nat.pos_of_ne_zero (mt Symp.weight_eq_zero.mp hv0)
  have ht1 : 1 ≤ t := by omega
  have hz := (Symp.hamming_and_perfect ht1 hn (distGE_iff_symp.mp hd)).2 he ht v hv hv0
  have hs := (volume_mul_lloydTransform ht1 hn hw).2 ht hp
  obtain ⟨c, hc, -⟩ := exists_lloyd_transform (ι := ι) t _ (Symp.weight_le_card v)
  rw [lloydTransform, hc, hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at hs
  exact (not_lt_of_ge (by positivity)) hs

private theorem short_packing {n r : ℕ} (hlo : 6 * t ≤ n + 1) (hhi : n + 1 < 8 * t)
    (h : volume t n ≤ 2 ^ r) (h5 : t = 1 → n = 5 → volume t n ≠ 2 ^ r) :
    2 * volume t (n - 2 * t) ≤ 2 ^ r := by
  rcases (show t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | ht
  · have hr : 5 ≤ r := by
      by_contra! hr
      have h16 : 2 ^ r ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 4 by omega)
      rcases (show n = 5 ∨ n = 6 by omega) with rfl | rfl
      · have : volume 1 5 = 16 := by decide
        exact h5 rfl rfl (by omega)
      · have : volume 1 6 = 19 := by decide
        omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    exact (Nat.mul_le_mul_left _ (volume_mono 1 (show n - 2 * 1 ≤ 4 by omega))).trans
      (by decide)
  · have hr : 10 ≤ r := by
      by_contra! hr
      have h512 : 2 ^ r ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 9 by omega)
      exact (show 512 < volume 2 11 by decide).not_ge
        ((volume_mono 2 (by omega : 11 ≤ n)).trans (h.trans h512))
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    exact (Nat.mul_le_mul_left _ (volume_mono 2 (show n - 2 * 2 ≤ 10 by omega))).trans
      (by decide)
  · exact (two_mul_volume_sub_le ht hlo (by omega)).trans h

/-- **All-length degenerate Hamming bound**, in check-rank form.
This removes the length cutoff from Nemec–Tansuwannont, Corollary 1
(arXiv:2306.00048, eq. (18)). No positivity assumption on `k` is needed. -/
theorem degenerate_hamming_rank (hd : S.DistGE (2 * t + 1)) (hdeg : S.IsDegenerateFor t) :
    2 * volume t (Fintype.card ι - 2 * t) ≤ 2 ^ S.rank := by
  rcases le_or_gt (8 * t) (Fintype.card ι + 1) with hn | hn
  · exact degenerate_hamming_of_eight_mul_le hd hdeg hn
  rcases Nat.eq_zero_or_pos S.numLogical with hk | hk
  · obtain ⟨v, _, hv0, _⟩ := exists_small_check hdeg
    have hp : 0 < Symp.weight v := Nat.pos_of_ne_zero (mt Symp.weight_eq_zero.mp hv0)
    have := Symp.weight_le_card v
    rw [show S.rank = Fintype.card ι by have := S.rank_add_numLogical; omega]
    exact two_mul_volume_sub_le_pow (by omega) (by omega) hn
  have hlo := rains_odd_all hk hd
  exact short_packing hlo hn (hamming_bound_rank hk hd) (fun ht _ he =>
    not_isDegenerateFor_of_perfect (by omega) hlo hd he hdeg)

/-- **Nemec–Tansuwannont, Corollary 1 (arXiv:2306.00048), for every
length and radius.** Equation (18), with powers of two in place of
logarithms. Degeneracy means that a nonidentity stabilizer has weight at
most `2t`. The distance is at least `2t+1`. -/
theorem degenerate_hamming (hd : S.DistGE (2 * t + 1)) (hdeg : S.IsDegenerateFor t) :
    2 ^ (S.numLogical + 1) * ∑ i ∈ range (t + 1), 3 ^ i * (Fintype.card ι - 2 * t).choose i ≤
      2 ^ Fintype.card ι := by
  rw [pow_succ, mul_assoc]
  exact (Nat.mul_le_mul_left _ (degenerate_hamming_rank hd hdeg)).trans_eq
    (by rw [← pow_add, add_comm, S.rank_add_numLogical])

end StabCode
