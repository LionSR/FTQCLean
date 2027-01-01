/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Hamming.Binary
import FTQCLean.Codes.Quantum.Hamming.InterleavedOptimum
import FTQCLean.Stabilizer.Concatenation.InterleavedSizing

/-!
# Exact distance and storage cost of the Yamasaki–Koashi sequence

New comparison for the particular Hamming sequence `r_i=i+3` in
arXiv:2207.08826v3, Supplement, eq. `rate`. Its distance is exactly
`3^J`. Its block length grows faster than every fixed power of the
Iceberg construction at the same distance requirement. The comparison
counts data qubits and does not compare fault-tolerant gate gadgets.
-/

open Finset Filter ConcatRate CSSCode

namespace BinaryHamming

theorem exact_sectors {r : ℕ} (hr : 3 ≤ r) :
    (css r hr).xDistance = 3 ∧ (css r hr).zDistance = 3 := by
  have h := distance_css hr
  rw [(isSelfDual_css hr).distance_toStabCode] at h
  exact ⟨h, (isSelfDual_css hr).xDistance_eq_zDistance.symm.trans h⟩

/-- Yamasaki–Koashi, Supplement, Theorem `general_rate`, first
statement for the specified Hamming sequence, strengthened to equality. -/
theorem distance_ykCode (J : ℕ) : (ykCode J).toStabCode.distance = ↑(3 ^ J : ℕ) := by
  unfold ykCode
  rw [distance_iterate _ _ (dx := fun _ => 3) (dz := fun _ => 3)
    (fun _ => (exact_sectors _).1) (fun _ => (exact_sectors _).2)]
  simp

theorem yk_depth (J D : ℕ) : (ykCode J).toStabCode.DistGE D ↔ Nat.clog 3 D ≤ J :=
  depth_iff (by decide) (distance_ykCode J) D

/-- The first level already uses seven qubits per logical qubit. -/
theorem yk_rate_upper (J : ℕ) :
    7 * (ykCode (J + 1)).toStabCode.numLogical ≤ Fintype.card (YKQubit (J + 1)) := by
  rw [card_ykCode, numLogical_ykCode]
  induction J with
  | zero => decide
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ (fun l => hammingN (l + 1 + 2)), ← mul_assoc]
    exact Nat.mul_le_mul ih (hammingK_lt_hammingN (r := J + 1 + 1 + 2) (by omega)).le

theorem yk_length_lower (J : ℕ) :
    2 ^ (∑ i ∈ range J, (i + 2)) ≤ Fintype.card (YKQubit J) := by
  rw [card_ykCode, ← prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  unfold hammingN
  rw [show i + 1 + 2 = i + 2 + 1 by omega, pow_succ 2 (i + 2)]
  have h : 0 < 2 ^ (i + 2) := by positivity
  omega

private theorem sum_lower (J : ℕ) : J * J ≤ 2 * ∑ i ∈ range J, (i + 2) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ]; nlinarith

private theorem exponent_gap (c p : ℕ) :
    ∀ᶠ J : ℕ in atTop, 4 * p * (Nat.clog 2 (4 * c) + Nat.clog 2 (J + 1)) < J := by
  have h := (Length.clog_succ_sublinear.const_mul
    (4 * (p : ℝ) * (Nat.clog 2 (4 * c) + 1)))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 0] with J hj hJ
  change _ * (_ / (J : ℝ)) < 1 at hj
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hj
  have h' : 4 * p * (Nat.clog 2 (4 * c) + 1) * (Nat.clog 2 (J + 1) + 1) < J := by
    exact_mod_cast hj
  nlinarith [Nat.zero_le (4 * p * Nat.clog 2 (4 * c) * Nat.clog 2 (J + 1))]

/-- At the least Hamming depth for target distance `D`, even a fixed
power of the new sufficient width eventually fits below the old width.
The construction at that width has rate at least `1-1/c` for `c ≥ 2`. -/
theorem width_separation (c p : ℕ) :
    ∀ᶠ D : ℕ in atTop, Length.size c (Nat.clog 2 D) ^ p <
      Fintype.card (YKQubit (Nat.clog 3 D)) := by
  have ht : Tendsto (fun D => Nat.clog 3 D) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventually_ge_atTop (3 ^ u)] with D hD
    simpa [Nat.clog_pow _ _ (by decide : 1 < 3)] using Nat.clog_mono_right 3 hD
  filter_upwards [ht.eventually (exponent_gap c p), eventually_ge_atTop 2] with D h hD
  let J := Nat.clog 3 D
  let L := Nat.clog 2 D
  let z := Nat.clog 2 (4 * c) + Nat.clog 2 (J + 1)
  have hJ : 0 < J := Nat.clog_pos (by decide) hD
  have hl : L ≤ 2 * J := by
    rw [show L = Nat.clog 2 D from rfl, Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_mul]
    exact (Nat.le_pow_clog (by decide : 1 < 3) D).trans (Nat.pow_le_pow_left (by decide) _)
  have hb : 2 * c * L ≤ 2 ^ z := by
    unfold z
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _)
      (Nat.le_pow_clog (by decide) _))
    nlinarith
  have he : z * (L * p) < ∑ i ∈ range J, (i + 2) := by
    change 4 * p * z < J at h
    have h1 := Nat.mul_lt_mul_of_pos_right h hJ
    have h2 := Nat.mul_le_mul_left (2 * p * z) hl
    nlinarith [sum_lower J]
  refine lt_of_lt_of_le ?_ (yk_length_lower J)
  change ((2 * c * L) ^ L) ^ p < _
  rw [← pow_mul]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hb _)
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) he

end BinaryHamming
