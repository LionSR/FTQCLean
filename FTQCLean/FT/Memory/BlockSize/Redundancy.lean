/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Cost
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Quantum.Code.HammingBound.Every
import FTQCLean.Stabilizer.Bounds.Counting
import FTQCLean.Quantum.Code.Qudit.VolumeEstimate

/-!
# How much redundancy does a reliable memory require?

New consequences of the complementary-pattern converse. Every decoder,
including one that postprocesses all syndrome histories jointly, must
respect the Singleton, Rains and Hamming bounds at the radius forced by
the failure budget. For redundancy fraction at most `2⁻ʷ`, feeding the
packing bound back into itself recovers both `w` and `log₂ w` in the
check count per correctable error. Degenerate codes are included.
-/

open Finset Real

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε : ℝ}
  {block : J → B} {t w : ℕ}

private theorem two_le_finrank (hk : 1 ≤ S.numLogical) : 2 ≤ Module.finrank ℂ S.codeSpace := by
  rw [S.finrank_codeSpace]
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk

omit [DecidableEq ι] in
/-- Singleton, Rains and the full binary quantum Hamming bound,
normalized by the redundancy. -/
theorem redundancy_of_distance (hk : 1 ≤ S.numLogical) (hd : S.DistGE (2 * t + 1)) :
    4 * t ≤ S.rank ∧ 6 * t ≤ Fintype.card ι + 1 ∧
      QCode.volume t (Fintype.card ι) ≤ 2 ^ S.rank := by
  classical
  have hr := S.rank_add_numLogical
  have hc := distGE_codeSpace_iff.mpr hd
  refine ⟨by have := singleton_bound hk hd; omega, ?_, ?_⟩
  · by_cases ht : 1 ≤ t
    · have := S.codeSpace.six_mul_sub_one_le_card_of_distGE t ht (two_le_finrank hk) hc
      omega
    omega
  · have h := S.codeSpace.hamming_bound_qubit _ (two_le_finrank hk) hc
    rw [S.finrank_codeSpace, show (2*t+1-1)/2 = t by omega, show 2 ^ Fintype.card ι =
      2 ^ S.numLogical * 2 ^ S.rank by rw [← pow_add, add_comm, hr]] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)

/-- No separate distance requirement is imposed on the memory. -/
theorem Reliable.redundancy [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hk : 1 ≤ S.numLogical)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2) (ht : 2 * ε < Fintype.card J * p ^ t) :
    4 * t ≤ S.rank ∧ 6 * t ≤ Fintype.card ι + 1 ∧
      QCode.volume t (Fintype.card ι) ≤ 2 ^ S.rank :=
  redundancy_of_distance hk (hr.distance hM hp hp' he ht)

omit [DecidableEq ι] in
/-- One step of the packing estimate in integer arithmetic. -/
theorem packing_step (hk : 1 ≤ S.numLogical) (hd : S.DistGE (2 * t + 1))
    {a : ℕ} (ha : t * 2 ^ a ≤ 3 * Fintype.card ι) : t * a ≤ S.rank := by
  obtain ⟨hr,_,hp⟩ := redundancy_of_distance hk hd
  have := S.rank_add_numLogical
  by_cases ht : 1 ≤ t
  · have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have h₁ : (2 : ℝ) ^ a ≤ 3 * (Fintype.card ι / (t : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ ht', mul_comm]
      exact_mod_cast ha
    have h₂ := QCode.quditVolume_lower 2 ht (by omega : t ≤ Fintype.card ι)
    norm_num only [Nat.reducePow, Nat.reduceSub, Nat.cast_ofNat] at h₂
    have h₃ := (pow_le_pow_left₀ (by positivity) h₁ t).trans h₂
    rw [← pow_mul] at h₃
    rw [mul_comm, ← Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    apply le_trans _ hp
    exact_mod_cast h₃
  simp [show t = 0 by omega]

/-- Leading number of parity checks per error when the check fraction
is at most `2⁻ʷ`. The two terms reappear in the construction. -/
def price (w : ℕ) : ℕ := w + Nat.clog 2 w

omit [DecidableEq ι] in
/-- Feeding the first estimate back into the volume bound avoids
losing a `log log` term as the rate approaches one. -/
theorem high_rate (hk : 1 ≤ S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hw : S.rank * 2 ^ w ≤ Fintype.card ι) :
    t * max 4 (price w) ≤ S.rank := by
  have h := (redundancy_of_distance hk hd).1
  rw [mul_max_of_nonneg _ _ (Nat.zero_le t), max_le_iff, mul_comm t 4]
  refine ⟨h, ?_⟩
  have h₁ := packing_step hk hd
    ((Nat.mul_le_mul_right (2 ^ w) (show t ≤ S.rank by omega)).trans (by omega :
      S.rank * 2 ^ w ≤ 3 * Fintype.card ι))
  by_cases hz : Nat.clog 2 w = 0
  · simpa [price,hz] using h₁
  have hc : 2 ^ Nat.clog 2 w ≤ w * 2 := by
    have hu := Nat.pow_lt_of_lt_clog (by omega : Nat.clog 2 w - 1 < Nat.clog 2 w)
    simpa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ Nat.clog 2 w)] using
      Nat.mul_le_mul_right 2 hu.le
  apply packing_step hk hd
  calc
    _ = t * 2 ^ Nat.clog 2 w * 2 ^ w := by rw [price,add_comm,pow_add,mul_assoc]
    _ ≤ t * (w * 2) * 2 ^ w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _ = t * w * 2 ^ w * 2 := by ring
    _ ≤ S.rank * 2 ^ w * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
    _ ≤ _ := by omega

/-- A reliability floor expressed solely in terms of the check budget,
the rate requirement and the number of block-rounds. Set `w = 0` for
the universal Singleton version. -/
theorem Reliable.floor [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hk : 1 ≤ S.numLogical)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2)
    (hw : S.rank * 2 ^ w ≤ Fintype.card ι) :
    Fintype.card J * p ^ (S.rank / max 4 (price w) + 1) ≤ 2 * ε := by
  by_contra! h
  have hu := high_rate hk (hr.distance hM hp hp' he h) hw
  have hf := (Nat.le_div_iff_mul_le (by omega : 0 < max 4 (price w))).mpr hu
  omega

/-- The check surcharge grows linearly in the logarithm of run length
divided by error budget. This includes the high-rate penalty. -/
theorem Reliable.log_cost [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hk : 1 ≤ S.numLogical)
    (hp : 0 < p) (hp' : p < 1) (he₀ : 0 < ε) (he : ε < 1 / 2)
    (hw : S.rank * 2 ^ w ≤ Fintype.card ι) :
    (max 4 (price w) : ℕ) * (log (Fintype.card J / (2 * ε)) / (-log p) - 1) ≤
      (S.rank : ℝ) := by
  let a := max 4 (price w)
  have ha : (0 : ℝ) < a := by exact_mod_cast (by unfold a; omega : 0 < a)
  have hj : (0 : ℝ) < Fintype.card J := by positivity
  have hl := Real.log_le_log (by positivity) (hr.floor hM hk hp.le hp'.le he hw)
  rw [log_mul hj.ne' (by positivity), log_pow, Nat.cast_add, Nat.cast_one] at hl
  have hu : log (Fintype.card J / (2 * ε)) / (-log p) - 1 ≤ (↑(S.rank / a) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (neg_pos.mpr (log_neg hp hp')),
      log_div hj.ne' (by positivity)]
    change log (Fintype.card J : ℝ) + ((↑(S.rank / a) : ℝ) + 1) * log p ≤ _ at hl
    linarith
  refine (mul_le_mul_of_nonneg_left hu ha.le).trans ?_
  exact_mod_cast Nat.mul_div_le S.rank a

end StabCode.Memory
