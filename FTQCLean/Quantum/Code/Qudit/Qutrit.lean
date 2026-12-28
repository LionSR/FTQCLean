/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritCore
import FTQCLean.Quantum.Code.Qudit.QutritVolume

/-!
# The quantum Hamming bound for every qutrit code

Zhang–Chen (arXiv:2606.22538v2, qutrit case, eq. (8)). The short and
long ranges are in `QutritShort` and `QutritLong`. In the formerly
missing middle range we use the strengthened volume estimate, then
the quadratic filter via `QuditBridge.Middle.core`. There is no bound
on the radius and no purity or additivity hypothesis.
-/

namespace QCode

open Module QuditBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod 3))

private theorem three_of_volume (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod 3) Q (2 * t + 1))
    (hv : QuditChain.vol 8 t (Fintype.card ι) ≤ 81 ^ t) :
    finrank ℂ Q * quditVolume 3 t (Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  have hS := singleton_bound hK (δ := 2 * t) hd
  rw [ZMod.card] at hS
  have he : (quditVolume 3 t (Fintype.card ι) : ℚ) = QuditChain.vol 8 t (Fintype.card ι) := by
    simp only [quditVolume,QuditChain.vol]; push_cast; rfl
  rw [← he] at hv
  have hV : quditVolume 3 t (Fintype.card ι) ≤ 81 ^ t := by exact_mod_cast hv
  refine (Nat.mul_le_mul_left _ hV).trans ?_
  rw [show 2 * (2 * t) = 4 * t by ring, pow_mul] at hS
  exact hS

/-- **Middle range for qutrits** (Zhang–Chen, arXiv:2606.22538v2,
eq. (8)). This fills the interval between the short and long bounds. -/
theorem quditHammingBound_three_middle (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod 3) Q (2 * t + 1))
    (hl : 72 * t < 17 * Fintype.card ι) (hu : 84 * (Fintype.card ι - 1) < 373 * t) :
    finrank ℂ Q * quditVolume 3 t (Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  by_cases ht : 48 ≤ t
  · by_cases hm : 17 * Fintype.card ι ≤ 72 * t + 68
    · exact Q.three_of_volume t hK hd (QuditShort.vol_four _ _ ht hl.le hm)
    · have h : Middle t (Fintype.card ι) := ⟨ht,by omega,by omega⟩
      exact Q.quditHammingBound_three_of_core t (by omega) hK hd h.filter_range h.core
  · exact Q.three_of_volume t hK hd (QuditShort.vol_small _ _ (by omega) (by omega)
      (by omega) (by omega))

/-- **The quantum Hamming bound for every qutrit code** (Zhang–Chen,
arXiv:2606.22538v2, eq. (8)). For any length and any radius, a distance
of at least `2t + 1` and `K ≥ 2` imply `K ∑_{i≤t} 8ⁱ C(n,i) ≤ 3ⁿ`.
This includes degenerate and nonadditive codes. -/
theorem quditHammingBound_three (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod 3) Q (2 * t + 1)) :
    finrank ℂ Q * quditVolume 3 t (Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  rcases le_or_gt (17 * Fintype.card ι) (72 * t) with h | h
  · exact Q.quditHammingBound_three_short t hK hd h
  rcases le_or_gt (373 * t) (84 * (Fintype.card ι - 1)) with h' | h'
  · exact Q.quditHammingBound_three_long t hK hd h'
  · exact Q.quditHammingBound_three_middle t hK hd h h'

/-- **Qutrit quantum Hamming bound at arbitrary distance** (Zhang–Chen,
arXiv:2606.22538v2, eq. (8)), with radius `⌊(δ−1)/2⌋`. -/
theorem quditHammingBound_three' (δ : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod 3) Q δ) :
    finrank ℂ Q * quditVolume 3 ((δ - 1) / 2) (Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos ((δ - 1) / 2) with h0 | ht
  · rw [h0]
    have h := Submodule.finrank_le Q
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card] at h
    simpa [quditVolume] using h
  · exact Q.quditHammingBound_three _ hK (hd.mono (by omega))

end QCode
