/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Interpolation
import FTQCLean.FT.Surface.FowlerCircuit.OptimalDistance
import FTQCLean.FT.Noise.TailBounds.OperationCount

/-!
# Two-sided power law at every positive distance

New bounds for the physical output of Fowler's reset circuit
(arXiv:1206.0800v2, Fig. 2). In either basis the logical failure
probability at small rates has power `⌈d/2⌉` in `p`, with a linear
factor in the number of rounds until saturation. This includes the
one-qubit patch. The upper bound uses the ordinary blossom decoder.
The lower bound applies to all syndrome decoders.
-/

open ComposableFT MatchingGraph Finset Matrix

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {p h : ℝ}

/-- **All-decoder lower bound.** At fixed `d=m+1`, once the lifetime
grows faster than `p^(-⌈d/2⌉)`, the bound approaches one half. -/
theorem tvDist_power_lower (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (dec : Decoder (problem b m T)) :
    let u := (T + 1 : ℝ) * (4 * p / 3) ^ ((m + 2) / 2)
    u / (1 + 2 * u) ≤ tvDist (memoryLaw p h dec) (pointDistOn (some 0)) := by
  have hv := crossingBound_two_rows (by positivity) (by linarith : 2 * p / 3 ≤ 1 / 2)
    m (T + 1)
  rw [show 4 * p / 3 = 2 * (2 * p / 3) by ring]
  push_cast at hv
  exact hv.trans (tvDist_memoryLaw_ge hp hp1 hh hh1 dec)

theorem IsUnitMatchingDecoder.succeeds_zero {dec : Decoder (problem b m T)}
    (hd : IsUnitMatchingDecoder dec) : ¬ dec.Fails 0 := by
  have hz := hd.2 0 0 rfl
  rw [mulVec_zero,F2.cost,F2.cost] at hz
  simp only [Pi.zero_apply,ite_true,sum_const_zero] at hz
  rw [hd.1.fails_iff,not_ne_iff,mulVec_zero,zero_add]
  ext o
  simp only [mulVec,dotProduct,Pi.zero_apply]
  refine sum_eq_zero fun μ _ => ?_
  by_cases hμ : dec.decode 0 μ = 0
  · rw [hμ,mul_zero]
  rw [(matchingGraph b m T).L_eq]
  cases he : (matchingGraph b m T).lab μ with
  | none => simp
  | some e =>
    have hs := (single_le_sum (f := fun ν => if dec.decode 0 ν = 0 then (0 : ℝ) else
      if ((matchingGraph b m T).lab ν).isSome then 1 else 0)
      (fun _ _ => by split_ifs <;> norm_num) (mem_univ μ)).trans hz
    norm_num [hμ,he] at hs

/-- With just one data qubit, it suffices that all the operations
on that qubit are fault free. -/
theorem unit_tvDist_one (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hhp : h ≤ p) :
    tvDist (memoryLaw p h (blossomDecoder b 0 T)) (pointDistOn (some 0)) ≤
      8 * (T + 1) * p := by
  have hst (n) : strength p h n ≤ p := by
    unfold strength; split <;> first | exact hhp | exact le_rfl
  have hw := (circuit b 0 T).isLocalStochastic_depolWeight (strength_nonneg hp hh)
    fun n => (hst n).trans hp1
  rw [tvDist_memoryLaw_eq hp hp1 hh (hhp.trans hp1),logicalFail,Decoder.failProb]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun Φ _ _ => hw.nonneg Φ)).trans
    (((circuit b 0 T).prob_nonempty_le (strength_nonneg hp hh) hst hp1).trans_eq ?_)
  · intro Φ hΦ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! hempty
    have he : Φ = ∅ := hempty
    have hi : F2.indicator Φ = 0 := by ext; simp [he]
    have hf := (mem_filter.mp hΦ).2
    rw [hi] at hf
    exact isUnitMatchingDecoder_blossomDecoder.succeeds_zero hf
  · rw [card_qubit,circuit_N]
    push_cast
    ring

private theorem absorb_width (d : ℕ) (hd : 2 ≤ d) :
    8 * d * 8 ^ ((d + 1) / 2) ≤ 12 ^ d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    calc
      _ ≤ 8 * (d + 1) * 8 ^ ((d + 1) / 2 + 1) := by gcongr; omega
      _ = 8 * ((d + 1) * 8) * 8 ^ ((d + 1) / 2) := by rw [pow_succ]; ring
      _ ≤ 8 * (d * 12) * 8 ^ ((d + 1) / 2) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (by omega))
      _ = 8 * d * 8 ^ ((d + 1) / 2) * 12 := by ring
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

/-- **Uniform upper bound with no polynomial prefactor in distance.**
The constants are intentionally simple powers of two. For smaller
patches the unrounded interpolation formula is tighter. -/
theorem unit_tvDist_power (hp : 0 ≤ p) (hp1 : p ≤ 1 / 16384)
    (hh : 0 ≤ h) (hhp : h ≤ p) :
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      (T + 1) * (2048 * p) ^ ((m + 2) / 2) := by
  by_cases hm : m = 0
  · subst m
    refine (unit_tvDist_one hp (by linarith) hh hhp).trans ?_
    norm_num
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hp]
  have hu := unit_tvDist_interpolate (b := b) (m := m) (T := T)
    (P := 1 / 16384) (t := 12) hp hh hhp (by norm_num) (by norm_num) hp1
    (by norm_num) (by norm_num) (by omega)
  have hw : 8 * (m + 1 : ℝ) * 8 ^ ((m + 2) / 2) ≤ 12 ^ (m + 1) := by
    exact_mod_cast absorb_width (m + 1) (by omega)
  refine hu.trans ?_
  rw [show p / (1 / 16384) = 8 * (2048 * p) by ring,mul_pow,← mul_assoc,
    div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have ht : 4 * (T + 2 : ℝ) ≤ (T + 1) * 8 := by linarith [Nat.cast_nonneg (α := ℝ) T]
  calc
    _ ≤ (T + 1 : ℝ) * 8 * (m + 1) * 8 ^ ((m + 2) / 2) := by gcongr
    _ = (T + 1 : ℝ) * (8 * (m + 1) * 8 ^ ((m + 2) / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

end FowlerCircuit
