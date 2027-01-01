/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.CutOrbit

/-!
# Classical output size for approximate extraction with a Pauli frame

Write `S` for the probability of passing the reference test after correction,
and `r` for the shared syndrome rank of a separated pair. If the record
determines the report and frame, then `2^(rank+r) S² ≤ #records`. For a
binary record, keeping the integer dimension of the transmitted directions
gives the sharp rounding of this bound at dyadic thresholds.
-/

open Matrix Finset Pauli LocalCode
open scoped Matrix.Norms.Frobenius

namespace KrausFamily

variable {ι B I : Type} [Fintype ι] [DecidableEq ι] {M : B → Pauli ι}
  {C : StabCode ι} {K : KrausFamily (ι → F2) (ι → F2)}
  {dist : ι → ι → ℕ} {w : ℕ} {U V : Finset ι}

/-- The reference test applied after removing the reported Pauli. -/
noncomputable def frameScore (K : KrausFamily (ι → F2) (ι → F2)) (M : B → Pauli ι)
    (s : K.Index → B → F2) (F : K.Index → Pauli ι) : ℝ :=
  (K.unframe F).instrumentScore fun i => (syndromeSpace M (s i)).projMatrix

theorem frameScore_eq (K : KrausFamily (ι → F2) (ι → F2)) (M : B → Pauli ι)
    (s : K.Index → B → F2) (F : K.Index → Pauli ι) :
    K.frameScore M s F = K.instrumentScore fun i => frameLine M (s i) (F i) := by
  unfold frameScore instrumentScore
  refine congrArg (fun x : ℝ => x / (Fintype.card (ι → F2) : ℝ)) ?_
  refine sum_congr rfl fun i _ => ?_
  have hn : ‖frameLine M (s i) (F i)‖ ^ 2 = ‖(syndromeSpace M (s i)).projMatrix‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← hsPair_self, ← hsPair_self, hsPair, hsPair, frameLine, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix _)ᴴ, conjTranspose_toMatrix, ← map_mul,
      inv_mul_cancel, map_one, Matrix.one_mul]
  rw [lineWeight, lineWeight, hn]
  simp only [frameLine, hsPair, conjTranspose_mul, Matrix.mul_assoc]

/-- Exact correction passes the same test with probability one. -/
theorem IsFramed.score_one [Finite B] [DecidableEq (B → F2)] {s : K.Index → B → F2}
    {F : K.Index → Pauli ι} (h : K.IsFramed M s F) (hM : C.IsGeneratedBy M) :
    K.frameScore M s F = 1 := by
  classical
  let := Fintype.ofFinite B
  refine instrumentScore_eq_one (K.unframe F) s (fun y => (syndromeSpace M y).projMatrix) ?_ h
  simp only [Submodule.conjTranspose_projMatrix, Submodule.projMatrix_mul_self]
  exact ClusterChannels.sum_projMatrix_syndromeSpace hM.isHermitian hM.commute

variable [Fintype I]

/-- One integer controls both the loss per branch and the loss per output
label. The label can encode the report and frame in any joint format. -/
theorem SharpOnPaulis.record_score (hs : K.SharpOnPaulis) (h : K.IsTP)
    (hM : C.IsGeneratedBy M) (hf : K.FactorsAt dist w)
    (hd : Disjoint U V) (he : IsSeparated dist w U V)
    (observe : K.Index → I) (s : I → B → F2) (F : I → Pauli ι) :
    let S := K.frameScore M (s ∘ observe) (F ∘ observe)
    ∃ ℓ ≤ shiftRank C M U V, 2 ^ ℓ * S ≤ 1 ∧
      2 ^ (C.rank + shiftRank C M U V) * S ≤ 2 ^ ℓ * Fintype.card I := by
  obtain ⟨ℓ, hℓ, h₁, h₂⟩ := hs.cut_orbit h hM hf hd he
  rw [frameScore_eq]
  refine ⟨ℓ, hℓ, h₁ _ _, ?_⟩
  let W := fun j i => lineWeight (frameLine M (s j) (F j)) (K.op i)
  have hc : (∑ i, W (observe i) i) ≤ ∑ j, ∑ i, W j i := by
    rw [sum_comm]
    exact sum_le_sum fun i _ => single_le_sum (f := fun j => W j i)
      (fun _ _ => lineWeight_nonneg _ _) (mem_univ _)
  have hb := (mul_le_mul_of_nonneg_left hc (show 0 ≤ (2 : ℝ) ^ shiftRank C M U V by positivity))
  conv_rhs at hb => rw [Finset.mul_sum]
  have hb' := sum_le_sum (s := univ) fun j _ => h₂ (s j) (F j)
  rw [sum_const, card_univ, nsmul_eq_mul] at hb'
  have hn : (Fintype.card (ι → F2) : ℝ) = 2 ^ C.rank * 2 ^ C.numLogical := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, C.rank_add_numLogical]
  rw [instrumentScore, hn, ← mul_div_assoc, div_le_iff₀ (by positivity), pow_add]
  rw [mul_assoc]
  have hn' : 0 ≤ (2 : ℝ) ^ C.rank := by positivity
  exact (mul_le_mul_of_nonneg_left (hb.trans hb') hn').trans_eq (by ring)

theorem SharpOnPaulis.record_score_sq (hs : K.SharpOnPaulis) (h : K.IsTP)
    (hM : C.IsGeneratedBy M) (hf : K.FactorsAt dist w)
    (hd : Disjoint U V) (he : IsSeparated dist w U V)
    (observe : K.Index → I) (s : I → B → F2) (F : I → Pauli ι) :
    2 ^ (C.rank + shiftRank C M U V) * K.frameScore M (s ∘ observe) (F ∘ observe) ^ 2 ≤
      Fintype.card I := by
  obtain ⟨ℓ, _, h₁, h₂⟩ := hs.record_score h hM hf hd he observe s F
  have hn : 0 ≤ K.frameScore M (s ∘ observe) (F ∘ observe) := instrumentScore_nonneg _ _
  rw [sq, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₂ hn).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (one_mul _)

/-- **Binary record converse.** Every two missing bits cost a factor two
in test probability. Even one missing bit caps the success at one half. -/
theorem SharpOnPaulis.record_bits (hs : K.SharpOnPaulis) (h : K.IsTP)
    (hM : C.IsGeneratedBy M) (hf : K.FactorsAt dist w)
    (hd : Disjoint U V) (he : IsSeparated dist w U V)
    (observe : K.Index → I) (s : I → B → F2) (F : I → Pauli ι)
    {m t : ℕ} (hm : Fintype.card I ≤ 2 ^ m)
    (hp : 1 < 2 ^ (t + 1) * K.frameScore M (s ∘ observe) (F ∘ observe)) :
    C.rank + shiftRank C M U V ≤ m + 2 * t := by
  obtain ⟨ℓ, _, h₁, h₂⟩ := hs.record_score h hM hf hd he observe s F
  let S := K.frameScore M (s ∘ observe) (F ∘ observe)
  have hs' : 0 ≤ S := instrumentScore_nonneg _ _
  have hℓ : ℓ ≤ t := by
    by_contra! hlt
    exact hp.not_ge ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt) hs').trans h₁)
  by_contra! hlt
  have hn : (2 : ℝ) ^ (ℓ + m + (t + 1)) ≤ 2 ^ (C.rank + shiftRank C M U V) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hy := (mul_le_mul_of_nonneg_right hn hs').trans (h₂.trans
    (mul_le_mul_of_nonneg_left (show (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ m from by exact_mod_cast hm)
      (by positivity)))
  rw [pow_add, mul_assoc, ← pow_add] at hy
  exact hp.not_ge (le_of_mul_le_mul_left (hy.trans_eq (mul_one _).symm) (by positivity))

end KrausFamily
