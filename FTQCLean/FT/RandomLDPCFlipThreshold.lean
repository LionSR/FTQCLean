/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.RandomExpander
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Bit flipping on random LDPC codes has a threshold

Random `(16, 32)`-regular LDPC codes are expanders (`ExpanderCode.exists_flipDecodable_ldpc`), so
bit flipping corrects every error of weight at most `t / (2 ⋅ 10¹⁰)` on `32 t` bits. Under local
stochastic bit-flip noise with rate `p`, more than `k` flips occur with probability at most
`C(n, k + 1) p^{k + 1}` (`IsLocalStochastic.sum_card_inter_le`). Hence, for `p ≤ 1 / (4 ⋅ 10¹²)`,
bit flipping fails with probability at most `2^{-(k + 1)}`, where `k = (t / 10¹⁰) / 2`: the
failure probability decays exponentially in the block length
(`ExpanderCode.exists_flip_threshold`), on the code `ker H` and on the code `ker Hᵀ`.

No decoder threshold is assumed: the expander, the distance, the decoder and the noise bound are
all proved.

## References

* M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inf. Theory 42, 1710 (1996).
* D. Gottesman, *Fault-tolerant quantum computation with constant overhead*, Quantum Inf. Comput.
  14, 1338 (2014), §3.
-/

open Finset Matrix

namespace ExpanderCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The error vector flipping the bits of a fault path. -/
def flipVec (Φ : Finset ι) : ι → F2 := fun j => if j ∈ Φ then 1 else 0

@[simp] theorem hammingNorm_flipVec (Φ : Finset ι) : hammingNorm (flipVec Φ) = #Φ := by
  unfold hammingNorm flipVec
  congr 1
  ext j
  by_cases h : j ∈ Φ <;> simp [h]

open scoped Classical in
/-- **Decoding failure from too many faults.** If the decoder `dec` corrects every error of
weight at most `R / 2` on the code `C`, then under local stochastic noise with rate `p` it fails
with probability at most `C(n, R / 2 + 1) p^{R / 2 + 1}`. -/
theorem sum_fail_le {𝒮 : Type*} [SetLike 𝒮 (ι → F2)] {C : 𝒮} {dec : (ι → F2) → ι → F2} {R : ℕ}
    (hdec : ∀ x ∈ C, ∀ e, 2 * hammingNorm e ≤ R → dec (x + e) = x)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p) :
    ∑ Φ with ¬ ∀ x ∈ C, dec (x + flipVec Φ) = x, w Φ ≤
      (Fintype.card ι).choose (R / 2 + 1) * p ^ (R / 2 + 1) := by
  have hsub : ∑ Φ with ¬ ∀ x ∈ C, dec (x + flipVec Φ) = x, w Φ ≤
      ∑ Φ with R / 2 < #(Φ ∩ univ), w Φ := by
    refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ
    rw [mem_filter] at hΦ ⊢
    refine ⟨mem_univ _, ?_⟩
    by_contra hle
    rw [inter_univ] at hle
    exact hΦ.2 fun x hx => hdec x hx _ (by rw [hammingNorm_flipVec]; omega)
  refine hsub.trans ?_
  have := hw.sum_card_inter_le univ (R / 2) (q := p) fun _ _ => le_rfl
  rwa [card_univ] at this

/-- The numerical estimate behind the threshold. -/
theorem choose_mul_pow_le_half {n t : ℕ} (hn : n ≤ 32 * t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / (4 * 10 ^ 12)) :
    (n.choose (LinearCode.expRad t / 2 + 1) : ℝ) * p ^ (LinearCode.expRad t / 2 + 1) ≤
      (1 / 2) ^ (LinearCode.expRad t / 2 + 1) := by
  set k := LinearCode.expRad t / 2 + 1
  have hk : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have htk : t ≤ 2 * 10 ^ 10 * k := by
    have h1 := Nat.lt_div_mul_add (a := t) (b := 10 ^ 10) (by norm_num)
    unfold k LinearCode.expRad
    omega
  have htk' : (t : ℝ) ≤ 2 * 10 ^ 10 * k := by exact_mod_cast htk
  have hn' : (n : ℝ) ≤ 32 * t := by exact_mod_cast hn
  have hc := LinearCode.choose_le_three_mul_div_pow n hk
  have hq : 3 * (n : ℝ) / k * p ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
    have : 3 * (n : ℝ) * p ≤ 3 * (32 * (2 * 10 ^ 10 * k)) * p := by
      gcongr
      exact hn'.trans (by linarith)
    have h2 : 3 * (32 * (2 * 10 ^ 10 * (k : ℝ))) * p ≤ 3 * (32 * (2 * 10 ^ 10 * k)) *
        (1 / (4 * 10 ^ 12)) := by gcongr
    nlinarith
  calc (n.choose k : ℝ) * p ^ k ≤ (3 * n / k) ^ k * p ^ k := by gcongr
    _ = (3 * n / k * p) ^ k := by rw [mul_pow]
    _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (by positivity) hq k

open scoped Classical in
/-- **Bit flipping on random LDPC codes has a threshold.** For every `t ≥ 1` there is a
`(16, 32)`-regular check matrix `H` on `32 t` bits such that, under any local stochastic bit-flip
noise of rate `p ≤ 1 / (4 ⋅ 10¹²)`, bit flipping fails on `ker H` with probability at most
`2^{-(k + 1)}`, where `k = (t / 10¹⁰) / 2`; the same holds for `Hᵀ` on `16 t` bits. -/
theorem exists_flip_threshold {t : ℕ} (ht : 1 ≤ t) :
    ∃ H : Matrix (Fin (16 * t)) (Fin (32 * t)) F2, H.ColWeightLe 16 ∧ H.RowWeightLe 32 ∧
      ((LinearCode.expRad t + 1 : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (LinearCode.ofCheck H : Set (Fin (32 * t) → F2)) ∧
      ((LinearCode.expRad t + 1 : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (LinearCode.ofCheck Hᵀ : Set (Fin (16 * t) → F2)) ∧
      (∀ (w : Finset (Fin (32 * t)) → ℝ) (p : ℝ), IsLocalStochastic w (fun _ => p) →
        p ≤ 1 / (4 * 10 ^ 12) →
        ∑ Φ with ¬ ∀ x ∈ LinearCode.ofCheck H, flipDecode H (x + flipVec Φ) = x, w Φ ≤
          (1 / 2) ^ (LinearCode.expRad t / 2 + 1)) ∧
      (∀ (w : Finset (Fin (16 * t)) → ℝ) (p : ℝ), IsLocalStochastic w (fun _ => p) →
        p ≤ 1 / (4 * 10 ^ 12) →
        ∑ Φ with ¬ ∀ x ∈ LinearCode.ofCheck Hᵀ, flipDecode Hᵀ (x + flipVec Φ) = x, w Φ ≤
          (1 / 2) ^ (LinearCode.expRad t / 2 + 1)) := by
  obtain ⟨H, hc, hr, h1, h2, hd1, hd2⟩ := exists_flipDecodable_ldpc ht
  refine ⟨H, hc, hr, hd1, hd2, fun w p hw hp => ?_, fun w p hw hp => ?_⟩
  · have hp0 : 0 ≤ p := hw.rate_nonneg ⟨0, by omega⟩
    refine (sum_fail_le h1 hw).trans ?_
    rw [Fintype.card_fin]
    exact choose_mul_pow_le_half le_rfl hp0 hp
  · have hp0 : 0 ≤ p := hw.rate_nonneg ⟨0, by omega⟩
    refine (sum_fail_le h2 hw).trans ?_
    rw [Fintype.card_fin]
    exact choose_mul_pow_le_half (by omega) hp0 hp

end ExpanderCode
