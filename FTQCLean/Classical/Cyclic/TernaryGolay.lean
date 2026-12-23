/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuditQR

/-!
# Weights of ternary quadratic residue codes and the ternary Golay code

Over `𝔽_3` every nonzero scalar squares to `1`, so `wt(x) ≡ x · x (mod 3)`
(`CyclicCode.TernaryQR.natCast_hammingNorm`). Let `C` be the ternary quadratic residue code of
prime length `p ≡ 3 (mod 4)` (`CyclicCode.QuditQR`). Write `c ∈ C` as `e + κ 𝟙` with
`κ = (∑ c_i)/p`; then `e` has coordinate sum zero, so it lies in `C^⊥ ⊆ C` and `e · e = 0`.
Hence

  `wt(c) ≡ c · c = κ² p = (∑ c_i)² / p (mod 3)`

(`CyclicCode.TernaryQR.natCast_hammingNorm_eq`): words with coordinate sum zero have weight
divisible by `3`, the others weight `≡ p⁻¹ (mod 3)`.

**The ternary Golay code** (`CyclicCode.TernaryQR.exists_golay`). For `p = 11` the
quadratic residues are `{1, 3, 4, 5, 9}`; the BCH bound on the run `3, 4, 5` gives weight at
least `4`, so words of sum zero have weight at least `6`, and the others weight `≡ 2 (mod 3)`,
at least `5`. This is an `[11, 6, ≥ 5]_3` code, which is **perfect**:
`3^6 (1 + 11 · 2 + 55 · 4) = 3^{11}`.

## References

* M. J. E. Golay, *Notes on digital coding*, Proc. IRE 37 (1949).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 16, §6 and
  Ch. 20.
-/

open Polynomial Finset Module

namespace CyclicCode.TernaryQR

open QuditQR

/-- Over `𝔽_3`, the weight of `x` is `x · x` modulo `3`. -/
theorem natCast_hammingNorm {ι : Type*} [Fintype ι] (x : ι → ZMod 3) :
    ((hammingNorm x : ℕ) : ZMod 3) = x ⬝ᵥ x := by
  classical
  have h : ∀ a : ZMod 3, a * a = if a ≠ 0 then 1 else 0 := by decide
  simp only [dotProduct, h, sum_boole, hammingNorm]

/-- Nonzero elements of `𝔽_3` square to `1`. -/
theorem sq_eq_one {a : ZMod 3} (ha : a ≠ 0) : a ^ 2 = 1 := by
  revert a
  decide

local instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod 3) L] {α : L}
  {g : (ZMod 3)[X]}

/-- **Weights of ternary quadratic residue codes modulo `3`**: for `p ≡ 3 (mod 4)`,
`wt(c) ≡ (∑ c_i)² / p`. -/
theorem natCast_hammingNorm_eq (hα : IsPrimitiveRoot α p) (h3p : 3 ≠ p)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly p α) (hp4 : p % 4 = 3)
    {c : ZMod p → ZMod 3} (hc : c ∈ gen p g) :
    ((hammingNorm c : ℕ) : ZMod 3) = (∑ i, c i) ^ 2 * (p : ZMod 3)⁻¹ := by
  have hp0 : (p : ZMod 3) ≠ 0 := natCast_ne_zero' h3p
  set s := ∑ i, c i
  set κ := s * (p : ZMod 3)⁻¹
  set e := c - κ • (1 : ZMod p → ZMod 3)
  have heC : e ∈ gen p g := sub_mem hc (Submodule.smul_mem _ _ (one_mem hα hg))
  have hes : ∑ i, e i = 0 := by
    have : ∑ i, e i = s - κ * p := by
      simp only [e, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, s]
      ring
    rw [this]
    simp only [κ]
    field_simp
    ring
  have hed : e ∈ (gen p g).dual := mem_dual_of_sum_eq_zero hα h3p hg hp4 heC hes
  have hee : e ⬝ᵥ e = 0 := LinearCode.mem_dual.1 hed e heC
  have he1 : e ⬝ᵥ 1 = 0 := by rw [dotProduct_one]; exact hes
  have h11 : (1 : ZMod p → ZMod 3) ⬝ᵥ 1 = p := by
    rw [dotProduct_one]
    exact sum_one
  have hc' : c = e + κ • (1 : ZMod p → ZMod 3) := by simp [e]
  have he1' : (1 : ZMod p → ZMod 3) ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact he1
  rw [natCast_hammingNorm, hc']
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hee, he1, he1',
    h11, smul_eq_mul, κ]
  field_simp
  ring

/-- Words of coordinate sum zero have weight divisible by `3`. -/
theorem three_dvd_hammingNorm (hα : IsPrimitiveRoot α p) (h3p : 3 ≠ p)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly p α) (hp4 : p % 4 = 3)
    {c : ZMod p → ZMod 3} (hc : c ∈ gen p g) (hs : ∑ i, c i = 0) : 3 ∣ hammingNorm c := by
  have h := natCast_hammingNorm_eq hα h3p hg hp4 hc
  rw [hs, zero_pow two_ne_zero, zero_mul, ZMod.natCast_eq_zero_iff] at h
  exact h

/-- Words of nonzero coordinate sum have weight `≡ p⁻¹ (mod 3)`. -/
theorem natCast_mul_hammingNorm (hα : IsPrimitiveRoot α p) (h3p : 3 ≠ p)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly p α) (hp4 : p % 4 = 3)
    {c : ZMod p → ZMod 3} (hc : c ∈ gen p g) (hs : ∑ i, c i ≠ 0) :
    (p : ZMod 3) * (hammingNorm c : ℕ) = 1 := by
  have hp0 : (p : ZMod 3) ≠ 0 := natCast_ne_zero' h3p
  rw [natCast_hammingNorm_eq hα h3p hg hp4 hc, sq_eq_one hs, one_mul, mul_inv_cancel₀ hp0]

/-- **The ternary Golay code**: the ternary quadratic residue code of length `11` is an
`[11, 6, ≥ 5]_3` code. -/
theorem golay_le_hammingNorm (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) {c : ZMod 11 → ZMod 3}
    (hc : c ∈ gen 11 g) (hne : c ≠ 0) : 5 ≤ hammingNorm c := by
  have h4 : 4 ≤ hammingNorm c := by
    refine CyclicCode.bch_bound hα 3 4 (fun j hj => ?_) hc hne
    have hQ : ((3 + j : ℕ) : ZMod 11) ∈ QR.Q 11 := by
      rw [QR.mem_Q]
      interval_cases j
      · exact ⟨by decide, 5, by decide⟩
      · exact ⟨by decide, 2, by decide⟩
      · exact ⟨by decide, 4, by decide⟩
    have := aeval_eq_zero hg hQ
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
  by_cases hs : ∑ i, c i = 0
  · have := three_dvd_hammingNorm hα (by norm_num) hg (by norm_num) hc hs
    omega
  · have h := natCast_mul_hammingNorm hα (by norm_num) hg (by norm_num) hc hs
    have h2 : (hammingNorm c : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
      have e : ((11 : ℕ) : ZMod 3) = 2 := by decide
      rw [e] at h
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination 2 * h - (hammingNorm c : ZMod 3) * h3
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    omega

/-- **The ternary Golay code** `[11, 6, ≥ 5]_3`, a perfect code: the Hamming balls of radius `2`
around its `3^6` codewords exactly fill `𝔽_3^{11}`. -/
theorem exists_golay :
    ∃ C : LinearCode (ZMod 3) (ZMod 11), finrank (ZMod 3) C = 6 ∧
      (∀ c ∈ C, c ≠ 0 → 5 ≤ hammingNorm c) ∧
      3 ^ finrank (ZMod 3) C * ∑ j ∈ range 3, (11).choose j * 2 ^ j = 3 ^ 11 := by
  obtain ⟨α, hα⟩ := exists_primitive_root (ℓ := 3) (p := 11) (by norm_num)
  obtain ⟨g, hg⟩ := exists_lift (ℓ := 3) hα.pow_eq_one (by norm_num) ⟨5, rfl⟩
  have hdim : finrank (ZMod 3) (gen 11 g) = 6 := by
    rw [QuditQR.finrank_gen hα hg]
    have := QR.two_mul_card_Q (p := 11) (by norm_num)
    omega
  refine ⟨gen 11 g, hdim, fun c hc hne => golay_le_hammingNorm hα hg hc hne, ?_⟩
  rw [hdim]
  decide

end CyclicCode.TernaryQR
