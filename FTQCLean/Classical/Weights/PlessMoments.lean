/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Classical.Weights.QaryPless

/-!
# The first two Pless power moments of binary codes

For a binary linear code `C` of length `n` whose dual has no nonzero words of weight at most `2`
(`LinearCode.NoSmallDual`):

* `LinearCode.two_mul_sum_hammingNorm`: `2 ∑_{c ∈ C} wt(c) = n |C|`;
* `LinearCode.four_mul_sum_hammingNorm_sq`: `4 ∑_{c ∈ C} wt(c)² = n (n + 1) |C|`.

These are the case `p = 2` of the moments over `𝔽_p` (`LinearCode.Qary.p_mul_sum_hammingNorm`,
`LinearCode.Qary.p_sq_mul_sum_hammingNorm_sq`).

These are the first two of the Pless identities, the moments of the MacWilliams transform. They
determine, for instance, the weight distribution of the extended Golay code.

## References

* V. Pless, *Power moment identities on weight distributions in error correcting codes*,
  Information and Control 6 (1963).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 5, §6.
-/

open Finset

namespace LinearCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The dual of `C` contains no nonzero word of weight `≤ 2`. -/
def NoSmallDual (C : LinearCode (ZMod 2) ι) : Prop :=
  (∀ i, Pi.single i 1 ∉ C.dual) ∧ ∀ i j, i ≠ j → Pi.single i 1 + Pi.single j 1 ∉ C.dual

theorem noSmallDual_of_le_hammingNorm {C : LinearCode (ZMod 2) ι}
    (h : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) : NoSmallDual C := by
  classical
  refine ⟨fun i hi => ?_, fun i j hij hij' => ?_⟩
  · have h1 := h _ hi (by simp)
    have : hammingNorm (Pi.single i 1 : ι → ZMod 2) ≤ 1 := by
      rw [hammingNorm_single]
      exact one_ne_zero
    omega
  · have hne : (Pi.single i 1 + Pi.single j 1 : ι → ZMod 2) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [hij] at this
    have h1 := h _ hij' hne
    have : hammingNorm (Pi.single i 1 + Pi.single j 1 : ι → ZMod 2) ≤ 2 := by
      refine (card_le_card (t := {i, j}) fun k hk => ?_).trans card_le_two
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply] at hk
      simp only [mem_insert, mem_singleton]
      by_contra hk'
      push Not at hk'
      simp [hk'.1, hk'.2] at hk
    omega

/-- The codewords of `C`. -/
noncomputable def words (C : LinearCode (ZMod 2) ι) : Finset (ι → ZMod 2) :=
  haveI := Classical.decPred (· ∈ C)
  univ.filter (· ∈ C)

theorem mem_words {C : LinearCode (ZMod 2) ι} {c : ι → ZMod 2} : c ∈ words C ↔ c ∈ C := by
  simp [words]

/-- A binary linear code of dimension `k` has `2 ^ k` words. -/
theorem card_words (C : LinearCode (ZMod 2) ι) : #(words C) = 2 ^ Module.finrank (ZMod 2) C := by
  classical
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := C)
  rw [ZMod.card] at h
  rw [← h, Fintype.card_subtype]
  simp [words]

/-- The number of words of weight `w` of the code `C`. -/
noncomputable def weightDistribution (C : LinearCode (ZMod 2) ι) (w : ℕ) : ℕ :=
  ((words C).filter fun c => hammingNorm c = w).card

omit [DecidableEq ι] in
/-- Over `𝔽₂` the square of a word is its sum of entries, since `a ^ 2 = a`. -/
theorem dotProduct_self (v : ι → ZMod 2) : v ⬝ᵥ v = v ⬝ᵥ 1 :=
  sum_congr rfl fun i _ => by
    rcases F2.eq_zero_or_eq_one (v i) with h | h <;> simp [h]

omit [DecidableEq ι] in
/-- The all-ones word lies in every binary self-dual code. -/
theorem IsSelfDual.one_mem {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual) :
    (1 : ι → ZMod 2) ∈ C := by
  rw [← hC, mem_dual]
  intro x hx
  rw [← dotProduct_self]
  exact mem_dual.1 (hC.symm ▸ hx) x hx

/-- Conversely the nonzero words of the dual have weight at least `3`. -/
theorem NoSmallDual.three_le_hammingNorm {C : LinearCode (ZMod 2) ι} (hC : NoSmallDual C) :
    ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x := by
  intro x hx hne
  have hsum : x = ∑ i ∈ univ.filter (x · ≠ 0), Pi.single i 1 := by
    ext k
    rw [Finset.sum_apply, sum_pi_single]
    rcases F2.eq_zero_or_eq_one (x k) with h | h <;> simp [h]
  have hpos := hammingNorm_pos_iff.2 hne
  by_contra hlt
  obtain h | h : hammingNorm x = 1 ∨ hammingNorm x = 2 := by omega
  · obtain ⟨i, hi⟩ := card_eq_one.1 h
    rw [hi, sum_singleton] at hsum
    exact hC.1 i (hsum ▸ hx)
  · obtain ⟨i, j, hij, hi⟩ := card_eq_two.1 h
    rw [hi, sum_pair hij] at hsum
    exact hC.2 i j hij (hsum ▸ hx)

/-- Translation by a codeword permutes the codewords. -/
theorem card_filter_translate {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2} (hv : v ∈ C)
    (P : (ι → ZMod 2) → Prop) [DecidablePred P] :
    #((words C).filter P) = #((words C).filter fun c => P (c + v)) :=
  Qary.card_filter_translate (p := 2) hv P

/-- **First Pless power moment**: `2 ∑_{c ∈ C} wt(c) = n |C|`. -/
theorem two_mul_sum_hammingNorm {C : LinearCode (ZMod 2) ι} (hC : NoSmallDual C) :
    2 * ∑ c ∈ words C, hammingNorm c = Fintype.card ι * #(words C) := by
  have h : 2 * ∑ c ∈ words C, hammingNorm c = Fintype.card ι * (2 - 1) * #(words C) :=
    Qary.p_mul_sum_hammingNorm hC.three_le_hammingNorm
  simpa using h

/-- **Second Pless power moment**: `4 ∑_{c ∈ C} wt(c)² = n (n + 1) |C|`. -/
theorem four_mul_sum_hammingNorm_sq {C : LinearCode (ZMod 2) ι} (hC : NoSmallDual C) :
    4 * ∑ c ∈ words C, hammingNorm c ^ 2 =
      Fintype.card ι * (Fintype.card ι + 1) * #(words C) := by
  have h : 2 ^ 2 * ∑ c ∈ words C, hammingNorm c ^ 2 =
      Fintype.card ι * (2 - 1) * (2 + (Fintype.card ι - 1) * (2 - 1)) * #(words C) :=
    Qary.p_sq_mul_sum_hammingNorm_sq hC.three_le_hammingNorm
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · simpa [h0] using h
  · rw [show 2 + (Fintype.card ι - 1) * (2 - 1) = Fintype.card ι + 1 by omega] at h
    simpa using h

end LinearCode
