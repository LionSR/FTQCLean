/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Concatenated
import FTQCLean.Classical.BerlekampWelch

/-!
# Decoding concatenated codes

The natural decoder of a concatenated code decodes every inner block to the nearest inner
codeword and hands the resulting outer word to an outer decoder. An inner block with fewer than
`d / 2` errors, where `d` is the minimum weight of the nonzero inner words, is decoded correctly
(`ConcatenatedDecoding.nearest_eq`); a block decoded wrongly carries at least `d / 2` errors. So
if the outer decoder corrects `t` errors and fewer than `(t + 1) d / 2` bits are flipped, at most
`t` blocks are wrong and the outer decoder succeeds (`ConcatenatedDecoding.decode_eq`).

With a Reed–Solomon outer code and the Berlekamp–Welch decoder
(`FTQCLean.Classical.BerlekampWelch`) this decodes the Zyablov codes of length `n = 2 m 2^m` from
any `e` errors with `2 e < (2^{m-2} + 1)(m / 8 + 1)`, about `n / 128` errors
(`ConcatenatedDecoding.exists_zyablov_decodable`).

## References

* G. D. Forney, *Concatenated Codes*, MIT Press, 1966, §4.
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §11.1.
-/

open Finset Function Module

namespace ConcatenatedDecoding

variable {K ι P : Type*} [Field K] [Algebra F2 K] [Fintype K] [Fintype ι] [Fintype P]

/-- The Hamming distance of words on `ι × P` is the sum of the distances of their blocks. -/
theorem hammingDist_eq_sum {A : Type*} [DecidableEq A] (f g : ι × P → A) :
    hammingDist f g = ∑ i, hammingDist (fun p => f (i, p)) fun p => g (i, p) := by
  classical
  simp only [hammingDist, card_filter]
  rw [Fintype.sum_prod_type]

/-- The nearest inner codeword: a symbol `a` minimizing the distance from `v` to `E a`. -/
noncomputable def nearest (E : K →ₗ[F2] (P → F2)) (v : P → F2) : K :=
  (univ.exists_min_image (fun a => hammingDist v (E a)) univ_nonempty).choose

theorem hammingDist_nearest_le (E : K →ₗ[F2] (P → F2)) (v : P → F2) (a : K) :
    hammingDist v (E (nearest E v)) ≤ hammingDist v (E a) :=
  (univ.exists_min_image (fun a => hammingDist v (E a)) univ_nonempty).choose_spec.2 a
    (mem_univ _)

/-- **Inner decoding.** A block with fewer than `d / 2` errors is decoded correctly. -/
theorem nearest_eq {E : K →ₗ[F2] (P → F2)} {d : ℕ} (hE : ∀ x, x ≠ 0 → d ≤ hammingNorm (E x))
    {v : P → F2} {a : K} (hva : 2 * hammingDist v (E a) < d) : nearest E v = a := by
  classical
  by_contra hne
  have h1 := hammingDist_nearest_le E v a
  have h2 : d ≤ hammingDist (E (nearest E v)) (E a) := by
    rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub]
    exact hE _ (sub_ne_zero.2 (Ne.symm hne))
  have h3 := hammingDist_triangle (E (nearest E v)) v (E a)
  rw [hammingDist_comm (E (nearest E v)) v] at h3
  omega

/-- The concatenated decoder: decode every block to the nearest inner codeword, then apply the
outer decoder. -/
noncomputable def decode (E : K →ₗ[F2] (P → F2)) (decOut : (ι → K) → ι → K)
    (z : ι × P → F2) : ι → K :=
  decOut fun i => nearest E fun p => z (i, p)

/-- **The concatenated decoder corrects fewer than `(t + 1) d / 2` errors**, if the outer decoder
corrects `t` errors on the outer code and the nonzero inner words have weight at least `d`. -/
theorem decode_eq [DecidableEq K] {C : LinearCode K ι} {decOut : (ι → K) → ι → K} {t : ℕ}
    (hout : ∀ x ∈ C, ∀ u, hammingDist u x ≤ t → decOut u = x)
    {E : K →ₗ[F2] (P → F2)} {d : ℕ} (hE : ∀ x, x ≠ 0 → d ≤ hammingNorm (E x))
    {x : ι → K} (hx : x ∈ C) {z : ι × P → F2}
    (hz : 2 * hammingDist z (Concatenated.encode E x) < (t + 1) * d) :
    decode E decOut z = x := by
  classical
  refine hout x hx _ ?_
  set dist : ι → ℕ := fun i => hammingDist (fun p => z (i, p)) (E (x i))
  set B : Finset ι := {i | d ≤ 2 * dist i}
  have hsum : hammingDist z (Concatenated.encode E x) = ∑ i, dist i := hammingDist_eq_sum _ _
  have hBd : #B * d ≤ 2 * hammingDist z (Concatenated.encode E x) := by
    rw [hsum, mul_sum]
    calc #B * d = ∑ _i ∈ B, d := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ B, 2 * dist i := sum_le_sum fun i hi => (mem_filter.1 hi).2
      _ ≤ ∑ i, 2 * dist i := sum_le_sum_of_subset (subset_univ _)
  have hB : #B ≤ t := by
    by_contra h
    have : (t + 1) * d ≤ #B * d := Nat.mul_le_mul_right _ (by omega)
    omega
  refine le_trans (card_le_card fun i hi => ?_) hB
  simp only [mem_filter, mem_univ, true_and, B] at hi ⊢
  by_contra hd
  exact hi (nearest_eq hE (by simp only [dist] at hd; omega))

/-! ### Decoding the Zyablov codes -/

/-- **The Zyablov codes are decoded by the concatenated decoder.** Over a field `K` with `2^m`
elements, `m ≥ 2`, there is an inner encoder `E : K → 𝔽₂^{2m}` such that the concatenation of the
Reed–Solomon code of dimension `2^{m-1}` on all of `K` with `E` (length `n = 2 m 2^m`, dimension
`n / 4`, distance at least `n / 32`) is decoded by nearest-codeword inner decoding and
Berlekamp–Welch outer decoding from every pattern of `e` errors with
`2 e < (2^{m-2} + 1)(m / 8 + 1)`. Only the correctness of the decoder is proved, not its running
time: the inner encoder is found by a search, and `BerlekampWelch.decode` is defined by choice. -/
theorem exists_zyablov_decodable {m : ℕ} (hK : Fintype.card K = 2 ^ m)
    (hm : 2 ≤ m) (hKm : finrank F2 K = m) :
    ∃ E : K →ₗ[F2] (Fin (2 * m) → F2), Injective E ∧
      4 * finrank F2 (Concatenated.concat (reedSolomon id (2 ^ (m - 1))) E) =
        Fintype.card (K × Fin (2 * m)) ∧
      ∀ x ∈ reedSolomon (id : K → K) (2 ^ (m - 1)), ∀ z : K × Fin (2 * m) → F2,
        2 * hammingDist z (Concatenated.encode E x) < (2 ^ (m - 2) + 1) * (m / 8 + 1) →
        decode E (fun u => BerlekampWelch.decodeWord id u (2 ^ (m - 2)) (2 ^ (m - 1))) z = x := by
  classical
  obtain ⟨C, hCk, hCd⟩ := Concatenated.exists_inner_gv m
  obtain ⟨E, hE, hEw⟩ := Concatenated.exists_inner C (hCk.trans hKm.symm) hCd
  have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hm2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hcard : Fintype.card (K × Fin (2 * m)) = 2 * m * 2 ^ m := by
    simp only [Fintype.card_prod, Fintype.card_fin, hK]; ring
  have hkn : 2 ^ (m - 1) ≤ Fintype.card K := by rw [hK]; omega
  refine ⟨E, hE, ?_, fun x hx z hz => ?_⟩
  · rw [Concatenated.finrank_concat _ hE, hKm, finrank_reedSolomon injective_id hkn, hcard, hm1]
    ring
  · refine decode_eq (C := reedSolomon id (2 ^ (m - 1))) (t := 2 ^ (m - 2))
      (fun x hx u hu => BerlekampWelch.decodeWord_eq injective_id hx hu ?_) hEw hx hz
    rw [hK]; omega

end ConcatenatedDecoding
