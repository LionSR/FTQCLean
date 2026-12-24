/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ConcatenatedDecoding

/-!
# Generalized minimum distance decoding

The naive decoder of a concatenated code (`FTQCLean.Classical.ConcatenatedDecoding`) corrects
about `D d / 4` errors, where `D` is the outer distance and `d` the inner one. Forney's
*generalized minimum distance* (GMD) decoder reaches `D d / 2`, half the designed distance, with
an outer decoder that handles errors *and erasures*.

After inner decoding, block `i` is decoded to the nearest inner symbol `u i` at distance `δ i`;
let `W i = min (2 δ i, d)`, a measure of how unreliable it is. For a threshold `j < d`, erase
the blocks with `W i > j` and decode the rest with the outer errors-and-erasures decoder. With
`e i` errors in block `i`, the cost `2 ⋅ (errors) + (erasures)` summed over the `d` thresholds
is at most `∑ᵢ 2 e i`: an erased block costs `1` for `W i` thresholds, and a wrongly decoded
block, which has `e i ≥ d - δ i`, costs `2` for the other `d - W i`
(`GMD.sum_cost_le`). So if fewer than `D d / 2` bits are flipped, some threshold has cost less
than `D` and the outer decoder recovers the codeword there (`GMD.exists_threshold`). The GMD
decoder tries all `d` thresholds and keeps the outer codeword whose encoding is closest to the
received word; it is the transmitted one (`GMD.decode_eq`).

Reed–Solomon codes are decoded from `e` errors and `s` erasures when `2 e + s ≤ n - k`, by
Berlekamp–Welch on the unerased positions (`GMD.rsDecodeEE_eq`). So the Zyablov codes of length
`n = 2 m 2^m` are decoded from every pattern of `e` errors with
`2 e < (2^{m-1} + 1)(m / 8 + 1)`, about `n / 64` (`GMD.exists_zyablov_gmd`).

## References

* G. D. Forney, *Generalized minimum distance decoding*, IEEE Trans. Inf. Theory 12, 125 (1966).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §12.3.
-/

open Finset Function Module

namespace GMD

open ConcatenatedDecoding

/-! ### Errors-and-erasures decoding of Reed–Solomon codes -/

section RS

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [DecidableEq K]

/-- The errors-and-erasures Reed–Solomon decoder: Berlekamp–Welch on the unerased positions,
re-evaluated everywhere. -/
noncomputable def rsDecodeEE (α : ι → K) (k : ℕ) (F : Finset ι) (u : ι → K) : ι → K :=
  fun i => (BerlekampWelch.decode (fun i' : {i // i ∉ F} => α i') (fun i' => u i')
    ((Fintype.card ι - #F - k) / 2) k).eval (α i)

/-- **Reed–Solomon codes are decoded from `e` errors and `s` erasures when `2 e + s ≤ n - k`.** -/
theorem rsDecodeEE_eq {α : ι → K} (hα : Injective α) {k : ℕ} {x : ι → K}
    (hx : x ∈ reedSolomon α k) (F : Finset ι) (u : ι → K)
    (h : 2 * #{i ∈ Fᶜ | u i ≠ x i} + #F + k ≤ Fintype.card ι) :
    rsDecodeEE α k F u = x := by
  classical
  obtain ⟨f, hf, hfx⟩ := mem_reedSolomon.1 hx
  have hcard : Fintype.card {i // i ∉ F} = Fintype.card ι - #F := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have herr : #{i' : {i // i ∉ F} | u i' ≠ f.eval (α i')} ≤ #{i ∈ Fᶜ | u i ≠ x i} := by
    refine card_le_card_of_injOn Subtype.val (fun i' hi' => ?_) Subtype.val_injective.injOn
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi'
    simp only [coe_filter, mem_compl, Set.mem_ofPred_eq]
    exact ⟨i'.property, by rwa [hfx] at hi'⟩
  have hdec := BerlekampWelch.decode_eq (α := fun i' : {i // i ∉ F} => α i')
    (fun a b hab => Subtype.ext (hα hab)) hf (y := fun i' => u i')
    (e := (Fintype.card ι - #F - k) / 2) (herr.trans (by omega)) (by rw [hcard]; omega)
  funext i
  rw [rsDecodeEE, hdec, hfx]

end RS

/-! ### The averaging argument -/

section Generic

variable {K ι P : Type*} [Field K] [Algebra F2 K] [Fintype K] [Fintype ι] [Fintype P]

/-- The reliability weight `W i = min (2 δ i, d)` of block `i` after inner decoding. -/
noncomputable def weight (E : K →ₗ[F2] (P → F2)) (d : ℕ) (z : ι × P → F2) (i : ι) : ℕ :=
  min (2 * hammingDist (fun p => z (i, p)) (E (nearest E fun p => z (i, p)))) d

/-- The inner decoding of block `i`. -/
noncomputable def inner (E : K →ₗ[F2] (P → F2)) (z : ι × P → F2) (i : ι) : K :=
  nearest E fun p => z (i, p)

/-- The erased blocks at threshold `j`: those with `W i > j`. -/
noncomputable def erased [DecidableEq ι] (E : K →ₗ[F2] (P → F2)) (d : ℕ) (z : ι × P → F2)
    (j : ℕ) : Finset ι :=
  {i | j < weight E d z i}

theorem card_range_filter_lt {W d : ℕ} (hW : W ≤ d) : #{j ∈ range d | j < W} = W := by
  rw [show ({j ∈ range d | j < W} : Finset ℕ) = range W by
    ext j; simp only [mem_filter, mem_range]; omega, card_range]

omit [Fintype ι] in
/-- **The cost of one block summed over all thresholds** is at most twice its number of
errors. -/
theorem sum_block_cost_le [DecidableEq K] {E : K →ₗ[F2] (P → F2)} {d : ℕ}
    (hE : ∀ x, x ≠ 0 → d ≤ hammingNorm (E x)) (z : ι × P → F2) (x : ι → K) (i : ι) :
    ∑ j ∈ range d, (if j < weight E d z i then 1 else if inner E z i ≠ x i then 2 else 0) ≤
      2 * hammingDist (fun p => z (i, p)) (E (x i)) := by
  classical
  set v : P → F2 := fun p => z (i, p)
  set W := weight E d z i
  set δ := hammingDist v (E (inner E z i))
  set e := hammingDist v (E (x i))
  have hW : W = min (2 * δ) d := rfl
  have hδe : δ ≤ e := hammingDist_nearest_le E v (x i)
  have hWd : W ≤ d := by omega
  have hsplit : ∑ j ∈ range d,
      (if j < W then 1 else if inner E z i ≠ x i then 2 else 0) =
      #{j ∈ range d | j < W} + ∑ j ∈ range d with ¬ j < W,
        (if inner E z i ≠ x i then 2 else 0) := by
    rw [← sum_filter_add_sum_filter_not (range d) (fun j => j < W)]
    congr 1
    · rw [card_eq_sum_ones]
      exact sum_congr rfl fun j hj => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (mem_filter.1 hj).2)]
    · exact sum_congr rfl fun j hj => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false (mem_filter.1 hj).2)]
  have hc := card_filter_add_card_filter_not (s := range d) (fun j => j < W)
  rw [card_range, card_range_filter_lt hWd] at hc
  rw [hsplit, card_range_filter_lt hWd, sum_const, smul_eq_mul]
  by_cases hwr : inner E z i ≠ x i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hwr)]
    have h2 : d ≤ hammingDist (E (inner E z i)) (E (x i)) := by
      rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub]
      exact hE _ (sub_ne_zero.2 (Ne.symm hwr))
    have h3 := hammingDist_triangle (E (inner E z i)) v (E (x i))
    rw [hammingDist_comm (E (inner E z i)) v] at h3
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hwr)]
    omega

/-- The cost `2 ⋅ (errors) + (erasures)` at threshold `j`, as a sum over blocks. -/
theorem cost_eq [DecidableEq K] (E : K →ₗ[F2] (P → F2)) (d : ℕ) (z : ι × P → F2) (x : ι → K)
    (j : ℕ) :
    2 * #{i | ¬ j < weight E d z i ∧ inner E z i ≠ x i} + #{i | j < weight E d z i} =
      ∑ i, (if j < weight E d z i then 1 else if inner E z i ≠ x i then 2 else 0) := by
  classical
  rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

/-- **Some threshold is good.** If fewer than `D d / 2` bits are flipped, some threshold `j < d`
has `2 ⋅ (errors) + (erasures) < D`. -/
theorem exists_threshold [DecidableEq K] {E : K →ₗ[F2] (P → F2)} {d : ℕ}
    (hE : ∀ x, x ≠ 0 → d ≤ hammingNorm (E x)) {D : ℕ} (x : ι → K) (z : ι × P → F2)
    (hz : 2 * hammingDist z (Concatenated.encode E x) < D * d) :
    ∃ j < d, 2 * #{i | ¬ j < weight E d z i ∧ inner E z i ≠ x i} + #{i | j < weight E d z i} <
      D := by
  classical
  by_contra hall
  push Not at hall
  have hsum : ∑ j ∈ range d, (2 * #{i | ¬ j < weight E d z i ∧ inner E z i ≠ x i} +
      #{i | j < weight E d z i}) ≤ 2 * hammingDist z (Concatenated.encode E x) := by
    rw [sum_congr rfl fun j _ => cost_eq E d z x j, sum_comm, hammingDist_eq_sum, mul_sum]
    exact sum_le_sum fun i _ => sum_block_cost_le hE z x i
  have hlow : D * d ≤ ∑ j ∈ range d, (2 * #{i | ¬ j < weight E d z i ∧ inner E z i ≠ x i} +
      #{i | j < weight E d z i}) := by
    calc D * d = ∑ _j ∈ range d, D := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun j hj => by simp only [not_lt]; exact hall j (mem_range.1 hj)
  omega

variable [DecidableEq ι]

/-- The candidate at threshold `j`: the outer errors-and-erasures decoding of the inner
decodings, with the unreliable blocks erased. -/
noncomputable def candidate (E : K →ₗ[F2] (P → F2)) (d : ℕ)
    (decEE : Finset ι → (ι → K) → ι → K) (z : ι × P → F2) (j : ℕ) : ι → K :=
  decEE (erased E d z j) (inner E z)

open scoped Classical in
/-- **The GMD decoder**: among the candidates at the thresholds `j < d` that lie in the outer
code, the one whose encoding is closest to the received word. -/
noncomputable def decode (C : LinearCode K ι) (E : K →ₗ[F2] (P → F2)) (d : ℕ)
    (decEE : Finset ι → (ι → K) → ι → K) (z : ι × P → F2) : ι → K :=
  if h : ({j ∈ range d | candidate E d decEE z j ∈ C} : Finset ℕ).Nonempty then
    candidate E d decEE z ((exists_min_image _
      (fun j => hammingDist z (Concatenated.encode E (candidate E d decEE z j))) h).choose)
  else 0

/-- **GMD decoding corrects fewer than `D d / 2` errors**, given an outer decoder that corrects
`e` errors and `s` erasures whenever `2 e + s < D`, for an outer code of distance at least `D`
and inner words of weight at least `d`. -/
theorem decode_eq [DecidableEq K] {C : LinearCode K ι} {D : ℕ}
    (hD : ∀ y ∈ C, y ≠ 0 → D ≤ hammingNorm y) {decEE : Finset ι → (ι → K) → ι → K}
    (hEE : ∀ x ∈ C, ∀ F u, 2 * #{i ∈ Fᶜ | u i ≠ x i} + #F < D → decEE F u = x)
    {E : K →ₗ[F2] (P → F2)} {d : ℕ} (hE : ∀ x, x ≠ 0 → d ≤ hammingNorm (E x))
    {x : ι → K} (hx : x ∈ C) {z : ι × P → F2}
    (hz : 2 * hammingDist z (Concatenated.encode E x) < D * d) :
    decode C E d decEE z = x := by
  classical
  obtain ⟨j, hjd, hj⟩ := exists_threshold hE x z hz
  have hj' : 2 * #{i ∈ (erased E d z j)ᶜ | inner E z i ≠ x i} + #(erased E d z j) < D := by
    have e1 : #{i ∈ (erased E d z j)ᶜ | inner E z i ≠ x i} =
        #{i | ¬ j < weight E d z i ∧ inner E z i ≠ x i} := by
      congr 1; ext i; simp [erased]
    have e2 : #(erased E d z j) = #{i | j < weight E d z i} := rfl
    omega
  have hcj : candidate E d decEE z j = x := hEE x hx _ _ hj'
  have hne : ({j ∈ range d | candidate E d decEE z j ∈ C} : Finset ℕ).Nonempty :=
    ⟨j, mem_filter.2 ⟨mem_range.2 hjd, hcj ▸ hx⟩⟩
  rw [decode, dite_eq_left_of_eq_true (eq_true hne)]
  set spec := exists_min_image _
    (fun j => hammingDist z (Concatenated.encode E (candidate E d decEE z j))) hne
  obtain ⟨hmem, hmin⟩ := spec.choose_spec
  set y := candidate E d decEE z spec.choose
  have hyC : y ∈ C := (mem_filter.1 hmem).2
  have hyz : hammingDist z (Concatenated.encode E y) ≤
      hammingDist z (Concatenated.encode E x) := by
    have := hmin j (mem_filter.2 ⟨mem_range.2 hjd, hcj ▸ hx⟩)
    rwa [hcj] at this
  by_contra hyx
  have hw : D * d ≤ hammingDist (Concatenated.encode E y) (Concatenated.encode E x) := by
    rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub]
    exact (Nat.mul_le_mul_right d (hD _ (C.sub_mem hx hyC) (sub_ne_zero.2 (Ne.symm hyx)))).trans
      (Concatenated.mul_le_hammingNorm hE _)
  have h3 := hammingDist_triangle (Concatenated.encode E y) z (Concatenated.encode E x)
  rw [hammingDist_comm (Concatenated.encode E y) z] at h3
  omega

end Generic

/-! ### GMD decoding of the Zyablov codes -/

/-- **The Zyablov codes are GMD-decodable up to half their designed distance.** Over a field
`K` with `2^m` elements, `m ≥ 1`, there is an inner encoder `E : K → 𝔽₂^{2m}` such that the
concatenation of the Reed–Solomon code of dimension `2^{m-1}` on all of `K` with `E` (length
`n = 2 m 2^m`, dimension `n / 4`) is decoded by GMD with Berlekamp–Welch errors-and-erasures
outer decoding from every pattern of `e` errors with `2 e < (2^{m-1} + 1)(m / 8 + 1)`. -/
theorem exists_zyablov_gmd {K : Type*} [Field K] [Algebra F2 K] [Fintype K] [DecidableEq K]
    {m : ℕ} (hK : Fintype.card K = 2 ^ m) (hm : 1 ≤ m) (hKm : finrank F2 K = m) :
    ∃ E : K →ₗ[F2] (Fin (2 * m) → F2), Injective E ∧
      4 * finrank F2 (Concatenated.concat (reedSolomon id (2 ^ (m - 1))) E) =
        Fintype.card (K × Fin (2 * m)) ∧
      ∀ x ∈ reedSolomon (id : K → K) (2 ^ (m - 1)), ∀ z : K × Fin (2 * m) → F2,
        2 * hammingDist z (Concatenated.encode E x) < (2 ^ (m - 1) + 1) * (m / 8 + 1) →
        decode (reedSolomon id (2 ^ (m - 1))) E (m / 8 + 1) (rsDecodeEE id (2 ^ (m - 1))) z =
          x := by
  obtain ⟨C, hCk, hCd⟩ := Concatenated.exists_inner_gv m
  obtain ⟨E, hE, hEw⟩ := Concatenated.exists_inner C (hCk.trans hKm.symm) hCd
  have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcard : Fintype.card (K × Fin (2 * m)) = 2 * m * 2 ^ m := by
    simp only [Fintype.card_prod, Fintype.card_fin, hK]; ring
  have hk1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hkn : 2 ^ (m - 1) ≤ Fintype.card K := by rw [hK]; omega
  refine ⟨E, hE, ?_, fun x hx z hz => ?_⟩
  · rw [Concatenated.finrank_concat _ hE, hKm, finrank_reedSolomon injective_id hkn, hcard, hm1]
    ring
  · refine decode_eq (D := 2 ^ (m - 1) + 1) (fun y hy hy0 => ?_)
      (fun x hx F u h => rsDecodeEE_eq injective_id hx F u ?_) hEw hx hz
    · have := card_lt_hammingNorm_add_of_mem_reedSolomon injective_id hy hy0
      rw [hK] at this
      omega
    · rw [hK]; omega

end GMD
