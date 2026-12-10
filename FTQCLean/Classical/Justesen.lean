/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedSolomon
import FTQCLean.Classical.RandomSparseGeneric
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Justesen codes: explicit asymptotically good binary codes

Random linear codes meet the Gilbert–Varshamov bound, but no explicit one is known to. Justesen
(1972) gave the first *explicit* family of binary codes with rate and relative distance both
bounded away from zero. Let `K` be a field with `2^m` elements, identified with `𝔽₂^m` by an
`𝔽₂`-linear bijection `φ`. Take a Reed–Solomon code over `K` with distinct evaluation points
`α i`, and replace the symbol `y i` at position `i` by the `2 m` bits
`(φ (y i), φ (α i * y i))`: this is the inner code `x ↦ (x, α x)` of the Wozencraft ensemble,
with a different member at every position.

The inner words at the nonzero positions are pairwise distinct: `(x, α x) = (x', α' x')` with
`x ≠ 0` forces `x = x'` and `α = α'` (`Justesen.encode_injOn`). So at most `V` of them have weight
at most `w`, where `V` is the volume of the Hamming ball of radius `w` in `𝔽₂^{2m}`, and the
others have weight more than `w`. A nonzero Reed–Solomon codeword has at least `N - k + 1`
nonzero symbols, so the binary codeword has weight at least `(N - k + 1 - V) (w + 1)`
(`Justesen.le_hammingNorm_encode`).

With `N = 2^m` points, `k = 2^{m-1}` and `w = m / 8`, the ball volume is at most `2^m / 4` for
`m ≥ 8` (`Justesen.four_mul_hammingBallCard_le`), and the Justesen code is a binary linear code of
length `n = 2 m 2^m`, dimension `n / 4` and distance at least `n / 64`
(`Justesen.exists_explicit_good`).

## References

* J. Justesen, *A class of constructive asymptotically good algebraic codes*, IEEE Trans. Inf.
  Theory 18, 652 (1972).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §10.3.
-/

open Finset Function Module

namespace Justesen

/-! ### Weights of block words -/

section Blocks

variable {ι P : Type*} [Fintype ι] [Fintype P] {A : Type*} [Zero A] [DecidableEq A]

/-- The weight of a word on `ι × P` is the sum of the weights of its blocks. -/
theorem hammingNorm_eq_sum (f : ι × P → A) :
    hammingNorm f = ∑ i, hammingNorm fun p => f (i, p) := by
  classical
  simp only [hammingNorm, card_filter]
  rw [Fintype.sum_prod_type]

omit [Fintype ι] in
/-- **Many distinct blocks are heavy.** If the blocks `v i` at the positions `i ∈ S` are pairwise
distinct, at most `V = #{u | wt u ≤ w}` of them have weight at most `w`, so their weights add up
to at least `(|S| - V) (w + 1)`. -/
theorem le_sum_hammingNorm [Fintype A] [DecidableEq P] (S : Finset ι) (v : ι → P → A)
    (hv : Set.InjOn v S) (w : ℕ) :
    (#S - #{u : P → A | hammingNorm u ≤ w}) * (w + 1) ≤ ∑ i ∈ S, hammingNorm (v i) := by
  classical
  set B := S.filter fun i => hammingNorm (v i) ≤ w
  have hB : #B ≤ #{u : P → A | hammingNorm u ≤ w} :=
    card_le_card_of_injOn v (fun i hi => by
      simp only [coe_filter, Set.mem_ofPred_eq, B] at hi
      simpa using hi.2) (hv.mono fun i hi => (mem_filter.1 hi).1)
  have hsplit := sum_filter_add_sum_filter_not S (fun i => hammingNorm (v i) ≤ w)
    fun i => hammingNorm (v i)
  have hgood : (#S - #B) * (w + 1) ≤ ∑ i ∈ S with ¬ hammingNorm (v i) ≤ w, hammingNorm (v i) := by
    have hc : #B + #{i ∈ S | ¬ hammingNorm (v i) ≤ w} = #S :=
      card_filter_add_card_filter_not (s := S) (fun i => hammingNorm (v i) ≤ w)
    calc (#S - #B) * (w + 1) = ∑ i ∈ S with ¬ hammingNorm (v i) ≤ w, (w + 1) := by
          rw [sum_const, smul_eq_mul]; congr 1; omega
      _ ≤ ∑ i ∈ S with ¬ hammingNorm (v i) ≤ w, hammingNorm (v i) :=
          sum_le_sum fun i hi => by
            have := (mem_filter.1 hi).2
            omega
  have : (#S - #{u : P → A | hammingNorm u ≤ w}) * (w + 1) ≤ (#S - #B) * (w + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end Blocks

/-! ### The Justesen encoder -/

section Encoder

variable {K ι : Type*} [Field K] [Algebra F2 K] {m : ℕ}

/-- The Justesen encoder: the symbol `y i` becomes the `2 m` bits `(φ (y i), φ (α i * y i))`. -/
def encode (φ : K ≃ₗ[F2] (Fin m → F2)) (α : ι → K) :
    (ι → K) →ₗ[F2] (ι × Fin 2 × Fin m → F2) where
  toFun y q := φ (if q.2.1 = 0 then y q.1 else α q.1 * y q.1) q.2.2
  map_add' y z := by
    ext q
    simp only [Pi.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' c y := by
    ext q
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · simp
    · rw [mul_smul_comm, map_smul]; rfl

/-- The block of the encoding at position `i`. -/
def block (φ : K ≃ₗ[F2] (Fin m → F2)) (a x : K) : Fin 2 × Fin m → F2 :=
  fun p => φ (if p.1 = 0 then x else a * x) p.2

theorem encode_apply_block (φ : K ≃ₗ[F2] (Fin m → F2)) (α : ι → K) (y : ι → K) (i : ι) :
    (fun p => encode φ α y (i, p)) = block φ (α i) (y i) := rfl

theorem block_injective (φ : K ≃ₗ[F2] (Fin m → F2)) {a a' x x' : K} (hx : x ≠ 0)
    (h : block φ a x = block φ a' x') : x = x' ∧ a = a' := by
  have h0 : φ x = φ x' := funext fun j => congrFun h (0, j)
  have h1 : φ (a * x) = φ (a' * x') := funext fun j => congrFun h (1, j)
  have hxx := φ.injective h0
  subst hxx
  exact ⟨rfl, mul_right_cancel₀ hx (φ.injective h1)⟩

theorem encode_injective (φ : K ≃ₗ[F2] (Fin m → F2)) (α : ι → K) : Injective (encode φ α) := by
  intro y z h
  funext i
  exact φ.injective (funext fun j => congrFun h (i, 0, j))

/-- **The inner words at nonzero positions are pairwise distinct**, since the evaluation points
are. -/
theorem encode_injOn (φ : K ≃ₗ[F2] (Fin m → F2)) {α : ι → K} (hα : Injective α) (y : ι → K) :
    Set.InjOn (fun i => block φ (α i) (y i)) {i | y i ≠ 0} :=
  fun _ hi _ _ h => hα (block_injective φ hi h).2

end Encoder

/-! ### Justesen codes -/

section Code

variable {K ι : Type*} [Field K] [Algebra F2 K] [Fintype ι] {m : ℕ}

/-- The Justesen code: the Reed–Solomon code of dimension `k` with evaluation points `α`,
encoded symbol by symbol by `x ↦ (x, α i x)`. -/
noncomputable def code (φ : K ≃ₗ[F2] (Fin m → F2)) (α : ι → K) (k : ℕ) :
    LinearCode F2 (ι × Fin 2 × Fin m) :=
  ((reedSolomon α k).restrictScalars F2).map (encode φ α)

/-- **The dimension of a Justesen code** is `m k`. -/
theorem finrank_code [Finite K] (φ : K ≃ₗ[F2] (Fin m → F2)) {α : ι → K} (hα : Injective α) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : finrank F2 (code φ α k) = m * k := by
  have e1 := Submodule.equivMapOfInjective (encode φ α) (encode_injective φ α)
    ((reedSolomon α k).restrictScalars F2)
  have e2 := (Submodule.restrictScalarsEquiv F2 K (ι → K) (reedSolomon α k)).restrictScalars F2
  rw [code, ← e1.finrank_eq, e2.finrank_eq, ← Module.finrank_mul_finrank F2 K,
    φ.finrank_eq, finrank_fin_fun, finrank_reedSolomon hα hk]

/-- **The weight of a Justesen codeword.** A nonzero codeword has weight at least
`(N - k + 1 - V) (w + 1)` for every `w`, where `V` is the volume of the ball of radius `w` in
`𝔽₂^{2m}`. -/
theorem le_hammingNorm_encode (φ : K ≃ₗ[F2] (Fin m → F2)) {α : ι → K}
    (hα : Injective α) {k : ℕ} {y : ι → K} (hy : y ∈ reedSolomon α k) (hy0 : y ≠ 0) (w : ℕ) :
    (Fintype.card ι + 1 - k - hammingBallCard 2 (2 * m) w) * (w + 1) ≤
      hammingNorm (encode φ α y) := by
  classical
  set S : Finset ι := {i | y i ≠ 0}
  have hS : Fintype.card ι + 1 - k ≤ #S := by
    have := card_lt_hammingNorm_add_of_mem_reedSolomon hα hy hy0
    have hS : #S = hammingNorm y := rfl
    omega
  have hV : #{u : Fin 2 × Fin m → F2 | hammingNorm u ≤ w} = hammingBallCard 2 (2 * m) w := by
    rw [LinearCode.card_hammingNorm_le]
    simp
  have h := le_sum_hammingNorm S (fun i => block φ (α i) (y i))
    (fun a ha b hb hab => encode_injOn φ hα y (by simpa [S] using ha) (by simpa [S] using hb) hab)
    w
  rw [hV] at h
  rw [hammingNorm_eq_sum]
  calc (Fintype.card ι + 1 - k - hammingBallCard 2 (2 * m) w) * (w + 1)
      ≤ (#S - hammingBallCard 2 (2 * m) w) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ ∑ i ∈ S, hammingNorm (block φ (α i) (y i)) := h
    _ ≤ ∑ i, hammingNorm (block φ (α i) (y i)) := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ i, hammingNorm fun p => encode φ α y (i, p) := rfl

/-- **The distance of a Justesen code.** -/
theorem le_minDist_code (φ : K ≃ₗ[F2] (Fin m → F2)) {α : ι → K}
    (hα : Injective α) (k w : ℕ) :
    (((Fintype.card ι + 1 - k - hammingBallCard 2 (2 * m) w) * (w + 1) : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (code φ α k : Set (ι × Fin 2 × Fin m → F2)) := by
  rw [LinearCode.natCast_le_minDist_iff]
  intro x hx hx0
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
  exact le_hammingNorm_encode φ hα hy hy0 w

end Code

/-! ### The ball volume -/

/-- `8^n V ≤ 9^n 8^w` for the volume `V` of the binary Hamming ball of radius `w` in `𝔽₂^n`:
the inequality `∑_{j ≤ w} C(n, j) ≤ x^{-w} (1 + x)^n` at `x = 1/8`. -/
theorem pow_mul_hammingBallCard_le (n w : ℕ) : 8 ^ n * hammingBallCard 2 n w ≤ 9 ^ n * 8 ^ w := by
  have h9 : 9 ^ n = ∑ j ∈ range (n + 1), 8 ^ (n - j) * n.choose j := by
    rw [show 9 = 1 + 8 by rfl, add_pow]
    exact sum_congr rfl fun j _ => by simp only [one_pow, one_mul, Nat.cast_id]
  simp only [hammingBallCard, show 2 - 1 = 1 by rfl, one_pow, one_mul, mul_sum]
  calc ∑ j ∈ range (w + 1), 8 ^ n * n.choose j
      ≤ ∑ j ∈ range (w + 1), 8 ^ w * (8 ^ (n - j) * n.choose j) := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_range] at hj
        rcases le_or_gt j n with hjn | hjn
        · have : 8 ^ n ≤ 8 ^ w * 8 ^ (n - j) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          calc 8 ^ n * n.choose j ≤ 8 ^ w * 8 ^ (n - j) * n.choose j :=
                Nat.mul_le_mul_right _ this
            _ = _ := by ring
        · simp [Nat.choose_eq_zero_of_lt hjn]
    _ ≤ ∑ j ∈ range (n + 1), 8 ^ w * (8 ^ (n - j) * n.choose j) := by
        refine sum_le_sum_of_ne_zero fun j _ hj => ?_
        rw [mem_range, Nat.lt_succ_iff]
        by_contra hjn
        exact hj (by simp [Nat.choose_eq_zero_of_lt (not_le.1 hjn)])
    _ = 9 ^ n * 8 ^ w := by rw [← mul_sum, ← h9, mul_comm]

/-- For `m ≥ 8`, the ball of radius `m / 8` in `𝔽₂^{2m}` has at most `2^m / 4` points. -/
theorem four_mul_hammingBallCard_le {m : ℕ} (hm : 8 ≤ m) :
    4 * hammingBallCard 2 (2 * m) (m / 8) ≤ 2 ^ m := by
  set V := hammingBallCard 2 (2 * m) (m / 8)
  have h1 := pow_mul_hammingBallCard_le (2 * m) (m / 8)
  have h8 : (8 ^ (m / 8)) ^ 8 ≤ 8 ^ m := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self m 8)
  have key : (4 * 9 ^ (2 * m) * 8 ^ (m / 8)) ^ 8 ≤ (2 ^ m * 8 ^ (2 * m)) ^ 8 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 8 + j := ⟨m - 8, by omega⟩
    have e1 : (9 ^ (2 * (8 + j))) ^ 8 = (9 ^ 16) ^ (8 + j) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    have e2 : 2 ^ (8 + j) * 8 ^ (2 * (8 + j)) = 2 ^ (7 * (8 + j)) := by
      rw [show (8 : ℕ) ^ (2 * (8 + j)) = 2 ^ (3 * (2 * (8 + j))) by rw [pow_mul 2 3]; norm_num,
        ← pow_add]
      congr 1; ring
    calc (4 * 9 ^ (2 * (8 + j)) * 8 ^ ((8 + j) / 8)) ^ 8
        = 4 ^ 8 * (9 ^ 16) ^ (8 + j) * (8 ^ ((8 + j) / 8)) ^ 8 := by
          rw [mul_pow, mul_pow, e1]
      _ ≤ 4 ^ 8 * (9 ^ 16) ^ (8 + j) * 8 ^ (8 + j) := Nat.mul_le_mul_left _ h8
      _ = 4 ^ 8 * (9 ^ 16 * 8) ^ 8 * (9 ^ 16 * 8) ^ j := by
          rw [mul_assoc, ← mul_pow, pow_add, mul_assoc]
      _ ≤ (2 ^ 56) ^ 8 * (2 ^ 56) ^ j := by
          gcongr
          · norm_num
          · norm_num
      _ = (2 ^ (8 + j) * 8 ^ (2 * (8 + j))) ^ 8 := by
          rw [e2, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have key' := (Nat.pow_le_pow_iff_left (by norm_num : (8 : ℕ) ≠ 0)).1 key
  have hpos : 0 < 8 ^ (2 * m) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 8 ^ (2 * m) * (4 * V) = 4 * (8 ^ (2 * m) * V) := by ring
    _ ≤ 4 * (9 ^ (2 * m) * 8 ^ (m / 8)) := Nat.mul_le_mul_left _ h1
    _ = 4 * 9 ^ (2 * m) * 8 ^ (m / 8) := by ring
    _ ≤ 2 ^ m * 8 ^ (2 * m) := key'
    _ = 8 ^ (2 * m) * 2 ^ m := by ring

/-! ### The explicit family -/

section Explicit

variable {K : Type*} [Field K] [Fintype K] [Algebra F2 K] {m : ℕ}

/-- **Justesen codes are asymptotically good.** Over a field `K` with `2^m` elements, `m ≥ 8`,
the Justesen code with all of `K` as evaluation points and `k = 2^{m-1}` has length
`n = 2 m 2^m`, dimension `n / 4` and distance at least `2^{m-2} (m / 8 + 1) ≥ n / 64`. -/
theorem good (φ : K ≃ₗ[F2] (Fin m → F2)) (hK : Fintype.card K = 2 ^ m) (hm : 8 ≤ m) :
    Fintype.card (K × Fin 2 × Fin m) = 2 * m * 2 ^ m ∧
      4 * finrank F2 (code φ id (2 ^ (m - 1))) = Fintype.card (K × Fin 2 × Fin m) ∧
      ((2 ^ (m - 2) * (m / 8 + 1) : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (code φ id (2 ^ (m - 1)) : Set (K × Fin 2 × Fin m → F2)) ∧
      Fintype.card (K × Fin 2 × Fin m) ≤ 64 * (2 ^ (m - 2) * (m / 8 + 1)) := by
  have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hm2 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
  have hcard : Fintype.card (K × Fin 2 × Fin m) = 2 * m * 2 ^ m := by
    simp only [Fintype.card_prod, Fintype.card_fin, hK]; ring
  have hV := four_mul_hammingBallCard_le hm
  refine ⟨hcard, ?_, ?_, ?_⟩
  · rw [finrank_code φ injective_id (by rw [hK]; omega), hcard]
    rw [hm1]; ring
  · refine le_trans ?_ (le_minDist_code φ injective_id (2 ^ (m - 1)) (m / 8))
    rw [hK]
    exact_mod_cast Nat.mul_le_mul_right _ (by omega)
  · rw [hcard]
    have : m ≤ 8 * (m / 8 + 1) := by omega
    calc 2 * m * 2 ^ m ≤ 2 * (8 * (m / 8 + 1)) * 2 ^ m := by gcongr
      _ = 64 * (2 ^ (m - 2) * (m / 8 + 1)) := by rw [hm2]; ring

end Explicit

/-- **Explicit asymptotically good binary codes exist** (Justesen). For every `m ≥ 8` the
Justesen code over the Galois field with `2^m` elements is a binary linear code of length
`n = 2 m 2^m`, dimension `n / 4` and distance at least `n / 64`. -/
theorem exists_explicit_good {m : ℕ} (hm : 8 ≤ m) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F2 K)
      (φ : K ≃ₗ[F2] (Fin m → F2)),
      Fintype.card (K × Fin 2 × Fin m) = 2 * m * 2 ^ m ∧
      4 * finrank F2 (code φ id (2 ^ (m - 1))) = Fintype.card (K × Fin 2 × Fin m) ∧
      Fintype.card (K × Fin 2 × Fin m) ≤ 64 * (2 ^ (m - 2) * (m / 8 + 1)) ∧
      ((2 ^ (m - 2) * (m / 8 + 1) : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (code φ id (2 ^ (m - 1)) : Set (K × Fin 2 × Fin m → F2)) := by
  let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hm0 : m ≠ 0 := by omega
  have hfr : finrank F2 (GaloisField 2 m) = finrank F2 (Fin m → F2) := by
    rw [finrank_fin_fun]; exact GaloisField.finrank 2 hm0
  let φ : GaloisField 2 m ≃ₗ[F2] (Fin m → F2) := LinearEquiv.ofFinrankEq _ _ hfr
  have hK : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 m hm0
  obtain ⟨h1, h2, h3, h4⟩ := good φ hK hm
  exact ⟨GaloisField 2 m, inferInstance, inferInstance, inferInstance, φ, h1, h2, h4, h3⟩

end Justesen
