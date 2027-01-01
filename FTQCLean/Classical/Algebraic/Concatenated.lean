/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Algebraic.Justesen
import FTQCLean.Classical.Bounds.HammingAndGilbertVarshamov

/-!
# Concatenated codes

Forney's concatenation: an outer code `C` over a field `K` of characteristic two, with symbols
written in binary by an injective `𝔽₂`-linear inner encoder `E : K → 𝔽₂^P`. If `C` has distance
`D` and every nonzero inner word has weight at least `d`, the concatenated binary code has
distance at least `D d` (`Concatenated.le_minDist`) and dimension `dim_𝔽₂ K ⋅ dim_K C`
(`Concatenated.finrank_concat`).

Taking a Reed–Solomon outer code over a field with `2^m` elements and a Gilbert–Varshamov inner
code of rate `1/2` gives the binary codes of the Zyablov construction: length `n = 2 m 2^m`,
dimension `n / 4` and distance at least `(2^{m-1} + 1)(m / 8 + 1) ≥ n / 32`, for every `m ≥ 1`
(`Concatenated.exists_zyablov`). Unlike the Justesen codes
(`FTQCLean.Classical.Algebraic.Justesen`), the inner code is found by search (in time `2^{O(m²)}`,
polynomial in `n`), not written down.

## References

* G. D. Forney, *Concatenated Codes*, MIT Press, 1966.
* V. V. Zyablov, *An estimate of the complexity of constructing binary linear cascade codes*,
  Probl. Inf. Transm. 7, 3 (1971).
-/

open Finset Function Module

namespace Concatenated

variable {K ι P : Type*} [Field K] [Algebra F2 K]

/-- The concatenated encoder: the symbol `y i` is written as the inner word `E (y i)`. -/
def encode (E : K →ₗ[F2] (P → F2)) : (ι → K) →ₗ[F2] (ι × P → F2) :=
  LinearMap.pi fun q => (LinearMap.proj q.2).comp (E.comp (LinearMap.proj q.1))

@[simp] theorem encode_apply (E : K →ₗ[F2] (P → F2)) (y : ι → K) (q : ι × P) :
    encode E y q = E (y q.1) q.2 := rfl

theorem encode_injective {E : K →ₗ[F2] (P → F2)} (hE : Injective E) :
    Injective (encode (ι := ι) E) := by
  intro y z h
  funext i
  exact hE (funext fun p => congrFun h (i, p))

/-- The concatenated code. -/
noncomputable def concat (C : LinearCode K ι) (E : K →ₗ[F2] (P → F2)) : LinearCode F2 (ι × P) :=
  (C.restrictScalars F2).map (encode E)

/-- **The dimension of a concatenated code** is `dim_𝔽₂ K ⋅ dim_K C`. -/
theorem finrank_concat [Finite K] [Finite ι] (C : LinearCode K ι) {E : K →ₗ[F2] (P → F2)}
    (hE : Injective E) : finrank F2 (concat C E) = finrank F2 K * finrank K C := by
  cases nonempty_fintype ι
  have e1 := Submodule.equivMapOfInjective (encode E) (encode_injective hE) (C.restrictScalars F2)
  have e2 := (Submodule.restrictScalarsEquiv F2 K (ι → K) C).restrictScalars F2
  rw [concat, ← e1.finrank_eq, e2.finrank_eq, Module.finrank_mul_finrank F2 K]

variable [Fintype ι] [Fintype P]

/-- **Weights multiply under concatenation.** -/
theorem mul_le_hammingNorm [DecidableEq K] {E : K →ₗ[F2] (P → F2)} {d : ℕ}
    (hE : ∀ x, x ≠ 0 → d ≤ hammingNorm (E x)) (y : ι → K) :
    hammingNorm y * d ≤ hammingNorm (encode E y) := by
  classical
  rw [Justesen.hammingNorm_eq_sum]
  calc hammingNorm y * d = ∑ _i ∈ ({i | y i ≠ 0} : Finset ι), d := by
        rw [sum_const, smul_eq_mul]; rfl
    _ ≤ ∑ i ∈ ({i | y i ≠ 0} : Finset ι), hammingNorm (E (y i)) :=
        sum_le_sum fun i hi => hE _ (mem_filter.1 hi).2
    _ ≤ ∑ i, hammingNorm (E (y i)) := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ i, hammingNorm fun p => encode E y (i, p) := rfl

/-- **The distance of a concatenated code** is at least the product of the outer distance and
the inner weight bound. -/
theorem le_minDist [DecidableEq K] {C : LinearCode K ι} {D : ℕ}
    (hC : ((D : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K))) {E : K →ₗ[F2] (P → F2)}
    {d : ℕ} (hE : ∀ x, x ≠ 0 → d ≤ hammingNorm (E x)) :
    ((D * d : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (concat C E : Set (ι × P → F2)) := by
  classical
  rw [LinearCode.natCast_le_minDist_iff] at hC ⊢
  intro x hx hx0
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
  exact (Nat.mul_le_mul_right d (hC y hy hy0)).trans (mul_le_hammingNorm hE y)

/-! ### Inner codes from the Gilbert–Varshamov bound -/

/-- **An inner encoder from a good code.** If `𝔽₂^P` contains a code of dimension
`dim_𝔽₂ K` and distance more than `d`, there is an injective inner encoder of `K` whose nonzero
words have weight more than `d`. -/
theorem exists_inner [Finite K] {d : ℕ} (C : LinearCode F2 P) (hCk : finrank F2 C = finrank F2 K)
    (hCd : ((d + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (P → F2))) :
    ∃ E : K →ₗ[F2] (P → F2), Injective E ∧ ∀ x, x ≠ 0 → d + 1 ≤ hammingNorm (E x) := by
  classical
  let e : K ≃ₗ[F2] C := LinearEquiv.ofFinrankEq _ _ hCk.symm
  refine ⟨C.subtype.comp e.toLinearMap, Subtype.val_injective.comp e.injective, fun x hx => ?_⟩
  rw [LinearCode.natCast_le_minDist_iff] at hCd
  exact hCd _ (e x).property fun h => hx (e.injective (Subtype.ext (by simpa using h)))

/-- The inner Gilbert–Varshamov code of rate `1/2`: in `𝔽₂^{2m}` there is a code of dimension `m`
and distance more than `m / 8`. -/
theorem exists_inner_gv (m : ℕ) :
    ∃ C : LinearCode F2 (Fin (2 * m)), finrank F2 C = m ∧
      ((m / 8 + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (Fin (2 * m) → F2)) := by
  refine LinearCode.gilbert_varshamov F2 (Fin (2 * m)) ?_
  simp only [ZMod.card, Fintype.card_fin]
  have h1 := Justesen.pow_mul_hammingBallCard_le (2 * m) (m / 8)
  have h8 : (8 ^ (m / 8)) ^ 8 ≤ 8 ^ m := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self m 8)
  have key : (9 ^ (2 * m) * 8 ^ (m / 8)) ^ 8 ≤ (2 ^ m * 8 ^ (2 * m)) ^ 8 := by
    have e1 : (9 ^ (2 * m)) ^ 8 = (9 ^ 16) ^ m := by rw [← pow_mul, ← pow_mul]; ring_nf
    have e2 : 2 ^ m * 8 ^ (2 * m) = 2 ^ (7 * m) := by
      rw [show (8 : ℕ) ^ (2 * m) = 2 ^ (3 * (2 * m)) by rw [pow_mul 2 3]; norm_num, ← pow_add]
      congr 1; ring
    calc (9 ^ (2 * m) * 8 ^ (m / 8)) ^ 8 = (9 ^ 16) ^ m * (8 ^ (m / 8)) ^ 8 := by
          rw [mul_pow, e1]
      _ ≤ (9 ^ 16) ^ m * 8 ^ m := Nat.mul_le_mul_left _ h8
      _ = (9 ^ 16 * 8) ^ m := by rw [mul_pow]
      _ ≤ (2 ^ 56) ^ m := Nat.pow_le_pow_left (by norm_num) m
      _ = (2 ^ m * 8 ^ (2 * m)) ^ 8 := by rw [e2, ← pow_mul, ← pow_mul]; congr 1; ring
  have key' := (Nat.pow_le_pow_iff_left (by norm_num : (8 : ℕ) ≠ 0)).1 key
  have hpos : 0 < 8 ^ (2 * m) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 8 ^ (2 * m) * (2 ^ m * hammingBallCard 2 (2 * m) (m / 8))
      = 2 ^ m * (8 ^ (2 * m) * hammingBallCard 2 (2 * m) (m / 8)) := by ring
    _ ≤ 2 ^ m * (9 ^ (2 * m) * 8 ^ (m / 8)) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ m * (2 ^ m * 8 ^ (2 * m)) := Nat.mul_le_mul_left _ key'
    _ = 8 ^ (2 * m) * 2 ^ (2 * m) := by ring

/-! ### The Zyablov construction -/

omit [Algebra F2 K] in
/-- The Reed–Solomon code of dimension `2^{m-1}` on all of a field with `2^m` elements has distance
at least `2^{m-1} + 1`. -/
theorem le_minDist_reedSolomon_half [Fintype K] [DecidableEq K] {m : ℕ}
    (hK : Fintype.card K = 2 ^ m) (hm : 1 ≤ m) :
    ((2 ^ (m - 1) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon (id : K → K) (2 ^ (m - 1)) : Set (K → K)) := by
  have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have h := minDist_reedSolomon (injective_id (α := K)) (Nat.one_le_two_pow (n := m - 1))
    (by rw [hK]; omega)
  refine (ENat.add_le_add_iff_right (ENat.natCast_ne_top (2 ^ (m - 1)))).1 ?_
  push_cast at h ⊢
  rw [h, hK, hm1]
  push_cast
  exact le_of_eq (by ring)

/-- The concatenation of the Reed–Solomon code of dimension `2^{m-1}` on a field with `2^m`
elements with an inner code of length `2 m` has rate `1/4`. -/
theorem four_mul_finrank_concat [Fintype K] {m : ℕ} (hK : Fintype.card K = 2 ^ m) (hm : 1 ≤ m)
    (hKm : finrank F2 K = m) {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 2 * m)
    {E : K →ₗ[F2] (ι → F2)} (hE : Injective E) :
    4 * finrank F2 (concat (reedSolomon id (2 ^ (m - 1))) E) = Fintype.card (K × ι) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [finrank_concat _ hE, hKm, finrank_reedSolomon injective_id (by rw [hK]; gcongr; omega),
    Fintype.card_prod, hK, hι, Nat.add_sub_cancel]
  ring

/-- **Concatenated Reed–Solomon codes with Gilbert–Varshamov inner codes.** Over a field `K`
with `2^m` elements, `m ≥ 1`, there is an injective inner encoder `E : K → 𝔽₂^{2m}` such that
the concatenation of the Reed–Solomon code of dimension `2^{m-1}` on all of `K` with `E` has
length `n = 2 m 2^m`, dimension `n / 4` and distance at least `(2^{m-1} + 1)(m / 8 + 1)`, which
is at least `n / 32`. -/
theorem exists_zyablov [Fintype K] {m : ℕ} (hK : Fintype.card K = 2 ^ m) (hm : 1 ≤ m)
    (hKm : finrank F2 K = m) :
    ∃ E : K →ₗ[F2] (Fin (2 * m) → F2), Injective E ∧
      Fintype.card (K × Fin (2 * m)) = 2 * m * 2 ^ m ∧
      4 * finrank F2 (concat (reedSolomon id (2 ^ (m - 1))) E) =
        Fintype.card (K × Fin (2 * m)) ∧
      (((2 ^ (m - 1) + 1) * (m / 8 + 1) : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (concat (reedSolomon id (2 ^ (m - 1))) E :
          Set (K × Fin (2 * m) → F2)) ∧
      Fintype.card (K × Fin (2 * m)) ≤ 32 * ((2 ^ (m - 1) + 1) * (m / 8 + 1)) := by
  classical
  obtain ⟨C, hCk, hCd⟩ := exists_inner_gv m
  obtain ⟨E, hE, hEw⟩ := exists_inner C (hCk.trans hKm.symm) hCd
  have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcard : Fintype.card (K × Fin (2 * m)) = 2 * m * 2 ^ m := by
    simp only [Fintype.card_prod, Fintype.card_fin, hK]; ring
  refine ⟨E, hE, hcard, four_mul_finrank_concat hK hm hKm (Fintype.card_fin _) hE, ?_, ?_⟩
  · exact le_minDist (le_minDist_reedSolomon_half hK hm) hEw
  · rw [hcard]
    have : m ≤ 8 * (m / 8 + 1) := by omega
    calc 2 * m * 2 ^ m ≤ 2 * (8 * (m / 8 + 1)) * (2 * 2 ^ (m - 1)) := by rw [← hm1]; gcongr
      _ ≤ 32 * ((2 ^ (m - 1) + 1) * (m / 8 + 1)) := by nlinarith

end Concatenated
