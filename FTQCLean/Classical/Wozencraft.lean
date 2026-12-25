/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Concatenated

/-!
# The Wozencraft ensemble

For a field `K` with `2^m` elements, identified with `𝔽₂^m` by `φ`, the Wozencraft ensemble is
the family of rate-`1/2` binary codes `C_a = {(x, a x) : x ∈ K}`, one for each `a ∈ K`. Every
word `(u, v) ≠ 0` lies in at most one of them (`Justesen.block_injective`). So if the Hamming
ball of radius `w` in `𝔽₂^{2m}` has fewer than `2^m` points, some `C_a` has no nonzero word of
weight at most `w` (`Wozencraft.exists_good`): the ensemble meets the Gilbert–Varshamov bound,
and a good member is found by trying the `2^m` values of `a`, in time polynomial in `2^m`,
instead of searching all `2^{m²}` generator matrices.

With such an inner code the concatenated Reed–Solomon code of the Zyablov construction
(`FTQCLean.Classical.Concatenated`) is constructed in polynomial time: length `n = 2 m 2^m`,
dimension `n / 4` and distance at least `(2^{m-1} + 1)(m / 8 + 1) ≥ n / 32`, for `m ≥ 8`
(`Wozencraft.exists_zyablov`).

## References

* J. L. Massey, *Threshold decoding*, MIT Press, 1963 (the Wozencraft ensemble).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §10.2.
-/

open Finset Function Module

namespace Wozencraft

variable {K : Type*} [Field K] [Algebra F2 K] {m : ℕ}

/-- The encoder `x ↦ (x, a x)` of the Wozencraft code `C_a`. -/
def encoder (φ : K ≃ₗ[F2] (Fin m → F2)) (a : K) : K →ₗ[F2] (Fin 2 × Fin m → F2) where
  toFun x := Justesen.block φ a x
  map_add' x y := by
    funext p
    simp only [Justesen.block, Pi.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' c x := by
    funext p
    simp only [Justesen.block, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · simp
    · rw [mul_smul_comm, map_smul]; rfl

theorem encoder_injective (φ : K ≃ₗ[F2] (Fin m → F2)) (a : K) : Injective (encoder φ a) := by
  intro x y h
  exact φ.injective (funext fun j => congrFun h (0, j))

/-- **The Wozencraft ensemble meets the Gilbert–Varshamov bound.** If the ball of radius `w` in
`𝔽₂^{2m}` has fewer than `|K|` points, some member `C_a` has every nonzero word of weight more
than `w`. -/
theorem exists_good [Fintype K] (φ : K ≃ₗ[F2] (Fin m → F2)) {w : ℕ}
    (h : hammingBallCard 2 (2 * m) w < Fintype.card K) :
    ∃ a : K, ∀ x, x ≠ 0 → w + 1 ≤ hammingNorm (encoder φ a x) := by
  classical
  by_contra hall
  push Not at hall
  choose X hX0 hXw using hall
  have hinj : Injective fun a => encoder φ a (X a) := by
    intro a a' h
    exact (Justesen.block_injective φ (hX0 a) h).2
  have hle : Fintype.card K ≤ #{u : Fin 2 × Fin m → F2 | hammingNorm u ≤ w} := by
    rw [← card_univ]
    refine card_le_card_of_injOn _ (fun a _ => ?_) hinj.injOn
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have := hXw a
    omega
  rw [LinearCode.card_hammingNorm_le] at hle
  simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin] at hle
  omega

/-- **The Zyablov construction in polynomial time.** Over a field `K` with `2^m` elements,
`m ≥ 8`, some member `C_a` of the Wozencraft ensemble (found among `2^m` candidates) is a good
inner code: the concatenation of the Reed–Solomon code of dimension `2^{m-1}` on all of `K` with
`x ↦ (x, a x)` has length `n = 2 m 2^m`, dimension `n / 4` and distance at least
`(2^{m-1} + 1)(m / 8 + 1) ≥ n / 32`. -/
theorem exists_zyablov [Fintype K] (φ : K ≃ₗ[F2] (Fin m → F2)) (hK : Fintype.card K = 2 ^ m)
    (hm : 8 ≤ m) :
    ∃ a : K, Fintype.card (K × (Fin 2 × Fin m)) = 2 * m * 2 ^ m ∧
      4 * finrank F2 (Concatenated.concat (reedSolomon id (2 ^ (m - 1))) (encoder φ a)) =
        Fintype.card (K × (Fin 2 × Fin m)) ∧
      (((2 ^ (m - 1) + 1) * (m / 8 + 1) : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (Concatenated.concat (reedSolomon id (2 ^ (m - 1)))
          (encoder φ a) : Set (K × (Fin 2 × Fin m) → F2)) := by
  classical
  have hV := Justesen.four_mul_hammingBallCard_le hm
  obtain ⟨a, ha⟩ := exists_good φ (w := m / 8) (by
    rw [hK]; have := Nat.one_le_two_pow (n := m); omega)
  have hKm : finrank F2 K = m := by rw [φ.finrank_eq, finrank_fin_fun]
  have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcard : Fintype.card (K × (Fin 2 × Fin m)) = 2 * m * 2 ^ m := by
    simp only [Fintype.card_prod, Fintype.card_fin, hK]; ring
  have hk1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hkn : 2 ^ (m - 1) ≤ Fintype.card K := by rw [hK]; omega
  refine ⟨a, hcard, ?_, ?_⟩
  · rw [Concatenated.finrank_concat _ (encoder_injective φ a), hKm,
      finrank_reedSolomon injective_id hkn, hcard, hm1]
    ring
  · refine Concatenated.le_minDist ?_ ha
    have hRS := minDist_reedSolomon (injective_id (α := K)) hk1 hkn
    have hne : ClassicalCode.minDist (↑(reedSolomon (id : K → K) (2 ^ (m - 1))) : Set (K → K))
        ≠ ⊤ := by
      intro h
      rw [h] at hRS
      simp only [top_add] at hRS
      have : (⊤ : ℕ∞) = ((Fintype.card K + 1 : ℕ) : ℕ∞) := by exact_mod_cast hRS
      exact ENat.top_ne_natCast _ this
    lift ClassicalCode.minDist (↑(reedSolomon (id : K → K) (2 ^ (m - 1))) : Set (K → K)) to ℕ
      using hne with D hDe
    rw [hK] at hRS
    have : D + 2 ^ (m - 1) = 2 ^ m + 1 := by exact_mod_cast hRS
    exact_mod_cast (by omega : 2 ^ (m - 1) + 1 ≤ D)

end Wozencraft
