/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Rat.Lemmas
import FTQCLean.Classical.Designs.Combinatorial
import Mathlib.Tactic.LinearCombination

/-!
# Symmetric designs: the Bruck–Ryser–Chowla theorem for even `v`

A `2`-`(v, k, λ)` design is **symmetric** if it has as many blocks as points. Its incidence
matrix `N` is then square, and `N Nᵀ = (k - λ) I + λ J` with `J` the all-ones matrix.

* **Determinant** (`SymmetricDesign.det_smul_one_add_smul_J`).
  `det (a I + b J) = a^{v-1} (a + v b)`, by the matrix determinant lemma applied to
  `I + (b / a) 𝟙 𝟙ᵀ`.
* **Matrix form** (`SymmetricDesign.isSquare_of_even`). If an integer matrix satisfies
  `N Nᵀ = n I + λ J` with `n + λ v = k²`, `n, k ≠ 0` and `v` even, then `n` is a perfect square:
  `(det N)² = n^{v-1} k²` with `v - 1` odd.
* **Bruck–Ryser–Chowla, even case** (`Designs.IsDesign.isSquare_of_symmetric`). In a symmetric
  `2`-`(v, k, λ)` design every point lies on `r = k` blocks, so `k (k - 1) = λ (v - 1)` and
  `n + λ v = k²` for `n = k - λ`. Hence for `v` even, `k - λ` is a perfect square.
  For example there is no symmetric `2`-`(22, 7, 2)` design (`SymmetricDesign.no_22_7_2`).
* **Dual design** (`Designs.IsDesign.card_inter_of_symmetric`). Any two blocks of a symmetric
  design meet in exactly `λ` points: `N` is invertible and commutes with `J`, so conjugating
  `N Nᵀ = n I + λ J` by `N` gives `Nᵀ N = n I + λ J` (`SymmetricDesign.transpose_mul_eq`).

## References

* M. Hall, *Combinatorial Theory*, 2nd ed., Wiley (1986), §10.3.
* S. Chowla and H. J. Ryser, *Combinatorial problems*, Canad. J. Math. 2 (1950).
-/

open Finset Matrix

namespace SymmetricDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The all-ones matrix. -/
def J (ι : Type*) (R : Type*) [One R] : Matrix ι ι R := of fun _ _ => 1

/-- **The determinant of `a I + b J`** is `a^{v-1} (a + v b)`. -/
theorem det_smul_one_add_smul_J {a b : ℚ} (ha : a ≠ 0) (hv : 1 ≤ Fintype.card ι) :
    det (a • (1 : Matrix ι ι ℚ) + b • J ι ℚ) =
      a ^ (Fintype.card ι - 1) * (a + Fintype.card ι * b) := by
  have hM : a • (1 : Matrix ι ι ℚ) + b • J ι ℚ =
      a • (1 + replicateCol Unit (fun _ : ι => b / a) *
        replicateRow Unit (fun _ : ι => (1 : ℚ))) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J, of_apply, Matrix.mul_apply,
      replicateCol_apply, replicateRow_apply, univ_unique, sum_singleton, mul_one]
    rw [mul_add, mul_div_cancel₀ _ ha]
  rw [hM, det_smul, det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, one_mul, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  field_simp

/-- **A matrix with `N Nᵀ = n I + λ J`, `n + λ v = k²` and `v` even has `n` a square.** -/
theorem isSquare_of_even {N : Matrix ι ι ℤ} {n lam k : ℤ}
    (hN : N * Nᵀ = n • (1 : Matrix ι ι ℤ) + lam • J ι ℤ) (hk : n + lam * Fintype.card ι = k ^ 2)
    (hn : n ≠ 0) (hk0 : k ≠ 0) (hv : Even (Fintype.card ι)) : IsSquare n := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero, add_zero] at hk
    exact ⟨k, by rw [hk, sq]⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = 2 * m + 2 := by
    obtain ⟨t, ht⟩ := hv
    exact ⟨t - 1, by omega⟩
  -- the determinant identity over `ℚ`
  have hdet := congrArg det hN
  rw [det_mul, det_transpose] at hdet
  have hcast := congrArg (Int.castRingHom ℚ) hdet
  rw [map_mul, RingHom.map_det, RingHom.map_det] at hcast
  have hmap : (Int.castRingHom ℚ).mapMatrix (n • (1 : Matrix ι ι ℤ) + lam • J ι ℤ) =
      (n : ℚ) • (1 : Matrix ι ι ℚ) + (lam : ℚ) • J ι ℚ := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, J, of_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  rw [hmap, det_smul_one_add_smul_J (by exact_mod_cast hn) (by omega)] at hcast
  set d : ℚ := ((Int.castRingHom ℚ).mapMatrix N).det
  have hk' : (n : ℚ) + Fintype.card ι * lam = k ^ 2 := by
    rw [mul_comm]
    exact_mod_cast hk
  rw [hk', hm, show 2 * m + 2 - 1 = 2 * m + 1 by omega] at hcast
  -- `d² = n (n^m k)²`
  have hc : ((n : ℚ) ^ m * k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hn)) (by exact_mod_cast hk0)
  have hsq : (n : ℚ) = (d / ((n : ℚ) ^ m * k)) * (d / ((n : ℚ) ^ m * k)) := by
    rw [div_mul_div_comm, hcast]
    field_simp
    ring
  exact Rat.isSquare_intCast_iff.1 ⟨_, hsq⟩

/-- There is no integer matrix of order `22` with `N Nᵀ = 5 I + 2 J`: `5` is not a square. -/
theorem not_isSquare_five : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨r, hr⟩
  have h1 : r.natAbs * r.natAbs = 5 := by
    have := congrArg Int.natAbs hr
    rw [Int.natAbs_mul] at this
    exact this.symm
  have h2 : r.natAbs ≤ 2 := by nlinarith
  interval_cases r.natAbs <;> omega

end SymmetricDesign

namespace SymmetricDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The dual of a symmetric design.** If `N` is invertible, commutes with `J` and satisfies
`N Nᵀ = n I + λ J`, then also `Nᵀ N = n I + λ J`: conjugate by `N`. -/
theorem transpose_mul_eq {K : Type*} [Field K] {N : Matrix ι ι K} {n lam : K}
    (hN : N * Nᵀ = n • (1 : Matrix ι ι K) + lam • J ι K) (hJ : J ι K * N = N * J ι K)
    (hdet : N.det ≠ 0) : Nᵀ * N = n • (1 : Matrix ι ι K) + lam • J ι K := by
  have hinv : N⁻¹ * N = 1 := nonsing_inv_mul N hdet.isUnit
  calc Nᵀ * N = N⁻¹ * (N * Nᵀ) * N := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    _ = N⁻¹ * (n • (1 : Matrix ι ι K) + lam • J ι K) * N := by rw [hN]
    _ = n • (N⁻¹ * N) + lam • (N⁻¹ * (J ι K * N)) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = n • (1 : Matrix ι ι K) + lam • (N⁻¹ * N * J ι K) := by
      rw [hJ, ← Matrix.mul_assoc, hinv]
    _ = _ := by rw [hinv, Matrix.one_mul]

end SymmetricDesign

namespace Designs

open SymmetricDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Incidence matrices of symmetric designs -/

section Incidence

variable (R : Type*) [CommRing R] {B : Finset (Finset ι)}

/-- The square incidence matrix `N_{x y} = [x ∈ e(y)]`, blocks labelled by points via `e`. -/
def incidence (e : ι ≃ {b // b ∈ B}) : Matrix ι ι R := of fun x y => if x ∈ (e y).val then 1 else 0

theorem incidence_mul_transpose_apply (e : ι ≃ {b // b ∈ B}) (x y : ι) :
    (incidence R e * (incidence R e)ᵀ) x y = (#(B.filter fun b => x ∈ b ∧ y ∈ b) : R) := by
  simp only [incidence, Matrix.mul_apply, transpose_apply, of_apply]
  rw [Fintype.sum_equiv e (fun z => (if x ∈ (e z).val then (1 : R) else 0) *
    if y ∈ (e z).val then 1 else 0) (fun b => (if x ∈ b.val then (1 : R) else 0) *
    if y ∈ b.val then 1 else 0) fun z => rfl,
    sum_coe_sort B (fun b => (if x ∈ b then (1 : R) else 0) * if y ∈ b then 1 else 0),
    card_filter]
  push_cast
  refine sum_congr rfl fun b _ => ?_
  by_cases hx : x ∈ b <;> by_cases hy : y ∈ b <;> simp [hx, hy]

theorem transpose_mul_incidence_apply (e : ι ≃ {b // b ∈ B}) (y y' : ι) :
    ((incidence R e)ᵀ * incidence R e) y y' = (#((e y).val ∩ (e y').val) : R) := by
  simp only [incidence, Matrix.mul_apply, transpose_apply, of_apply, ite_zero_mul_ite_zero,
    mul_one]
  rw [sum_boole]
  congr 2
  ext x
  simp

theorem J_mul_incidence_apply (e : ι ≃ {b // b ∈ B}) (x y : ι) :
    (J ι R * incidence R e) x y = (#(e y).val : R) := by
  simp only [incidence, J, Matrix.mul_apply, of_apply, one_mul]
  rw [sum_boole]
  congr 2
  ext z
  simp

theorem incidence_mul_J_apply (e : ι ≃ {b // b ∈ B}) (x y : ι) :
    (incidence R e * J ι R) x y = (#(B.filter (x ∈ ·)) : R) := by
  simp only [incidence, J, Matrix.mul_apply, of_apply, mul_one]
  rw [Fintype.sum_equiv e (fun z => if x ∈ (e z).val then (1 : R) else 0)
    (fun b => if x ∈ b.val then (1 : R) else 0) fun z => rfl,
    sum_coe_sort B (fun b => if x ∈ b then (1 : R) else 0), sum_boole]

end Incidence

/-- In a symmetric `2`-design with `k ≥ 2`, every point lies on exactly `k` blocks. -/
theorem IsDesign.rep_eq_of_symmetric {k lam : ℕ} {B : Finset (Finset ι)}
    (hB : IsDesign 2 k lam B) (hb : #B = Fintype.card ι) (hk : 2 ≤ k)
    (hpos : 0 < Fintype.card ι) (x : ι) : #(B.filter (x ∈ ·)) = k := by
  have hrep := hB.rep_mul
  have hsum := hB.card_mul_eq_sum
  obtain ⟨x₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 hpos
  have hall : ∀ x, #(B.filter (x ∈ ·)) = #(B.filter (x₀ ∈ ·)) := fun x =>
    Nat.eq_of_mul_eq_mul_right (show 0 < k - 1 by omega) ((hrep x).trans (hrep x₀).symm)
  rw [sum_congr rfl fun x _ => hall x, sum_const, card_univ, smul_eq_mul, hb] at hsum
  rw [hall x]
  exact (Nat.eq_of_mul_eq_mul_left hpos hsum).symm

/-- **`N Nᵀ = (k - λ) I + λ J`** for a symmetric `2`-design. -/
theorem IsDesign.incidence_mul_transpose (R : Type*) [CommRing R] {k lam : ℕ}
    {B : Finset (Finset ι)} (hB : IsDesign 2 k lam B) (hb : #B = Fintype.card ι) (hk : 2 ≤ k)
    (hpos : 0 < Fintype.card ι) (e : ι ≃ {b // b ∈ B}) :
    incidence R e * (incidence R e)ᵀ =
      ((k : R) - lam) • (1 : Matrix ι ι R) + (lam : R) • J ι R := by
  ext x y
  rw [incidence_mul_transpose_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [and_self, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, J,
      of_apply, smul_eq_mul, mul_one]
    rw [hB.rep_eq_of_symmetric hb hk hpos x]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy, J, of_apply,
      smul_eq_mul, mul_zero, zero_add, mul_one]
    rw [← hB.count {x, y} (card_pair hxy)]
    congr 2
    refine filter_congr fun b _ => ?_
    rw [insert_subset_iff, singleton_subset_iff]

omit [DecidableEq ι] in
theorem card_eq_card_coe {B : Finset (Finset ι)} (hb : #B = Fintype.card ι) :
    Fintype.card ι = Fintype.card {b // b ∈ B} := by
  rw [Fintype.card_coe, hb]

/-- **Bruck–Ryser–Chowla, even case.** A symmetric `2`-`(v, k, λ)` design (as many blocks as
points) with `λ < k`, `2 ≤ k` and `v > 0` even has `k - λ` a perfect square. -/
theorem IsDesign.isSquare_of_symmetric {k lam : ℕ} {B : Finset (Finset ι)}
    (hB : IsDesign 2 k lam B) (hb : #B = Fintype.card ι) (hk : 2 ≤ k) (hlk : lam < k)
    (hpos : 0 < Fintype.card ι) (hv : Even (Fintype.card ι)) : IsSquare ((k : ℤ) - lam) := by
  set v := Fintype.card ι with hv_def
  have hkk : k * (k - 1) = lam * (v - 1) := by
    obtain ⟨x₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 hpos
    have := hB.rep_mul x₀
    rwa [hB.rep_eq_of_symmetric hb hk hpos x₀] at this
  let e : ι ≃ {b // b ∈ B} := Fintype.equivOfCardEq (card_eq_card_coe hb)
  refine isSquare_of_even (hB.incidence_mul_transpose ℤ hb hk hpos e) (k := k) ?_ (by omega)
    (by omega) hv
  have : (k : ℤ) * (k - 1) = lam * (v - 1) := by
    have h1 : ((k * (k - 1) : ℕ) : ℤ) = ((lam * (v - 1) : ℕ) : ℤ) := by rw [hkk]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ v)] at h1
    exact h1
  rw [← hv_def]
  linear_combination -this

/-- **Any two blocks of a symmetric `2`-`(v, k, λ)` design meet in exactly `λ` points.** -/
theorem IsDesign.card_inter_of_symmetric {k lam : ℕ} {B : Finset (Finset ι)}
    (hB : IsDesign 2 k lam B) (hb : #B = Fintype.card ι) (hk : 2 ≤ k) (hlk : lam < k)
    (hpos : 0 < Fintype.card ι) {b b' : Finset ι} (hbB : b ∈ B) (hb'B : b' ∈ B) (hne : b ≠ b') :
    #(b ∩ b') = lam := by
  let e : ι ≃ {b // b ∈ B} := Fintype.equivOfCardEq (card_eq_card_coe hb)
  have hN := hB.incidence_mul_transpose ℚ hb hk hpos e
  have hJ : J ι ℚ * incidence ℚ e = incidence ℚ e * J ι ℚ := by
    ext x y
    rw [J_mul_incidence_apply, incidence_mul_J_apply, hB.card_eq _ (e y).property,
      hB.rep_eq_of_symmetric hb hk hpos x]
  have h1 : (0 : ℚ) < (k : ℚ) - lam := by
    have : (lam : ℚ) < k := by exact_mod_cast hlk
    linarith
  have hdet : (incidence ℚ e).det ≠ 0 := by
    intro h0
    have := congrArg det hN
    rw [det_mul, det_transpose, h0, zero_mul, det_smul_one_add_smul_J h1.ne' hpos] at this
    have h2 : (0 : ℚ) < (k : ℚ) - lam + Fintype.card ι * lam := by positivity
    exact absurd this.symm (mul_ne_zero (pow_ne_zero _ h1.ne') h2.ne')
  have hT := transpose_mul_eq hN hJ hdet
  have hentry := congrFun (congrFun hT (e.symm ⟨b, hbB⟩)) (e.symm ⟨b', hb'B⟩)
  rw [transpose_mul_incidence_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hentry
  have hne' : e.symm ⟨b, hbB⟩ ≠ e.symm ⟨b', hb'B⟩ := fun h =>
    hne (congrArg Subtype.val (e.symm.injective h))
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne', J, of_apply,
    smul_eq_mul, mul_zero, zero_add, mul_one] at hentry
  exact_mod_cast hentry

end Designs

namespace SymmetricDesign

/-- **There is no symmetric `2`-`(22, 7, 2)` design.** -/
theorem no_22_7_2 {ι : Type*} [Fintype ι] [DecidableEq ι] (hv : Fintype.card ι = 22)
    {B : Finset (Finset ι)} (hb : #B = 22) : ¬ Designs.IsDesign 2 7 2 B := by
  intro hB
  have := hB.isSquare_of_symmetric (by rw [hb, hv]) (by norm_num) (by norm_num)
    (by rw [hv]; norm_num) (by rw [hv]; decide)
  exact not_isSquare_five (by simpa using this)

end SymmetricDesign
