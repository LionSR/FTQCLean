/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.InformationTheory.Hamming

/-!
# Hadamard matrices

A **Hadamard matrix** of order `n` is an `n × n` matrix `H` with entries `±1` and `H Hᵀ = n I`
(`Hadamard.IsHadamard`): its rows are pairwise orthogonal.

* **Order** (`Hadamard.four_dvd`). If `n ≥ 3` then `4 ∣ n`. For three rows `a, b, c` put
  `x_j = H_{aj} H_{bj}` and `y_j = H_{aj} H_{cj}`; then `∑ x = ∑ y = ∑ x y = 0`, so
  `n = ∑ (1 + x_j)(1 + y_j) = 4 #{j : x_j = y_j = 1}`.
* **Sylvester** (`Hadamard.IsHadamard.kronecker`, `Hadamard.exists_two_pow`). The Kronecker
  product of Hadamard matrices is Hadamard, so `[[1, 1], [1, -1]]` gives all orders `2^k`.
* **Paley** (`Hadamard.isHadamard_paley`). For a prime `p ≡ 3 (mod 4)` with quadratic character
  `χ`, the matrix of order `p + 1` with first row `1`, first column `(1, -1, …, -1)` and core
  `H_{xy} = 1` for `x = y`, `χ(y - x)` otherwise, is Hadamard. Orthogonality of two core rows is
  the Jacobi sum identity `∑_t χ(t) χ(t - a) = -1` for `a ≠ 0` (`Hadamard.sum_χ_mul_χ_sub`),
  together with `χ(-1) = -1`. This gives orders `4, 8, 12, 20, 24, 32, 44, 48, …`.
* **Hadamard codes** (`Hadamard.two_mul_hammingDist`). Two distinct rows, read as binary words,
  are at Hamming distance exactly `n / 2`.

## References

* J. J. Sylvester, *Thoughts on inverse orthogonal matrices*, Phil. Mag. 34 (1867).
* R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. 12 (1933).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §3.
-/

open Finset Matrix
open scoped Kronecker

namespace Hadamard

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Hadamard matrix: entries `±1` and pairwise orthogonal rows. -/
def IsHadamard (H : Matrix ι ι ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)

variable {H : Matrix ι ι ℤ}

theorem mul_self_eq_one (hH : IsHadamard H) (i j : ι) : H i j * H i j = 1 := by
  rcases hH.1 i j with h | h <;> rw [h] <;> norm_num

/-- **Distinct rows are orthogonal.** -/
theorem sum_mul_eq_zero (hH : IsHadamard H) {i k : ι} (hik : i ≠ k) :
    ∑ j, H i j * H k j = 0 := by
  have := congrFun (congrFun hH.2 i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, hik] using this

/-- **The order of a Hadamard matrix is `1`, `2` or a multiple of `4`.** -/
theorem four_dvd (hH : IsHadamard H) (hn : 3 ≤ Fintype.card ι) : 4 ∣ Fintype.card ι := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨s, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := 3)
      (by rwa [card_univ])
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hs.2
    exact ⟨a, b, c, hab, hac, hbc⟩
  set x : ι → ℤ := fun j => H a j * H b j
  set y : ι → ℤ := fun j => H a j * H c j
  have hx : ∑ j, x j = 0 := sum_mul_eq_zero hH hab
  have hy : ∑ j, y j = 0 := sum_mul_eq_zero hH hac
  have hxy : ∑ j, x j * y j = 0 := by
    rw [← sum_mul_eq_zero hH hbc]
    refine sum_congr rfl fun j _ => ?_
    have := mul_self_eq_one hH a j
    simp only [x, y]
    linear_combination (H b j * H c j) * this
  have hterm : ∀ j, (1 + x j) * (1 + y j) = if x j = 1 ∧ y j = 1 then 4 else 0 := by
    intro j
    have hx1 : x j = 1 ∨ x j = -1 := by
      rcases hH.1 a j with h | h <;> rcases hH.1 b j with h' | h' <;> simp [x, h, h']
    have hy1 : y j = 1 ∨ y j = -1 := by
      rcases hH.1 a j with h | h <;> rcases hH.1 c j with h' | h' <;> simp [y, h, h']
    rcases hx1 with h | h <;> rcases hy1 with h' | h' <;> simp [h, h']
  have hsum : ∑ j, (1 + x j) * (1 + y j) = Fintype.card ι := by
    have : ∀ j, (1 + x j) * (1 + y j) = 1 + x j + y j + x j * y j := fun j => by ring
    simp only [this, sum_add_distrib, hx, hy, hxy, sum_const, card_univ]
    simp
  simp only [hterm] at hsum
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hsum
  have : (Fintype.card ι : ℤ) = 4 * #(univ.filter fun j => x j = 1 ∧ y j = 1) := by
    rw [← hsum]
    ring
  exact ⟨_, by exact_mod_cast this⟩

/-! ### Sylvester's construction -/

/-- **The Kronecker product of Hadamard matrices is Hadamard.** -/
theorem IsHadamard.kronecker {κ : Type*} [Fintype κ] [DecidableEq κ] {K : Matrix κ κ ℤ}
    (hH : IsHadamard H) (hK : IsHadamard K) : IsHadamard (H ⊗ₖ K) := by
  refine ⟨fun ⟨i, k⟩ ⟨j, l⟩ => ?_, ?_⟩
  · simp only [kroneckerMap_apply]
    rcases hH.1 i j with h | h <;> rcases hK.1 k l with h' | h' <;> simp [h, h']
  · rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hH.2, hK.2, smul_kronecker,
      kronecker_smul, one_kronecker_one, smul_smul, Fintype.card_prod]
    push_cast
    rfl

/-- The `2 × 2` Hadamard matrix `[[1, 1], [1, -1]]`. -/
def H₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

theorem isHadamard_H₂ : IsHadamard H₂ := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [H₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H₂, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Sylvester: Hadamard matrices of every order `2^k`.** -/
theorem exists_two_pow (k : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (K : Matrix κ κ ℤ),
      Fintype.card κ = 2 ^ k ∧ IsHadamard K := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, 1, by simp, fun _ _ => Or.inl rfl, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨κ, _, _, K, hK, hKH⟩ := ih
    refine ⟨κ × Fin 2, inferInstance, inferInstance, K ⊗ₖ H₂, ?_, hKH.kronecker isHadamard_H₂⟩
    rw [Fintype.card_prod, hK, Fintype.card_fin, pow_succ]

/-! ### Paley's construction -/

section Paley

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character of `𝔽_p`, with values in `ℤ`. -/
noncomputable abbrev χ (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℤ := quadraticChar (ZMod p)

theorem ringChar_ne_two (hp : p % 4 = 3) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem χ_neg_one (hp : p % 4 = 3) : χ p (-1) = -1 := by
  rw [χ, quadraticChar_neg_one (ringChar_ne_two hp), ZMod.card]
  exact ZMod.χ₄_nat_three_mod_four hp

theorem χ_mul_self {t : ZMod p} (ht : t ≠ 0) : χ p t * χ p t = 1 := by
  rw [← sq]
  exact quadraticChar_sq_one ht

/-- **The Jacobi sum identity** `∑_t χ(t) χ(t - a) = -1` for `a ≠ 0`. -/
theorem sum_χ_mul_χ_sub (hp : p % 4 = 3) {a : ZMod p} (ha : a ≠ 0) :
    ∑ t, χ p t * χ p (t - a) = -1 := by
  have hJ : jacobiSum (χ p) (χ p) = 1 := by
    have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one (ringChar_ne_two hp))
    rw [MulChar.IsQuadratic.inv (quadraticChar_isQuadratic (F := ZMod p)), χ_neg_one hp,
      neg_neg] at h
    exact h
  rw [← Fintype.sum_bijective (a * ·) (mulLeft_bijective₀ a ha) (fun x => χ p a * χ p a *
    (χ p (-1) * (χ p x * χ p (1 - x)))) _ fun x => ?_]
  · rw [← mul_sum, ← mul_sum, ← jacobiSum, hJ, χ_mul_self ha, χ_neg_one hp]
    ring
  · rw [show a * x - a = a * ((-1) * (1 - x)) by ring, map_mul, map_mul, map_mul]
    ring

/-- The core entry `h(t) = 1` for `t = 0` and `χ(t)` otherwise, written `χ(t) + [t = 0]`. -/
noncomputable def h (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ := χ p t + if t = 0 then 1 else 0

theorem h_sq (t : ZMod p) : h p t * h p t = 1 := by
  by_cases ht : t = 0
  · simp [h, ht]
  · simp only [h, ht, ite_false, add_zero]
    exact χ_mul_self ht

theorem h_cases (t : ZMod p) : h p t = 1 ∨ h p t = -1 := by
  by_cases ht : t = 0
  · simp [h, ht]
  · simp only [h, ht, ite_false, add_zero]
    exact quadraticChar_dichotomy ht

theorem sum_h (hp : p % 4 = 3) (x : ZMod p) : ∑ y, h p (y - x) = 1 := by
  rw [Fintype.sum_equiv (Equiv.subRight x) (fun y => h p (y - x)) (h p) fun y => rfl]
  simp only [h, sum_add_distrib]
  rw [show ∑ x : ZMod p, χ p x = 0 from quadraticChar_sum_zero (ringChar_ne_two hp)]
  simp

theorem sum_h_mul_h (hp : p % 4 = 3) {x x' : ZMod p} (hxx : x ≠ x') :
    ∑ y, h p (y - x) * h p (y - x') = -1 := by
  set a := x' - x with ha_def
  have ha : a ≠ 0 := sub_ne_zero.2 (Ne.symm hxx)
  rw [Fintype.sum_equiv (Equiv.subRight x) (fun y => h p (y - x) * h p (y - x'))
    (fun t => h p t * h p (t - a)) fun y => by
    simp only [Equiv.subRight_apply, ha_def]
    ring_nf]
  simp only [h, mul_add, add_mul, sum_add_distrib]
  rw [sum_χ_mul_χ_sub hp ha]
  have e1 : ∑ t : ZMod p, χ p t * (if t - a = 0 then 1 else 0) = χ p a := by
    simp only [mul_ite, mul_one, mul_zero, sub_eq_zero]
    simp
  have e2 : ∑ t : ZMod p, (if t = 0 then (1 : ℤ) else 0) * χ p (t - a) = χ p (-a) := by
    simp only [ite_mul, one_mul, zero_mul]
    simp
  have e3 : ∑ t : ZMod p, (if t = 0 then (1 : ℤ) else 0) * (if t - a = 0 then 1 else 0) = 0 := by
    refine sum_eq_zero fun t _ => ?_
    by_cases ht : t = 0
    · simp [ht, ha]
    · simp [ht]
  rw [e1, e2, e3, show -a = (-1) * a by ring, map_mul, χ_neg_one hp]
  ring

/-- **Paley's Hadamard matrix** of order `p + 1`. -/
noncomputable def paley (p : ℕ) [Fact p.Prime] : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ
  | none, _ => 1
  | some _, none => -1
  | some x, some y => h p (y - x)

/-- **Paley's theorem:** for a prime `p ≡ 3 (mod 4)` there is a Hadamard matrix of order
`p + 1`. -/
theorem isHadamard_paley (hp : p % 4 = 3) : IsHadamard (paley p) := by
  refine ⟨fun i j => ?_, ?_⟩
  · rcases i with _ | x <;> rcases j with _ | y
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact h_cases _
  · ext i k
    rw [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply,
      Fintype.card_option, ZMod.card]
    rcases i with _ | x <;> rcases k with _ | x'
    · simp [paley, add_comm]
    · simp only [paley, transpose_apply, mul_neg, mul_one, one_mul, reduceCtorEq, ite_false,
        smul_zero]
      rw [sum_h hp]
      ring
    · simp only [paley, transpose_apply, mul_one, reduceCtorEq, ite_false,
        smul_zero]
      rw [sum_h hp]
      ring
    · simp only [paley, transpose_apply, neg_mul_neg, mul_one, Option.some.injEq]
      by_cases hxx : x = x'
      · subst hxx
        simp only [h_sq, sum_const, card_univ, ZMod.card, ite_true, smul_eq_mul, mul_one]
        push_cast
        ring
      · rw [sum_h_mul_h hp hxx]
        simp [hxx]

end Paley

/-! ### Hadamard codes -/

/-- A sign `±1` as a bit. -/
def bit (s : ℤ) : ZMod 2 := if s = 1 then 0 else 1

/-- **Distinct rows of a Hadamard matrix are at distance `n / 2`.** -/
theorem two_mul_hammingDist (hH : IsHadamard H) {i k : ι} (hik : i ≠ k) :
    2 * hammingDist (fun j => bit (H i j)) (fun j => bit (H k j)) = Fintype.card ι := by
  have hterm : ∀ j, H i j * H k j = 1 - 2 * (if bit (H i j) ≠ bit (H k j) then 1 else 0) := by
    intro j
    rcases hH.1 i j with h | h <;> rcases hH.1 k j with h' | h' <;> simp [h, h', bit]
  have h0 := sum_mul_eq_zero hH hik
  simp only [hterm, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at h0
  rw [hammingDist, card_filter]
  have : ((2 * ∑ j, if bit (H i j) ≠ bit (H k j) then 1 else 0 : ℕ) : ℤ) =
      (Fintype.card ι : ℤ) := by
    push_cast
    linarith
  exact_mod_cast this

end Hadamard
