/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Smith's determinant

For `g : ℕ → R`, let `M` be the `n × n` matrix with `M_{ij} = ∑_{d ∣ gcd(i, j)} g(d)`
(rows and columns indexed by `1, …, n`). Writing `A_{ik} = [k ∣ i]`, which is lower
unitriangular, one has `M = A · diag(g) · Aᵀ`, so

* `divisorSum_det`: `det M = ∏_{k = 1}^n g(k)`;
* `smith`: **Smith's determinant** (1876): `det (gcd(i, j))_{i,j=1}^n = ∏_{k=1}^n φ(k)`.

## References
* H. J. S. Smith, *On the value of a certain arithmetical determinant*,
  Proc. London Math. Soc. 7 (1875–76).
-/

open Finset Matrix

namespace SmithDeterminant

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The divisibility matrix `A_{ik} = [k + 1 ∣ i + 1]`. -/
def A (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  fun i k => if (k : ℕ) + 1 ∣ (i : ℕ) + 1 then 1 else 0

theorem A_lowerTriangular : (A n R).IsLowerTriangular := by
  intro i k hik
  have hik' : (i : ℕ) < k := hik
  simp only [A]
  refine ite_eq_right_iff.mpr fun h => ?_
  exfalso
  have := Nat.le_of_dvd (Nat.succ_pos _) h
  omega

theorem det_A : (A n R).det = 1 := by
  rw [det_of_isLowerTriangular _ A_lowerTriangular]
  exact prod_eq_one fun i _ => by simp [A]

/-- The divisor-sum matrix `M_{ij} = ∑_{d ∣ gcd(i+1, j+1)} g(d)`. -/
def M (n : ℕ) (g : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => ∑ d ∈ ((i : ℕ) + 1).gcd ((j : ℕ) + 1) |>.divisors, g d

theorem M_eq (g : ℕ → R) :
    M n g = A n R * diagonal (fun k : Fin n => g ((k : ℕ) + 1)) * (A n R)ᵀ := by
  ext i j
  simp only [M, Matrix.mul_apply, diagonal, of_apply, transpose_apply, A]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, mul_one, one_mul, sum_ite_eq', mem_univ,
    ite_true]
  set G := ((i : ℕ) + 1).gcd ((j : ℕ) + 1)
  have hG0 : 0 < G := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have hGn : G ≤ n := (Nat.gcd_le_left _ (Nat.succ_pos _)).trans (by omega)
  have hfin : ∀ F : ℕ → R, ∑ k : Fin n, F ((k : ℕ) + 1) = ∑ d ∈ Ico 1 (n + 1), F d := by
    intro F
    rw [Fin.sum_univ_eq_sum_range (fun k => F (k + 1)), sum_Ico_eq_sum_range]
    simp [add_comm]
  symm
  refine (hfin fun d => if d ∣ (j : ℕ) + 1 then if d ∣ (i : ℕ) + 1 then g d else 0 else 0).trans ?_
  have hF : ∀ d, (if d ∣ (j : ℕ) + 1 then if d ∣ (i : ℕ) + 1 then g d else 0 else 0) =
      if d ∣ G then g d else 0 := by
    intro d
    by_cases hi : d ∣ (i : ℕ) + 1 <;> by_cases hj : d ∣ (j : ℕ) + 1 <;>
      simp [hi, hj, G, Nat.dvd_gcd_iff]
  rw [sum_congr rfl fun d _ => hF d, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨-, h⟩; exact ⟨h, hG0.ne'⟩
  · rintro ⟨h, -⟩
    have := Nat.le_of_dvd hG0 h
    have := Nat.pos_of_dvd_of_pos h hG0
    exact ⟨⟨by omega, by omega⟩, h⟩

/-- **Divisor-sum determinant**: `det (∑_{d ∣ gcd(i, j)} g(d))_{i,j=1}^n = ∏_{k=1}^n g(k)`. -/
theorem divisorSum_det (g : ℕ → R) : (M n g).det = ∏ k : Fin n, g ((k : ℕ) + 1) := by
  rw [M_eq, det_mul, det_mul, det_transpose, det_A, det_diagonal, one_mul, mul_one]

/-- **Smith's determinant**: `det (gcd(i, j))_{i,j=1}^n = ∏_{k=1}^n φ(k)`. -/
theorem smith (n : ℕ) :
    (Matrix.of fun i j : Fin n => ((((i : ℕ) + 1).gcd ((j : ℕ) + 1) : ℕ) : ℤ)).det =
      ∏ k : Fin n, (((k : ℕ) + 1).totient : ℤ) := by
  rw [← divisorSum_det (fun d => (d.totient : ℤ))]
  congr 1
  ext i j
  simp only [of_apply, M]
  rw [← Nat.cast_sum, Nat.sum_totient]

end SmithDeterminant
