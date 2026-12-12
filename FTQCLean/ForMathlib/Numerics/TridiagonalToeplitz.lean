/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Spectrum of symmetric tridiagonal Toeplitz matrices

`T = a·I + b·(S + Sᵀ)` on `Fin n`, with `S` the shift, is the matrix with `a` on the diagonal
and `b` on the two adjacent diagonals (for `a = 2, b = -1` this is the Dirichlet discrete
Laplacian). With `θₖ = kπ/(n+1)` the vectors `vₖ(j) = sin((j+1)θₖ)` satisfy

`T vₖ = (a + 2b cos θₖ) vₖ`, `k = 1, …, n`.

* `mulVec_sineVec` : the eigen-equation.
* `sineVec_ne_zero` : the eigenvectors are nonzero.
* `eigenvalue_injective` : for `b ≠ 0` the `n` eigenvalues are distinct.
* `sineVec_orthogonal` : distinct sine vectors are orthogonal (discrete sine transform).
-/

open Matrix Real Finset

namespace TridiagonalToeplitz

variable {n : ℕ}

/-- The upper shift `S i j = [j = i + 1]`. -/
def shift (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j then 1 else 0

/-- The symmetric tridiagonal Toeplitz matrix `a·I + b·(S + Sᵀ)`. -/
noncomputable def T (n : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  a • 1 + b • (shift n + (shift n)ᵀ)

lemma T_transpose (a b : ℝ) : (T n a b)ᵀ = T n a b := by
  simp only [T, transpose_add, transpose_smul, transpose_one, transpose_transpose]
  rw [add_comm ((shift n)ᵀ)]

lemma shift_mulVec (f : ℕ → ℝ) (hf : f (n + 1) = 0) (i : Fin n) :
    (shift n *ᵥ fun j : Fin n => f (j + 1)) i = f (i + 2) := by
  simp only [mulVec, dotProduct, shift, of_apply, ite_mul, one_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) + 1 = j then f (j + 1) else 0)]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · have : (i : ℕ) + 1 = n := by simp at h; omega
    rw [← this] at hf; exact hf.symm

lemma shiftT_mulVec (f : ℕ → ℝ) (hf : f 0 = 0) (i : Fin n) :
    ((shift n)ᵀ *ᵥ fun j : Fin n => f (j + 1)) i = f i := by
  simp only [mulVec, dotProduct, transpose_apply, shift, of_apply, ite_mul, one_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j + 1 = (i : ℕ) then f (j + 1) else 0)]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · rw [h0, hf]
    exact sum_eq_zero fun j _ => by rw [ite_eq_right_iff]; intro h; omega
  · rw [sum_eq_single ((i : ℕ) - 1)]
    · rw [show (i : ℕ) - 1 + 1 = i by omega]; simp
    · intro j _ hj; rw [ite_eq_right_iff]; intro h; omega
    · intro h; simp at h; omega

/-- `θₖ = kπ/(n+1)`. -/
noncomputable def θ (n k : ℕ) : ℝ := k * π / (n + 1)

/-- The sine vector `vₖ(j) = sin((j+1)θₖ)`. -/
noncomputable def sineVec (n k : ℕ) : Fin n → ℝ := fun j => sin ((j + 1 : ℕ) * θ n k)

/-- The eigenvalue `a + 2b cos θₖ`. -/
noncomputable def eigenvalue (n : ℕ) (a b : ℝ) (k : ℕ) : ℝ := a + 2 * b * cos (θ n k)

lemma sin_boundary (k : ℕ) : sin ((n + 1 : ℕ) * θ n k) = 0 := by
  have : ((n + 1 : ℕ) : ℝ) * θ n k = k * π := by
    simp only [θ]; push_cast; field_simp
  rw [this, sin_nat_mul_pi]

/-- **Eigen-equation** `T vₖ = (a + 2b cos θₖ) vₖ`. -/
theorem mulVec_sineVec (a b : ℝ) (k : ℕ) :
    T n a b *ᵥ sineVec n k = eigenvalue n a b k • sineVec n k := by
  funext i
  have h1 : (shift n *ᵥ sineVec n k) i = _ :=
    shift_mulVec (fun m : ℕ => sin (m * θ n k)) (sin_boundary k) i
  have h2 : ((shift n)ᵀ *ᵥ sineVec n k) i = _ :=
    shiftT_mulVec (n := n) (fun m : ℕ => sin (m * θ n k)) (by simp) i
  simp only [T, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [h1, h2]
  simp only [sineVec]
  simp only [eigenvalue]
  have key : sin ((i : ℕ) * θ n k) + sin (((i : ℕ) + 2 : ℕ) * θ n k) =
      2 * cos (θ n k) * sin (((i : ℕ) + 1 : ℕ) * θ n k) := by
    have e1 : ((i : ℕ) : ℝ) * θ n k = ((i : ℕ) + 1 : ℕ) * θ n k - θ n k := by push_cast; ring
    have e2 : (((i : ℕ) + 2 : ℕ) : ℝ) * θ n k = ((i : ℕ) + 1 : ℕ) * θ n k + θ n k := by
      push_cast; ring
    rw [e1, e2, sin_sub, sin_add]; ring
  linear_combination b * key

lemma sineVec_ne_zero (hn : 0 < n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : sineVec n k ≠ 0 := by
  intro h
  have := congrFun h ⟨0, hn⟩
  simp only [sineVec, Pi.zero_apply, zero_add, Nat.cast_one, one_mul] at this
  have hpos : 0 < θ n k := by
    simp only [θ]; apply div_pos (mul_pos (by exact_mod_cast hk1) pi_pos); positivity
  have hlt : θ n k < π := by
    simp only [θ]
    rw [div_lt_iff₀ (by positivity)]
    have : (k : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le hkn
    nlinarith [pi_pos]
  exact (sin_pos_of_pos_of_lt_pi hpos hlt).ne' (by simpa using this)

lemma θ_mem {k : ℕ} (hk : k ≤ n) : θ n k ∈ Set.Icc 0 π := by
  simp only [θ, Set.mem_Icc]
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    have : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk.trans (Nat.le_succ n)
    nlinarith [pi_pos]

/-- For `b ≠ 0` the eigenvalues `a + 2b cos θₖ`, `0 ≤ k ≤ n`, are pairwise distinct. -/
theorem eigenvalue_injective {a b : ℝ} (hb : b ≠ 0) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n)
    (h : eigenvalue n a b k = eigenvalue n a b l) : k = l := by
  simp only [eigenvalue] at h
  have hc : cos (θ n k) = cos (θ n l) := by
    have : 2 * b * (cos (θ n k) - cos (θ n l)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (by simpa using hb)
    · linarith
  have := injOn_cos (θ_mem hk) (θ_mem hl) hc
  simp only [θ] at this
  have hpos : (0 : ℝ) < n + 1 := by positivity
  field_simp at this
  exact_mod_cast this

/-- **Orthogonality of the discrete sine basis.** -/
theorem sineVec_orthogonal {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k ≠ l) :
    sineVec n k ⬝ᵥ sineVec n l = 0 := by
  have hA := mulVec_sineVec (n := n) 0 1 k
  have hB := mulVec_sineVec (n := n) 0 1 l
  have hsym : (T n 0 1 *ᵥ sineVec n k) ⬝ᵥ sineVec n l =
      sineVec n k ⬝ᵥ (T n 0 1 *ᵥ sineVec n l) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, T_transpose]
  rw [hA, hB, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsym
  have hne : eigenvalue n 0 1 k ≠ eigenvalue n 0 1 l := fun h =>
    hkl (eigenvalue_injective one_ne_zero hk hl h)
  have : (eigenvalue n 0 1 k - eigenvalue n 0 1 l) * (sineVec n k ⬝ᵥ sineVec n l) = 0 := by
    linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

end TridiagonalToeplitz
