/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Spectra of paths and cycles

* `path_eigen`: for the path `Pₙ` and `1 ≤ k ≤ n`, the vector
  `v_j = sin(π k (j + 1)/(n + 1))`
  is a nonzero eigenvector of the adjacency matrix with eigenvalue `2 cos(π k/(n + 1))`;
* `cycle_eigen`: for the cycle `C_N` (`N ≥ 3`) and every `k` and phase `ψ`, the vector
  `v_j = cos(2π k j/N + ψ)` satisfies `A v = 2 cos(2π k/N) v`.

These are the `n` distinct eigenvalues `2cos(πk/(n+1))` of `Pₙ` and the eigenvalues
`2cos(2πk/N)` of `C_N` (the cycle is a circulant graph, diagonalised by the discrete Fourier
transform). For the Laplacian `L = 2I - A` of the cycle they give `2 - 2cos(2πk/N) =
4 sin²(πk/N)`, so the algebraic connectivity of `C_N` is `4 sin²(π/N) ~ 4π²/N²`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), §1.4.
-/

open Finset Real Matrix

namespace PathCycleSpectrum

/-- `sin(x - θ) + sin(x + θ) = 2 cos θ sin x`. -/
lemma sin_sub_add_sin_add (x θ : ℝ) : sin (x - θ) + sin (x + θ) = 2 * cos θ * sin x := by
  rw [sin_sub, sin_add]; ring

/-- `cos(x - θ) + cos(x + θ) = 2 cos θ cos x`. -/
lemma cos_sub_add_cos_add (x θ : ℝ) : cos (x - θ) + cos (x + θ) = 2 * cos θ * cos x := by
  rw [cos_sub, cos_add]; ring

section Path

variable {n : ℕ}

/-- The sine eigenvector of the path, indexed by `m = j + 1 ∈ {1, …, n}`. -/
noncomputable def s (n k m : ℕ) : ℝ := sin (π * k * m / (n + 1))

lemma s_zero (n k : ℕ) : s n k 0 = 0 := by simp [s]

lemma s_end (n k : ℕ) : s n k (n + 1) = 0 := by
  simp only [s]
  rw [show π * k * ((n + 1 : ℕ) : ℝ) / (n + 1) = (k : ℝ) * π by push_cast; field_simp]
  exact sin_nat_mul_pi k

lemma s_rec (n k m : ℕ) :
    s n k m + s n k (m + 2) = 2 * cos (π * k / (n + 1)) * s n k (m + 1) := by
  simp only [s]
  rw [← sin_sub_add_sin_add]
  congr 2 <;> push_cast <;> ring

/-- **Spectrum of the path**: `A v = 2 cos(πk/(n+1)) v` for `v_j = sin(πk(j+1)/(n+1))`. -/
theorem path_eigen (k : ℕ) :
    (SimpleGraph.pathGraph n).adjMatrix ℝ *ᵥ (fun j : Fin n => s n k (j + 1)) =
      fun j : Fin n => 2 * cos (π * k / (n + 1)) * s n k (j + 1) := by
  classical
  funext j
  simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj,
    ite_mul, one_mul, zero_mul]
  have hsplit : ∀ i : Fin n,
      (if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then s n k (i + 1) else 0) =
      (if (j : ℕ) + 1 = i then s n k (i + 1) else 0) +
        (if (i : ℕ) + 1 = j then s n k (i + 1) else 0) := fun i => by
    by_cases h1 : (j : ℕ) + 1 = i <;> by_cases h2 : (i : ℕ) + 1 = j <;> simp [h1, h2]
    all_goals omega
  rw [sum_congr rfl fun i _ => hsplit i, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => if (j : ℕ) + 1 = i then s n k (i + 1) else 0),
    Fin.sum_univ_eq_sum_range (fun i => if i + 1 = (j : ℕ) then s n k (i + 1) else 0)]
  rw [sum_ite_eq]
  have e2 : ∑ i ∈ range n, (if i + 1 = (j : ℕ) then s n k (i + 1) else 0) = s n k j := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · rw [h0, s_zero]
      exact sum_eq_zero fun i _ => by simp
    · rw [sum_eq_single ((j : ℕ) - 1)]
      · simp only [show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte]
      · intro i _ hi; simp only [show i + 1 ≠ (j : ℕ) by omega, ↓reduceIte]
      · intro h; exact absurd (mem_range.2 (by omega)) h
  rw [e2]
  have e1 : (if (j : ℕ) + 1 ∈ range n then s n k ((j : ℕ) + 1 + 1) else 0) =
      s n k ((j : ℕ) + 2) := by
    split_ifs with h
    · rfl
    · have : (j : ℕ) + 2 = n + 1 := by have := j.2; rw [mem_range] at h; omega
      rw [this, s_end]
  rw [e1, ← s_rec]
  ring

/-- The sine eigenvectors are nonzero for `1 ≤ k ≤ n`. -/
theorem path_eigenvector_ne_zero {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    (fun j : Fin n => s n k (j + 1)) ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [Pi.zero_apply, zero_add, s, Nat.cast_one, mul_one] at h0
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkn' : (k : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le hkn
  have := sin_pos_of_pos_of_lt_pi (x := π * k / (n + 1)) (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos])
  linarith

/-- The `n` eigenvalues `2 cos(πk/(n+1))`, `1 ≤ k ≤ n`, are pairwise distinct, so they are the
whole spectrum of `Pₙ`. -/
theorem path_eigenvalue_injective {k₁ k₂ : ℕ} (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n)
    (h : 2 * cos (π * k₁ / (n + 1)) = 2 * cos (π * k₂ / (n + 1))) : k₁ = k₂ := by
  have hmem : ∀ k : ℕ, k ≤ n → π * k / (n + 1) ∈ Set.Icc 0 π := fun k hk => by
    have hk' : (k : ℝ) ≤ n + 1 := by exact_mod_cast Nat.le_succ_of_le hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
  have := injOn_cos (hmem k₁ h₁) (hmem k₂ h₂) (by linarith)
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp at this
  exact_mod_cast this

end Path

section Cycle

/-- The cosine mode on `ℕ`. -/
noncomputable def c (N k : ℕ) (ψ : ℝ) (m : ℕ) : ℝ := cos (2 * π * k * m / N + ψ)

lemma c_mod {N : ℕ} (hN : 0 < N) (k : ℕ) (ψ : ℝ) (m : ℕ) :
    c N k ψ (m % N) = c N k ψ m := by
  simp only [c]
  have hm := Nat.mod_add_div m N
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  conv_rhs => rw [← hm]
  rw [show 2 * π * k * ((m % N + N * (m / N) : ℕ) : ℝ) / N + ψ =
      (2 * π * k * ((m % N : ℕ) : ℝ) / N + ψ) + ((k * (m / N) : ℕ) : ℝ) * (2 * π) by
    push_cast; field_simp; ring]
  rw [cos_add_nat_mul_two_pi]

lemma c_congr {N : ℕ} (hN : 0 < N) (k : ℕ) (ψ : ℝ) {a b : ℕ} (h : a % N = b % N) :
    c N k ψ a = c N k ψ b := by
  rw [← c_mod hN, h, c_mod hN]

lemma c_rec (N k : ℕ) (ψ : ℝ) (m : ℕ) :
    c N k ψ m + c N k ψ (m + 2) = 2 * cos (2 * π * k / N) * c N k ψ (m + 1) := by
  simp only [c]
  rw [← cos_sub_add_cos_add]
  congr 2 <;> push_cast <;> ring

/-- **Spectrum of the cycle**: `A v = 2 cos(2πk/N) v` for `v_j = cos(2πkj/N + ψ)`. -/
theorem cycle_eigen (n k : ℕ) (ψ : ℝ) :
    (SimpleGraph.cycleGraph (n + 3)).adjMatrix ℝ *ᵥ (fun j : Fin (n + 3) => c (n + 3) k ψ j) =
      fun j : Fin (n + 3) => 2 * cos (2 * π * k / ((n + 3 : ℕ) : ℝ)) * c (n + 3) k ψ j := by
  classical
  funext j
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  have hnb : (SimpleGraph.cycleGraph (n + 3)).neighborFinset j = {j - 1, j + 1} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
    rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet]
    simp
  have hne : j - 1 ≠ j + 1 := by
    intro h
    have h2 : (2 : Fin (n + 3)) = 0 := by
      have := congrArg (· + 1 - j) h
      rw [show j - 1 + 1 - j = 0 by abel, show j + 1 + 1 - j = 2 by abel] at this
      exact this.symm
    have := congrArg Fin.val h2
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [hnb, sum_pair hne]
  have hN : 0 < n + 3 := by omega
  set m := ((j - 1 : Fin (n + 3)) : ℕ)
  have hj : ((j : Fin (n + 3)) : ℕ) % (n + 3) = (m + 1) % (n + 3) := by
    have : j = (j - 1) + 1 := by abel
    conv_lhs => rw [this]
    rw [Fin.val_add, Fin.val_one, Nat.mod_mod]
  have hj1 : ((j + 1 : Fin (n + 3)) : ℕ) % (n + 3) = (m + 2) % (n + 3) := by
    have : j + 1 = (j - 1) + 1 + 1 := by abel
    have h1 : 1 % (n + 3) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [this, Fin.val_add, Fin.val_add, Fin.val_one, Nat.mod_mod,
      show m + 2 = (m + 1) + 1 from rfl, Nat.add_mod (m + 1) 1 (n + 3), h1]
  rw [c_congr hN k ψ hj, c_congr hN k ψ hj1, c_rec]

end Cycle

end PathCycleSpectrum
