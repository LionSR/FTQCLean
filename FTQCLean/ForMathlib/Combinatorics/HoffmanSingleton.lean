/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Module

/-!
# The Hoffman–Singleton theorem

A *Moore graph of diameter `2`* is a `k`-regular graph in which adjacent vertices have no common
neighbour and distinct non-adjacent vertices have exactly one (girth `5`, diameter `2`).

**Theorem** (`HoffmanSingleton.degree_mem`). A Moore graph of diameter `2` has `k² + 1` vertices
(`HoffmanSingleton.card_eq`) and degree `k ∈ {0, 1, 2, 3, 7, 57}`. The pentagon (`k = 2`), the
Petersen graph (`k = 3`) and the Hoffman–Singleton graph (`k = 7`) exist; `k = 57` is open.

**Proof** (traces of idempotents, avoiding eigenvalue multiplicities). The adjacency matrix
satisfies `A² + A - (k - 1) I = J` and `A J = J A = k J`. With `E = J / n` and `F = I - E`, the
matrix `M = 2 (A - k E) + F` satisfies `M² = (4k - 3) F` and `M F = F M = M`, and has trace
`k² - 2k` because `tr A = 0`. For `t = √(4k - 3)`, `R = M / t` is an involution on the range of
`F`, so `(F ± R) / 2` are idempotent and have natural-number traces (their ranks). Hence
`k² - 2k = t (r₊ - r₋)` with `r₊, r₋ ∈ ℕ`. Either `k² = 2k`, or `t` is rational, so `4k - 3 = s²`
for a natural number `s`; then `16 (k² - 2k) = s⁴ - 2 s² - 15` forces `s ∣ 15`, so
`s ∈ {1, 3, 5, 15}` and `k ∈ {1, 3, 7, 57}`.

## References

* A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res. Dev.
  4 (1960).
* C. Godsil and G. Royle, *Algebraic Graph Theory*, §5.8.
-/

open Finset Matrix SimpleGraph

namespace HoffmanSingleton

variable {V : Type*} [Fintype V]

/-- **The trace of an idempotent real matrix is a natural number** (its rank). -/
theorem exists_nat_trace_of_idem {P : Matrix V V ℝ} (h : P * P = P) : ∃ r : ℕ, P.trace = r := by
  classical
  have hf : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  exact ⟨_, by
    rw [← Matrix.trace_mulVecLin_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hf).trace]⟩

/-- The all-ones matrix. -/
def J : Matrix V V ℝ := of fun _ _ => 1

theorem J_mul_J : (J : Matrix V V ℝ) * J = (Fintype.card V : ℝ) • J := by
  ext i j; simp [J, Matrix.mul_apply]

theorem trace_J : (J : Matrix V V ℝ).trace = Fintype.card V := by
  simp [J, Matrix.trace]

variable (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}

theorem adj_mul_J (hreg : G.IsRegularOfDegree k) : G.adjMatrix ℝ * J = (k : ℝ) • J := by
  ext i j
  rw [adjMatrix_mul_apply]
  simp [J, hreg.degree_eq i]

theorem J_mul_adj (hreg : G.IsRegularOfDegree k) : J * G.adjMatrix ℝ = (k : ℝ) • J := by
  have := congrArg Matrix.transpose (adj_mul_J G hreg)
  rw [Matrix.transpose_mul, transpose_adjMatrix] at this
  have hJ : (J : Matrix V V ℝ)ᵀ = J := by ext i j; simp [J]
  rwa [hJ, Matrix.transpose_smul, hJ] at this

variable [DecidableEq V]

/-- `A² + A - (k - 1) I = J` for a Moore graph of diameter `2`. -/
theorem key (hreg : G.IsRegularOfDegree k)
    (hcommon : ∀ u v, u ≠ v →
      #(G.neighborFinset u ∩ G.neighborFinset v) = if G.Adj u v then 0 else 1) :
    G.adjMatrix ℝ * G.adjMatrix ℝ = J + ((k : ℝ) - 1) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [adjMatrix_mul_self_apply_self, hreg.degree_eq u]
    simp [J]
  · have h := hcommon u v huv
    have hA : (G.adjMatrix ℝ * G.adjMatrix ℝ) u v =
        #(G.neighborFinset u ∩ G.neighborFinset v) := by
      rw [adjMatrix_mul_apply]
      simp only [adjMatrix_apply, sum_boole]
      congr 2
      ext w
      simp [mem_neighborFinset, adj_comm]
    rw [hA, h]
    by_cases hadj : G.Adj u v <;> simp [J, hadj, Matrix.one_apply_ne huv]

/-- **A Moore graph of degree `k` and diameter `2` has `k² + 1` vertices.** -/
theorem card_eq [Nonempty V] (hreg : G.IsRegularOfDegree k)
    (hcommon : ∀ u v, u ≠ v →
      #(G.neighborFinset u ∩ G.neighborFinset v) = if G.Adj u v then 0 else 1) :
    Fintype.card V = k ^ 2 + 1 := by
  have h := congrArg (· * (J : Matrix V V ℝ)) (key G hreg hcommon)
  simp only [Matrix.mul_assoc, adj_mul_J G hreg, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.add_mul, J_mul_J, Matrix.smul_mul, Matrix.one_mul, smul_smul] at h
  obtain ⟨v⟩ := ‹Nonempty V›
  have := congrFun (congrFun h v) v
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, J, of_apply,
    smul_eq_mul, mul_one] at this
  have : (Fintype.card V : ℝ) = (k ^ 2 + 1 : ℕ) := by push_cast; linarith
  exact_mod_cast this

/-- **The Hoffman–Singleton theorem.** A Moore graph of diameter `2` has degree
`k ∈ {0, 1, 2, 3, 7, 57}`. -/
theorem degree_mem [Nonempty V] (hreg : G.IsRegularOfDegree k)
    (hcommon : ∀ u v, u ≠ v →
      #(G.neighborFinset u ∩ G.neighborFinset v) = if G.Adj u v then 0 else 1) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · exact Or.inl hk0
  have hn := card_eq G hreg hcommon
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn_def
  have hnR : n = (k : ℝ) ^ 2 + 1 := by rw [hn_def, hn]; push_cast; ring
  have hn0 : n ≠ 0 := by rw [hnR]; positivity
  set A := G.adjMatrix ℝ
  set E : Matrix V V ℝ := n⁻¹ • J
  have hJ : (J : Matrix V V ℝ) = n • E := by
    simp only [E, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hEE : E * E = E := by
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, J_mul_J, smul_smul, ← hn_def]
    rw [show n⁻¹ * (n⁻¹ * n) = n⁻¹ by field_simp]
  have hAJ : A * J = (k : ℝ) • J := adj_mul_J G hreg
  have hJA : J * A = (k : ℝ) • J := J_mul_adj G hreg
  have hAE : A * E = (k : ℝ) • E := by
    simp only [E, Matrix.mul_smul, hAJ, smul_smul, mul_comm]
  have hEA : E * A = (k : ℝ) • E := by
    simp only [E, Matrix.smul_mul, hJA, smul_smul, mul_comm]
  have hAA : A * A = n • E + ((k : ℝ) - 1) • (1 : Matrix V V ℝ) - A := by
    rw [key G hreg hcommon, hJ]
  set F : Matrix V V ℝ := 1 - E
  set M : Matrix V V ℝ := (2 : ℝ) • (A - (k : ℝ) • E) + F
  have hM2 : M * M = (4 * (k : ℝ) - 3) • F := by
    simp only [M, F, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAA, hAE, hEA, hEE]
    rw [hnR]
    module
  have hMF : M * F = M := by
    simp only [M, F, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, hAE, hEE]
    module
  have hFM : F * M = M := by
    simp only [M, F, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hEA, hEE]
    module
  have hFF : F * F = F := by
    simp only [F, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hEE]
    abel
  have htrE : E.trace = 1 := by
    simp only [E, Matrix.trace_smul, trace_J, smul_eq_mul, ← hn_def, inv_mul_cancel₀ hn0]
  have htrM : M.trace = (k : ℝ) ^ 2 - 2 * k := by
    simp only [M, F, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, A, trace_adjMatrix,
      htrE, Matrix.trace_one, smul_eq_mul, ← hn_def, hnR]
    ring
  -- the involution `R = M / t`
  set t := Real.sqrt (4 * k - 3)
  have h43 : (0 : ℝ) < 4 * k - 3 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have ht0 : 0 < t := Real.sqrt_pos.2 h43
  have ht2 : t ^ 2 = 4 * k - 3 := Real.sq_sqrt h43.le
  set R : Matrix V V ℝ := t⁻¹ • M
  have hRR : R * R = F := by
    simp only [R, Matrix.smul_mul, Matrix.mul_smul, hM2, smul_smul]
    rw [← ht2, show t⁻¹ * (t⁻¹ * t ^ 2) = 1 by field_simp, one_smul]
  have hRF : R * F = R := by simp only [R, Matrix.smul_mul, hMF]
  have hFR : F * R = R := by simp only [R, Matrix.mul_smul, hFM]
  have hP : ((1 / 2 : ℝ) • (F + R)) * ((1 / 2 : ℝ) • (F + R)) = (1 / 2 : ℝ) • (F + R) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, hFF, hRR,
      hRF, hFR]
    module
  have hQ : ((1 / 2 : ℝ) • (F - R)) * ((1 / 2 : ℝ) • (F - R)) = (1 / 2 : ℝ) • (F - R) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, hFF, hRR,
      hRF, hFR]
    module
  obtain ⟨r₁, hr₁⟩ := exists_nat_trace_of_idem hP
  obtain ⟨r₂, hr₂⟩ := exists_nat_trace_of_idem hQ
  have htrR : R.trace = r₁ - r₂ := by
    rw [← hr₁, ← hr₂]
    simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul]
    ring
  have hrel : (k : ℝ) ^ 2 - 2 * k = t * (r₁ - r₂) := by
    rw [← htrR, ← htrM]
    simp only [R, Matrix.trace_smul, smul_eq_mul]
    field_simp
  by_cases hr : (r₁ : ℝ) - r₂ = 0
  · rw [hr, mul_zero] at hrel
    have : (k : ℝ) * (k - 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inr (Or.inl (by
        have : (k : ℝ) = 2 := by linarith
        exact_mod_cast this)))
  -- `t` is rational, so `4k - 3` is a perfect square
  have htq : t = (((k : ℚ) ^ 2 - 2 * k) / ((r₁ : ℚ) - r₂) : ℚ) := by
    push_cast
    field_simp
    linarith
  have hsq : IsSquare (4 * k - 3) := by
    by_contra hns
    have hirr := irrational_sqrt_natCast_iff.2 hns
    have hcast : (((4 * k - 3 : ℕ)) : ℝ) = 4 * k - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hirr
    exact hirr.ne_rat _ htq
  obtain ⟨s, hs⟩ := hsq
  have hts : t = s := by
    have hcast : (4 * k - 3 : ℝ) = (s : ℝ) ^ 2 := by
      have : ((4 * k - 3 : ℕ) : ℝ) = ((s * s : ℕ) : ℝ) := by rw [hs]
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    simp only [t, hcast, Real.sqrt_sq (Nat.cast_nonneg s)]
  -- `s ∣ 15`
  rw [hts] at hrel
  have hint : (k : ℤ) ^ 2 - 2 * k = s * ((r₁ : ℤ) - r₂) := by
    have : ((k : ℤ) ^ 2 - 2 * k : ℤ) = ((s * ((r₁ : ℤ) - r₂) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have h4k : (4 * k : ℤ) = s ^ 2 + 3 := by
    have : 4 * k = s * s + 3 := by omega
    rw [sq]; exact_mod_cast this
  have hdvd : (s : ℤ) ∣ 15 := by
    refine ⟨s ^ 3 - 2 * s - 16 * ((r₁ : ℤ) - r₂), ?_⟩
    have : (16 : ℤ) * (k ^ 2 - 2 * k) = (4 * k) ^ 2 - 8 * (4 * k) := by ring
    rw [hint, h4k] at this
    linear_combination this
  have hdvd' : s ∣ 15 := by exact_mod_cast hdvd
  have hs15 : s ∈ Nat.divisors 15 := Nat.mem_divisors.2 ⟨hdvd', by norm_num⟩
  have hdiv : Nat.divisors 15 = {1, 3, 5, 15} := by decide
  rw [hdiv] at hs15
  simp only [mem_insert, mem_singleton] at hs15
  rcases hs15 with rfl | rfl | rfl | rfl <;> omega

end HoffmanSingleton
