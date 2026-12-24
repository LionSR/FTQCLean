/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Module

/-!
# The integrality condition for strongly regular graphs

Let `G` be a strongly regular graph with parameters `(n, k, ℓ, μ)` (Mathlib's
`SimpleGraph.IsSRGWith`), and put `Δ = (ℓ - μ)² + 4 (k - μ)`. The eigenvalues of `G` other than
`k` are `θ, τ = ((ℓ - μ) ± √Δ) / 2`, with multiplicities `f, g` satisfying `f + g = n - 1` and
`√Δ (f - g) = -(2k + (n - 1)(ℓ - μ))`.

**Theorem** (`SRGIntegrality.multiplicities`, `SRGIntegrality.integrality`). If `Δ > 0`, natural
numbers `f, g` with these two properties exist. Consequently either `2k + (n - 1)(ℓ - μ) = 0`
(the *conference graph* case, with `f = g`), or `Δ` is a perfect square, so that all the
eigenvalues are rational, hence integers; its root then divides `2k + (n - 1)(ℓ - μ)`
(`SRGIntegrality.exists_sq_eq_and_dvd`).

**Proof** (traces of idempotents, without diagonalisation).
With `A` the adjacency matrix, `E = J / n` and `F = I - E`, the identity
`A² = (k - μ) I + (ℓ - μ) A + μ J` and the parameter relation `k² = (k - μ) + (ℓ - μ) k + μ n`
show that `M = 2 (A - k E) - (ℓ - μ) F` satisfies `M² = Δ F` and `M F = F M = M`. Its trace is
`-(2k + (n - 1)(ℓ - μ))`. Hence `R = M / √Δ` is an involution on the range of `F`, `(F ± R) / 2`
are idempotents, and their traces `f, g` are natural numbers.

* `compl_adjMatrix`, `adj_mul_adj`, `param` (the parameter relation over `ℝ`);
* `multiplicities`, `exists_sq_eq_and_dvd`, `integrality`;
* `petersen_feasible`: the parameters `(10, 3, 0, 1)` give `Δ = 9`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §9.1.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, §10.2.
-/

open Finset Matrix SimpleGraph

namespace SRGIntegrality

section AllOnes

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

end AllOnes

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

theorem card_commonNeighbors_eq (u v : V) :
    Fintype.card (G.commonNeighbors u v) = #(G.neighborFinset u ∩ G.neighborFinset v) :=
  Fintype.card_of_finset' _ fun w => by simp [mem_commonNeighbors]

omit [Fintype V] in
theorem compl_adjMatrix : Gᶜ.adjMatrix ℝ = J - 1 - G.adjMatrix ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [J]
  · by_cases h : G.Adj u v <;> simp [J, adjMatrix_apply, huv, h, Matrix.one_apply_ne huv]

/-- `A² = (k - μ) I + (ℓ - μ) A + μ J`. -/
theorem adj_mul_adj (h : G.IsSRGWith n k ℓ μ) :
    G.adjMatrix ℝ * G.adjMatrix ℝ =
      ((k : ℝ) - μ) • (1 : Matrix V V ℝ) + ((ℓ : ℝ) - μ) • G.adjMatrix ℝ + (μ : ℝ) • J := by
  have := h.matrix_eq (α := ℝ)
  rw [sq, compl_adjMatrix] at this
  rw [this]
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  module

omit [DecidableEq V] in
/-- The parameter relation `k² = (k - μ) + (ℓ - μ) k + μ n`. -/
theorem param [Nonempty V] (h : G.IsSRGWith n k ℓ μ) :
    (k : ℝ) ^ 2 = ((k : ℝ) - μ) + ((ℓ : ℝ) - μ) * k + μ * n := by
  classical
  have h1 := congrArg (· * (J : Matrix V V ℝ)) (adj_mul_adj h)
  simp only [Matrix.mul_assoc, adj_mul_J G h.regular, Matrix.mul_smul, Matrix.add_mul,
    J_mul_J, Matrix.smul_mul, Matrix.one_mul, smul_smul] at h1
  obtain ⟨v⟩ := ‹Nonempty V›
  have := congrFun (congrFun h1 v) v
  simp only [Matrix.smul_apply, Matrix.add_apply, J, of_apply, smul_eq_mul, mul_one,
    h.card] at this
  linarith

omit [DecidableEq V] in
/-- **Multiplicities of a strongly regular graph.** -/
theorem multiplicities [Nonempty V] (h : G.IsSRGWith n k ℓ μ)
    (hΔ : 0 < ((ℓ : ℝ) - μ) ^ 2 + 4 * ((k : ℝ) - μ)) :
    ∃ f g : ℕ, f + g = n - 1 ∧
      Real.sqrt (((ℓ : ℝ) - μ) ^ 2 + 4 * ((k : ℝ) - μ)) * ((f : ℝ) - g) =
        -(2 * k + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ)) := by
  classical
  set a : ℝ := (ℓ : ℝ) - μ
  set c : ℝ := (k : ℝ) - μ
  have hn : (Fintype.card V : ℝ) = n := by rw [h.card]
  have hn0 : (n : ℝ) ≠ 0 := by
    rw [← hn]; exact_mod_cast Fintype.card_ne_zero
  set A := G.adjMatrix ℝ
  set E : Matrix V V ℝ := (n : ℝ)⁻¹ • J
  have hJ : (J : Matrix V V ℝ) = (n : ℝ) • E := by
    simp only [E, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hEE : E * E = E := by
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, J_mul_J, smul_smul, hn]
    rw [show (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * n) = (n : ℝ)⁻¹ by field_simp]
  have hAE : A * E = (k : ℝ) • E := by
    simp only [E, Matrix.mul_smul, adj_mul_J G h.regular, smul_smul, mul_comm, A]
  have hEA : E * A = (k : ℝ) • E := by
    simp only [E, Matrix.smul_mul, J_mul_adj G h.regular, smul_smul, mul_comm, A]
  have hpar := param h
  have hAA : A * A = c • (1 : Matrix V V ℝ) + a • A + ((k : ℝ) ^ 2 - c - a * k) • E := by
    rw [adj_mul_adj h, hJ, smul_smul]
    congr 2
    rw [hpar]; ring
  set F : Matrix V V ℝ := 1 - E
  set M : Matrix V V ℝ := (2 : ℝ) • (A - (k : ℝ) • E) - a • F
  have hM2 : M * M = (a ^ 2 + 4 * c) • F := by
    simp only [M, F, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAA, hAE, hEA, hEE]
    module
  have hMF : M * F = M := by
    simp only [M, F, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, hAE, hEE]
    module
  have hFM : F * M = M := by
    simp only [M, F, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hEA, hEE]
    module
  have hFF : F * F = F := by
    simp only [F, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hEE]
    abel
  have htrE : E.trace = 1 := by
    simp only [E, Matrix.trace_smul, trace_J, smul_eq_mul, hn, inv_mul_cancel₀ hn0]
  have htrF : F.trace = n - 1 := by
    simp only [F, Matrix.trace_sub, htrE, Matrix.trace_one, hn]
  have htrM : M.trace = -(2 * k + ((n : ℝ) - 1) * a) := by
    simp only [M, Matrix.trace_sub, Matrix.trace_smul, htrF, A, trace_adjMatrix,
      htrE, smul_eq_mul]
    ring
  set t := Real.sqrt (a ^ 2 + 4 * c)
  have ht0 : 0 < t := Real.sqrt_pos.2 hΔ
  have ht2 : t ^ 2 = a ^ 2 + 4 * c := Real.sq_sqrt hΔ.le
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
  obtain ⟨f, hf⟩ := exists_nat_trace_of_idem hP
  obtain ⟨g, hg⟩ := exists_nat_trace_of_idem hQ
  refine ⟨f, g, ?_, ?_⟩
  · have : (f : ℝ) + g = n - 1 := by
      rw [← hf, ← hg, ← htrF]
      simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul]
      ring
    have hn1 : 1 ≤ n := by
      rw [← h.card]; exact Fintype.card_pos
    have : ((f + g : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn1]; push_cast; linarith
    exact_mod_cast this
  · have htrR : R.trace = f - g := by
      rw [← hf, ← hg]
      simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul]
      ring
    rw [← htrR, ← htrM]
    simp only [R, Matrix.trace_smul, smul_eq_mul]
    field_simp

omit [DecidableEq V] in
/-- **The integrality condition with divisibility.** If `G` is not a conference graph, then
`Δ = (ℓ - μ)² + 4 (k - μ)` is the square of a natural number that divides
`2k + (n - 1)(ℓ - μ)`. -/
theorem exists_sq_eq_and_dvd [Nonempty V] (h : G.IsSRGWith n k ℓ μ)
    (hΔ : 0 < ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ))
    (hne : 2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) ≠ 0) :
    ∃ s : ℕ, (s : ℤ) ^ 2 = ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) ∧
      (s : ℤ) ∣ 2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) := by
  set D : ℤ := ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ)
  have hDR : ((D : ℤ) : ℝ) = ((ℓ : ℝ) - μ) ^ 2 + 4 * ((k : ℝ) - μ) := by
    simp only [D]; push_cast; ring
  obtain ⟨f, g, -, hfg⟩ := multiplicities h (by rw [← hDR]; exact_mod_cast hΔ)
  rw [← hDR] at hfg
  have hfg0 : (f : ℝ) - g ≠ 0 := fun h0 => hne <| by
    rw [h0, mul_zero] at hfg
    have : ((2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) : ℤ) : ℝ) = 0 := by
      push_cast; linarith
    exact_mod_cast this
  have hsq : IsSquare D := by
    by_contra hns
    have hirr := (irrational_sqrt_intCast_iff_of_nonneg hΔ.le).2 hns
    apply hirr.ne_rat (-(2 * (k : ℚ) + ((n : ℚ) - 1) * ((ℓ : ℚ) - μ)) / ((f : ℚ) - g))
    push_cast
    field_simp
    linarith
  obtain ⟨r, hr⟩ := hsq
  have hrs : ((r.natAbs : ℕ) : ℤ) ^ 2 = D := by rw [Int.natAbs_sq, sq, hr]
  refine ⟨r.natAbs, hrs, (g : ℤ) - f, ?_⟩
  have hsqrt : Real.sqrt (D : ℝ) = ((r.natAbs : ℕ) : ℝ) := by
    rw [← hrs, Int.cast_pow, Int.cast_natCast, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsqrt] at hfg
  have : ((2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) : ℤ) : ℝ) =
      (((r.natAbs : ℕ) : ℤ) * ((g : ℤ) - f) : ℤ) := by
    rw [Int.cast_mul, Int.cast_natCast]; push_cast at hfg ⊢; linarith
  exact_mod_cast this

omit [DecidableEq V] in
/-- **The integrality condition.** Either `G` is a conference graph, `2k + (n - 1)(ℓ - μ) = 0`, or
`Δ = (ℓ - μ)² + 4 (k - μ)` is a perfect square. -/
theorem integrality [Nonempty V] (h : G.IsSRGWith n k ℓ μ)
    (hΔ : 0 < ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ)) :
    2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) = 0 ∨
      IsSquare (((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ)) :=
  or_iff_not_imp_left.2 fun hne =>
    let ⟨s, hs, _⟩ := exists_sq_eq_and_dvd h hΔ hne
    ⟨s, by rw [← hs, sq]⟩

/-- The parameters `(10, 3, 0, 1)` of the Petersen graph have `Δ = 9 = 3²`. -/
theorem petersen_feasible : IsSquare (((0 : ℤ) - 1) ^ 2 + 4 * ((3 : ℤ) - 1)) := ⟨3, by norm_num⟩

end SRGIntegrality
