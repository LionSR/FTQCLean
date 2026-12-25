/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPSparseDegreeD

/-!
# Sparse random IQP circuits with arbitrary additional diagonal gates

Hangleiter et al., arXiv:2404.19005, App. *Sparse degree-`D` IQP circuits*, Corollary
`cor:degree-d anticoncentration`: random IQP circuits with `ℓ` uniformly random degree-2 gates
and **any** additional diagonal gates anticoncentrate at least as well as the sparse degree-2
ensemble. `FT/IQPSparseDegreeD.lean` covers additional gates with phases `±1`; this file covers
diagonal gates with arbitrary complex phases.

All diagonal gates commute, so the additional gates form one diagonal unitary
`D = diag(θ(z))`, `|θ(z)| = 1`; the circuit is `H^{⊗n} D D_f H^{⊗n}` with `f` the random sparse
phase polynomial. The output amplitude is
`A(x) = 2^{-n} ∑_z (-1)^{f(z) + x·z} θ(z)`, and

`∑_x |A(x)|⁴ = 2^{-4n} ∑_Z (-1)^{∑_i f(Z_i)} θ(Z_0) θ̄(Z_1) θ(Z_2) θ̄(Z_3) [∑_i Z_i = 0] 2^n`.

Averaging over the random layers replaces `(-1)^{∑_i f(Z_i)}` by the nonnegative weight
`(8 good(Z) / |layers|)^ℓ` (`IQP.Sparse.sum_sgn_sparsePhase`, `sum_sgn_layerPhase`), and the
triangle inequality with `|θ| ≤ 1` bounds the average by the same sum with `θ = 1`, the second
moment without additional gates. This is the source's argument ("the remaining gates can only
decrease the XEB") made precise; the phases enter only through the factor
`θ(Z_0) θ̄(Z_1) θ(Z_2) θ̄(Z_3)` of modulus at most one.

## Main statements

* `IQP.Sparse.ampWith`, `probWith`: amplitude and output probability with additional diagonal
  phases `θ`; `probWith_one` recovers `IQP.probOf`.
* `IQP.Sparse.sum_probWith_sq`: the fourth-moment formula above.
* `IQP.Sparse.avgCollisionSparsePhase_le`: for every `θ` with `‖θ z‖ ≤ 1` (in particular every
  diagonal unitary), `E ∑_x p_θ(x)² ≤ E ∑_x p(x)²`.
* `IQP.Sparse.eventually_two_pow_mul_avgCollisionSparsePhase_le`: anticoncentration
  `2^n E ∑_x p_θ(x)² ≤ 3 + ε` at depth `ℓ ≥ 30 n log (12 n / ε)` for large `n`, uniformly in
  the additional diagonal gates.

**Local fix (rate of `cor:degree-d anticoncentration`):** the printed rate `p(n) 2^{-2ℓ/n}` is
false already without additional gates (`IQP.Sparse.printed_rate_lt_excess`); the corrected depth
bound of `FT/IQPSparseDepth.lean` is transferred instead. Documented in
`docs/paper-gaps/bluvstein24_iqp_scope.tex`.
-/

open Finset

namespace IQP

namespace Sparse

variable {n : ℕ}

/-- The output amplitude `⟨x| H^{⊗n} D_θ D_f H^{⊗n} |0⟩ = 2^{-n} ∑_z (-1)^{f(z) + x·z} θ(z)` of
the IQP circuit with phase polynomial `f` and additional diagonal gates of phases `θ`
(arXiv:2404.19005, Corollary `cor:degree-d anticoncentration`: "any additional diagonal
gates"). -/
noncomputable def ampWith (f : (Fin n → F2) → F2) (θ : (Fin n → F2) → ℂ) (x : Fin n → F2) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ z : Fin n → F2, (sgn (f z + x ⬝ᵥ z) : ℂ) * θ z

/-- The output probability `|A(x)|²`. -/
noncomputable def probWith (f : (Fin n → F2) → F2) (θ : (Fin n → F2) → ℂ) (x : Fin n → F2) :
    ℝ :=
  ‖ampWith f θ x‖ ^ 2

/-- With no additional phases the amplitude is the IQP amplitude. -/
theorem ampWith_one (f : (Fin n → F2) → F2) (x : Fin n → F2) :
    ampWith f 1 x = (ampOf f x : ℂ) := by
  simp [ampWith, ampOf]

/-- With no additional phases the probability is the IQP probability. -/
theorem probWith_one (f : (Fin n → F2) → F2) (x : Fin n → F2) :
    probWith f 1 x = probOf f x := by
  rw [probWith, ampWith_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, probOf]

/-- The phase factor `θ(Z_0) θ̄(Z_1) θ(Z_2) θ̄(Z_3)` of a quadruple. -/
def quadPhase (θ : (Fin n → F2) → ℂ) (Z : Fin 4 → Fin n → F2) : ℂ :=
  θ (Z 0) * star (θ (Z 1)) * θ (Z 2) * star (θ (Z 3))

theorem norm_quadPhase_le {θ : (Fin n → F2) → ℂ} (hθ : ∀ z, ‖θ z‖ ≤ 1)
    (Z : Fin 4 → Fin n → F2) : ‖quadPhase θ Z‖ ≤ 1 := by
  simp only [quadPhase, norm_mul, norm_star]
  have h0 := hθ (Z 0)
  have h1 := hθ (Z 1)
  have h2 := hθ (Z 2)
  have h3 := hθ (Z 3)
  have := norm_nonneg (θ (Z 0))
  have := norm_nonneg (θ (Z 1))
  have := norm_nonneg (θ (Z 2))
  have := norm_nonneg (θ (Z 3))
  calc ‖θ (Z 0)‖ * ‖θ (Z 1)‖ * ‖θ (Z 2)‖ * ‖θ (Z 3)‖ ≤ 1 * 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

theorem quadPhase_one (Z : Fin 4 → Fin n → F2) : quadPhase 1 Z = 1 := by
  simp [quadPhase]

/-- The probability squared, expanded over quadruples (arXiv:2404.19005, eq.
`collision second moment`, with the additional phases). -/
theorem probWith_sq (f : (Fin n → F2) → F2) (θ : (Fin n → F2) → ℂ) (x : Fin n → F2) :
    ((probWith f θ x ^ 2 : ℝ) : ℂ) = ((2 : ℂ) ^ n)⁻¹ ^ 4 *
      ∑ Z : Fin 4 → Fin n → F2,
        (sgn (∑ i, f (Z i)) : ℂ) * (sgn (x ⬝ᵥ ∑ i, Z i) : ℂ) * quadPhase θ Z := by
  set A := ampWith f θ x
  set c : ℂ := ((2 : ℂ) ^ n)⁻¹
  let h0 : (Fin n → F2) → ℂ := fun z => (sgn (f z + x ⬝ᵥ z) : ℂ) * θ z
  let h1 : (Fin n → F2) → ℂ := fun z => (sgn (f z + x ⬝ᵥ z) : ℂ) * star (θ z)
  have hA : A = c * ∑ z, h0 z := rfl
  have hA' : star A = c * ∑ z, h1 z := by
    simp [hA, c, h0, h1, Complex.conj_ofReal]
  have hp : ((probWith f θ x : ℝ) : ℂ) = A * star A := by
    rw [probWith, ← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj A).symm
  let h : Fin 4 → (Fin n → F2) → ℂ := ![h0, h1, h0, h1]
  have hprod : A * star A * (A * star A) = ∏ i : Fin 4, (c * ∑ z, h i z) := by
    rw [Fin.prod_univ_four, hA', hA]
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  push_cast
  rw [hp, sq, hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.prod_sum]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun Z _ => ?_)
  rw [Fin.prod_univ_four]
  simp only [h, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, quadPhase]
  have key : sgn (f (Z 0) + x ⬝ᵥ Z 0) * sgn (f (Z 1) + x ⬝ᵥ Z 1) * sgn (f (Z 2) + x ⬝ᵥ Z 2) *
      sgn (f (Z 3) + x ⬝ᵥ Z 3) = sgn (∑ i, f (Z i)) * sgn (x ⬝ᵥ ∑ i, Z i) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Fin.sum_univ_four, dotProduct_add]
    ring
  have key' : (sgn (f (Z 0) + x ⬝ᵥ Z 0) : ℂ) * sgn (f (Z 1) + x ⬝ᵥ Z 1) *
      sgn (f (Z 2) + x ⬝ᵥ Z 2) * sgn (f (Z 3) + x ⬝ᵥ Z 3) =
        (sgn (∑ i, f (Z i)) : ℂ) * sgn (x ⬝ᵥ ∑ i, Z i) := by
    exact_mod_cast key
  linear_combination (θ (Z 0) * star (θ (Z 1)) * θ (Z 2) * star (θ (Z 3))) * key'

/-- **The collision probability with additional diagonal phases** (arXiv:2404.19005, eq.
`collision second moment`): `∑_x p_θ(x)² = 2^{-4n} ∑_Z (-1)^{∑_i f(Z_i)} θ(Z_0) θ̄(Z_1)
θ(Z_2) θ̄(Z_3) [∑_i Z_i = 0] 2^n`. -/
theorem sum_probWith_sq (f : (Fin n → F2) → F2) (θ : (Fin n → F2) → ℂ) :
    ((∑ x : Fin n → F2, probWith f θ x ^ 2 : ℝ) : ℂ) = ((2 : ℂ) ^ n)⁻¹ ^ 4 *
      ∑ Z : Fin 4 → Fin n → F2, (sgn (∑ i, f (Z i)) : ℂ) * quadPhase θ Z *
        (if ∑ i, Z i = 0 then (2 : ℂ) ^ n else 0) := by
  rw [Complex.ofReal_sum]
  simp_rw [probWith_sq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun Z _ => ?_
  have hs : ∑ x : Fin n → F2, (sgn (x ⬝ᵥ ∑ i, Z i) : ℂ) =
      if ∑ i, Z i = 0 then (2 : ℂ) ^ n else 0 := by
    have := sum_sgn_dotProduct (∑ i, Z i)
    rw [Fintype.card_fin] at this
    split_ifs with hZ <;> simp only [hZ, ↓reduceIte] at this ⊢ <;> exact_mod_cast this
  rw [← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The average collision probability of `ℓ` random sparse degree-2 layers together with
additional diagonal gates of phases `θ` (arXiv:2404.19005, Corollary
`cor:degree-d anticoncentration`). -/
noncomputable def avgCollisionSparsePhase (θ : (Fin n → F2) → ℂ) (ℓ : ℕ) : ℝ :=
  (Fintype.card (Fin ℓ → Layer n) : ℝ)⁻¹ *
    ∑ Ls : Fin ℓ → Layer n, ∑ x : Fin n → F2, probWith (sparsePhase Ls) θ x ^ 2

/-- With no additional phases the two averages agree. -/
theorem avgCollisionSparsePhase_one (ℓ : ℕ) :
    avgCollisionSparsePhase (n := n) 1 ℓ = avgCollisionSparse n ℓ := by
  simp [avgCollisionSparsePhase, avgCollisionSparse, probWith_one]

/-- The nonnegative weight of a quadruple after averaging over the layers. -/
noncomputable def quadWeight (ℓ : ℕ) (Z : Fin 4 → Fin n → F2) : ℝ :=
  if ∑ i, Z i = 0 then (2 : ℝ) ^ n * (8 * (good Z : ℝ)) ^ ℓ else 0

theorem quadWeight_nonneg (ℓ : ℕ) (Z : Fin 4 → Fin n → F2) : 0 ≤ quadWeight ℓ Z := by
  unfold quadWeight; split_ifs <;> positivity

/-- The sum over the layers of the collision probability with additional phases. -/
theorem sum_sum_probWith_sq (θ : (Fin n → F2) → ℂ) (ℓ : ℕ) :
    ((∑ Ls : Fin ℓ → Layer n, ∑ x : Fin n → F2, probWith (sparsePhase Ls) θ x ^ 2 : ℝ) : ℂ) =
      ((2 : ℂ) ^ n)⁻¹ ^ 4 * ∑ Z : Fin 4 → Fin n → F2, quadPhase θ Z * (quadWeight ℓ Z : ℂ) := by
  rw [Complex.ofReal_sum]
  simp_rw [sum_probWith_sq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases hZ : ∑ i, Z i = 0
  · simp only [hZ, ↓reduceIte, quadWeight]
    have h := sum_sgn_sparsePhase (ℓ := ℓ) Z
    rw [sum_sgn_layerPhase hZ] at h
    have h' : ∑ Ls : Fin ℓ → Layer n, (sgn (∑ i, sparsePhase Ls (Z i)) : ℂ) =
        ((8 * (good Z : ℝ)) ^ ℓ : ℝ) := by
      rw [← h]; push_cast; rfl
    rw [← Finset.sum_mul, ← Finset.sum_mul, h']
    push_cast
    ring
  · simp [hZ, quadWeight]

/-- **Additional diagonal gates can only decrease the second moment** (arXiv:2404.19005, proof
of Corollary `cor:degree-d anticoncentration`: "The remaining gates can only decrease the
XEB"): for additional diagonal gates of any phases `θ` with `‖θ z‖ ≤ 1` (in particular every
diagonal unitary), `E ∑_x p_θ(x)² ≤ E ∑_x p(x)²`. -/
theorem avgCollisionSparsePhase_le {θ : (Fin n → F2) → ℂ} (hθ : ∀ z, ‖θ z‖ ≤ 1) (ℓ : ℕ) :
    avgCollisionSparsePhase θ ℓ ≤ avgCollisionSparse n ℓ := by
  rw [← avgCollisionSparsePhase_one]
  unfold avgCollisionSparsePhase
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set T := ∑ Ls : Fin ℓ → Layer n, ∑ x : Fin n → F2, probWith (sparsePhase Ls) θ x ^ 2
  set T₁ := ∑ Ls : Fin ℓ → Layer n, ∑ x : Fin n → F2, probWith (sparsePhase Ls) 1 x ^ 2
  have hT : 0 ≤ T := by positivity
  have hT₁ : (T₁ : ℂ) = ((2 : ℂ) ^ n)⁻¹ ^ 4 *
      ((∑ Z : Fin 4 → Fin n → F2, quadWeight ℓ Z : ℝ) : ℂ) := by
    rw [sum_sum_probWith_sq]
    simp [quadPhase_one]
  have hT₁' : T₁ = ((2 : ℝ) ^ n)⁻¹ ^ 4 * ∑ Z : Fin 4 → Fin n → F2, quadWeight ℓ Z := by
    apply Complex.ofReal_injective
    rw [hT₁]
    push_cast
    ring
  calc T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
    _ = ‖((2 : ℂ) ^ n)⁻¹ ^ 4 * ∑ Z : Fin 4 → Fin n → F2, quadPhase θ Z * (quadWeight ℓ Z : ℂ)‖ :=
        by rw [sum_sum_probWith_sq]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ ^ 4 * ∑ Z : Fin 4 → Fin n → F2, quadWeight ℓ Z := by
        rw [norm_mul]
        have hc : ‖((2 : ℂ) ^ n)⁻¹ ^ 4‖ = ((2 : ℝ) ^ n)⁻¹ ^ 4 := by
          rw [norm_pow, norm_inv, norm_pow]; norm_num
        rw [hc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (quadWeight_nonneg ℓ Z)]
        calc ‖quadPhase θ Z‖ * quadWeight ℓ Z ≤ 1 * quadWeight ℓ Z :=
              mul_le_mul_of_nonneg_right (norm_quadPhase_le hθ Z) (quadWeight_nonneg ℓ Z)
          _ = quadWeight ℓ Z := one_mul _
    _ = T₁ := hT₁'.symm

/-- **Anticoncentration with arbitrary additional diagonal gates at depth `O(n log n)`**
(arXiv:2404.19005, Corollary `cor:degree-d anticoncentration`, corrected): for every
`0 < ε ≤ 1` there is `N` such that for all `n ≥ N`, `ℓ ≥ 30 n log (12 n / ε)` and all additional
diagonal gates of phases `θ` with `‖θ z‖ ≤ 1`, `2^n E ∑_x p_θ(x)² ≤ 3 + ε`.

**Local fix (rate of `cor:degree-d anticoncentration`)**: see the module docstring and
`docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem eventually_two_pow_mul_avgCollisionSparsePhase_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ℓ : ℕ, 30 * n * Real.log (12 * n / ε) ≤ ℓ →
      ∀ θ : (Fin n → F2) → ℂ, (∀ z, ‖θ z‖ ≤ 1) →
        2 ^ n * avgCollisionSparsePhase θ ℓ ≤ 3 + ε := by
  obtain ⟨N, hN⟩ := eventually_two_pow_mul_avgCollisionSparse_le hε hε1
  refine ⟨N, fun n hn ℓ hℓ θ hθ => ?_⟩
  have h := mul_le_mul_of_nonneg_left (avgCollisionSparsePhase_le hθ ℓ)
    (show (0 : ℝ) ≤ 2 ^ n by positivity)
  exact h.trans (hN n hn ℓ hℓ)

end Sparse

end IQP
