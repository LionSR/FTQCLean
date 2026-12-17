/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.RatioCut

/-!
# Spectral clustering: normalized cut as a generalized Rayleigh quotient

Let `G` be a finite simple graph with positive vertex weights `d` (for the normalized cut of
Shi and Malik, `d` is the degree), `vol(A) = ∑_{i ∈ A} d i`, and
`Ncut(A) = cut(A) / vol(A) + cut(A) / vol(Ā)`. Define
`g = √(vol Ā / vol A)` on `A` and `g = -√(vol A / vol Ā)` on `Ā`.

* `NormalizedCut.quad_two_valued`: for any `g` taking the value `α` on `A` and `β` on `Ā`,
  `gᵀ L g = (α - β)² · cut(A)`.
* `NormalizedCut.sum_d_g`: `g ⟂_D 𝟙`, i.e. `∑ d i g i = 0`.
* `NormalizedCut.sum_d_g_sq`: `gᵀ D g = vol(V)`.
* `NormalizedCut.quad_g` (**von Luxburg, §5.2**): `gᵀ L g = vol(V) · Ncut(A)`. So minimizing
  Ncut is minimizing `gᵀLg / gᵀDg` over a discrete family with `Dg ⟂ 𝟙`; relaxing gives the
  generalized eigenproblem `L g = λ D g`.

## References

* J. Shi, J. Malik, *Normalized cuts and image segmentation*, IEEE TPAMI 22 (2000), 888–905.
* U. von Luxburg, *A tutorial on spectral clustering*, Stat. Comput. 17 (2007), §5.2.
-/

open Finset Real RatioCut

namespace NormalizedCut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Laplacian form of a two-valued vector. -/
theorem quad_two_valued {A : Finset V} {g : V → ℝ} {α β : ℝ} (hα : ∀ i ∈ A, g i = α)
    (hβ : ∀ i ∈ Aᶜ, g i = β) : quad G g = (α - β) ^ 2 * cut G A := by
  have inner : ∀ i, ∑ j, (if G.Adj i j then (g i - g j) ^ 2 else 0) =
      ∑ j ∈ A, (if G.Adj i j then (g i - α) ^ 2 else 0) +
        ∑ j ∈ Aᶜ, (if G.Adj i j then (g i - β) ^ 2 else 0) := by
    intro i
    rw [← sum_add_sum_compl A]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [hα j hj]
    · exact sum_congr rfl fun j hj => by rw [hβ j hj]
  simp only [quad, inner]
  rw [← sum_add_sum_compl A]
  have e1 : ∑ i ∈ A, (∑ j ∈ A, (if G.Adj i j then (g i - α) ^ 2 else 0) +
      ∑ j ∈ Aᶜ, (if G.Adj i j then (g i - β) ^ 2 else 0)) = (α - β) ^ 2 * cut G A := by
    rw [cut, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [hα i hi, sub_self, mul_sum]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self, sum_const_zero,
      zero_add, mul_ite, mul_one, mul_zero]
  have e2 : ∑ i ∈ Aᶜ, (∑ j ∈ A, (if G.Adj i j then (g i - α) ^ 2 else 0) +
      ∑ j ∈ Aᶜ, (if G.Adj i j then (g i - β) ^ 2 else 0)) = (α - β) ^ 2 * cut G A := by
    rw [← cut_symm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [hβ i hi, sub_self, mul_sum]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self, sum_const_zero,
      add_zero, mul_ite, mul_one, mul_zero]
    exact sum_congr rfl fun j _ => by rw [← neg_sub, neg_sq]
  rw [e1, e2]
  ring

/-- The volume of a vertex set. -/
def vol (d : V → ℝ) (A : Finset V) : ℝ := ∑ i ∈ A, d i

/-- The normalized cut. -/
noncomputable def ncut (d : V → ℝ) (A : Finset V) : ℝ :=
  cut G A / vol d A + cut G A / vol d Aᶜ

/-- The relaxation vector of the cut `A`. -/
noncomputable def g (d : V → ℝ) (A : Finset V) (i : V) : ℝ :=
  if i ∈ A then √(vol d Aᶜ / vol d A) else -√(vol d A / vol d Aᶜ)

variable {d : V → ℝ} {A : Finset V}

theorem vol_add (d : V → ℝ) (A : Finset V) : vol d univ = vol d A + vol d Aᶜ :=
  (sum_add_sum_compl A d).symm

theorem g_mem {i : V} (hi : i ∈ A) : g d A i = √(vol d Aᶜ / vol d A) := by
  simp only [g, hi, ↓reduceIte]

theorem g_not_mem {i : V} (hi : i ∈ Aᶜ) : g d A i = -√(vol d A / vol d Aᶜ) := by
  simp only [g, mem_compl.1 hi, ↓reduceIte]

/-- `g` is `D`-orthogonal to the constant vector. -/
theorem sum_d_g (ha : 0 < vol d A) (hb : 0 < vol d Aᶜ) : ∑ i, d i * g d A i = 0 := by
  have e1 : ∑ i ∈ A, d i * g d A i = vol d A * √(vol d Aᶜ / vol d A) := by
    exact (sum_congr rfl fun i hi => by rw [g_mem hi]).trans (sum_mul _ d _).symm
  have e2 : ∑ i ∈ Aᶜ, d i * g d A i = vol d Aᶜ * -√(vol d A / vol d Aᶜ) := by
    exact (sum_congr rfl fun i hi => by rw [g_not_mem hi]).trans (sum_mul _ d _).symm
  rw [← sum_add_sum_compl A, e1, e2]
  rw [sqrt_div' _ hb.le, sqrt_div' _ ha.le]
  have h1 : √(vol d A) ≠ 0 := (sqrt_pos.2 ha).ne'
  have h2 : √(vol d Aᶜ) ≠ 0 := (sqrt_pos.2 hb).ne'
  field_simp
  rw [sq_sqrt ha.le, sq_sqrt hb.le]
  ring

/-- `gᵀ D g = vol(V)`. -/
theorem sum_d_g_sq (ha : 0 < vol d A) (hb : 0 < vol d Aᶜ) :
    ∑ i, d i * g d A i ^ 2 = vol d univ := by
  have e1 : ∑ i ∈ A, d i * g d A i ^ 2 = vol d A * √(vol d Aᶜ / vol d A) ^ 2 := by
    exact (sum_congr rfl fun i hi => by rw [g_mem hi]).trans (sum_mul _ d _).symm
  have e2 : ∑ i ∈ Aᶜ, d i * g d A i ^ 2 = vol d Aᶜ * (-√(vol d A / vol d Aᶜ)) ^ 2 := by
    exact (sum_congr rfl fun i hi => by rw [g_not_mem hi]).trans (sum_mul _ d _).symm
  rw [← sum_add_sum_compl A, e1, e2]
  rw [neg_sq, sq_sqrt (by positivity), sq_sqrt (by positivity), vol_add d A]
  field_simp
  ring

/-- **Normalized cut is a Laplacian quadratic form.** -/
theorem quad_g (ha : 0 < vol d A) (hb : 0 < vol d Aᶜ) :
    quad G (g d A) = vol d univ * ncut G d A := by
  rw [quad_two_valued G (fun i hi => g_mem hi) (fun i hi => g_not_mem hi), ncut, vol_add d A]
  set p := √(vol d Aᶜ / vol d A)
  set q := √(vol d A / vol d Aᶜ)
  have hp : p ^ 2 = vol d Aᶜ / vol d A := sq_sqrt (by positivity)
  have hq : q ^ 2 = vol d A / vol d Aᶜ := sq_sqrt (by positivity)
  have hpq : p * q = 1 := by
    rw [← sqrt_mul (by positivity), div_mul_div_comm, mul_comm (vol d Aᶜ),
      div_self (by positivity), sqrt_one]
  have hsq : (p - -q) ^ 2 = vol d Aᶜ / vol d A + vol d A / vol d Aᶜ + 2 := by
    rw [sub_neg_eq_add, add_sq, hp, hq, mul_assoc, hpq]; ring
  rw [hsq]
  field_simp
  ring

/-- The same identity for the Laplacian matrix of `G`. -/
theorem lap_g (ha : 0 < vol d A) (hb : 0 < vol d Aᶜ) :
    Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) (g d A) (g d A) = vol d univ * ncut G d A := by
  rw [SimpleGraph.lapMatrix_toLinearMap₂', ← quad_g G ha hb]
  rfl

end NormalizedCut
