/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Positive semidefinite kernels: closure properties and the Gaussian kernel

A kernel `k : X → X → ℝ` is *positive semidefinite* (`Kernels.IsPSD`) if it is symmetric and
every Gram matrix is: `∑ᵢ ∑ⱼ cᵢ cⱼ k(xᵢ, xⱼ) ≥ 0` for all finite families `xᵢ` and real
coefficients `cᵢ`. These are exactly the kernels usable in SVMs, kernel ridge regression and
Gaussian processes.

* `Kernels.isPSD_inner`: feature-map kernels `⟪φ x, φ y⟫` are PSD.
* `Kernels.IsPSD.add`, `Kernels.IsPSD.smul`, `Kernels.IsPSD.mul` (**Schur product theorem**,
  via `Matrix.PosSemidef.hadamard`), `Kernels.IsPSD.pow`, `Kernels.IsPSD.conformal`
  (`f x f y k(x,y)`), `Kernels.IsPSD.of_tendsto` (pointwise limits) and
  `Kernels.IsPSD.exp` (`exp ∘ k`, from the exponential series).
* `Kernels.isPSD_poly`: the polynomial kernel `(c + ⟪x, y⟫)ᵈ`, `c ≥ 0`.
* `Kernels.isPSD_gaussian`: the **Gaussian (RBF) kernel** `exp (-γ ‖x - y‖²)`, `γ ≥ 0`, since
  `exp (-γ‖x - y‖²) = e^{-γ‖x‖²} e^{-γ‖y‖²} exp (2γ ⟪x, y⟫)`.

## References

* B. Schölkopf, A. J. Smola, *Learning with Kernels*, MIT Press (2002), Ch. 2 and 13.
* I. Schur, *Bemerkungen zur Theorie der beschränkten Bilinearformen mit unendlich vielen
  Veränderlichen*, J. Reine Angew. Math. 140 (1911).
-/

open Finset Filter Topology Matrix

namespace Kernels

variable {X : Type*}

/-- The quadratic form `∑ᵢ ∑ⱼ cᵢ cⱼ k(xᵢ, xⱼ)`. -/
def quad {n : ℕ} (k : X → X → ℝ) (x : Fin n → X) (c : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * k (x i) (x j)

/-- A positive semidefinite kernel. -/
def IsPSD (k : X → X → ℝ) : Prop :=
  (∀ x y, k x y = k y x) ∧ ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ quad k x c

/-- The Gram matrix. -/
def gram {n : ℕ} (k : X → X → ℝ) (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => k (x i) (x j)

theorem quad_eq_dotProduct {n : ℕ} (k : X → X → ℝ) (x : Fin n → X) (c : Fin n → ℝ) :
    quad k x c = c ⬝ᵥ (gram k x *ᵥ c) := by
  simp only [quad, dotProduct, Matrix.mulVec, gram, Matrix.of_apply, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem IsPSD.posSemidef {k : X → X → ℝ} (hk : IsPSD k) {n : ℕ} (x : Fin n → X) :
    (gram k x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun c => ?_⟩
  · simp [gram, hk.1]
  · have := hk.2 n x c
    rwa [quad_eq_dotProduct] at this

theorem isPSD_of_posSemidef {k : X → X → ℝ} (hsymm : ∀ x y, k x y = k y x)
    (h : ∀ (n : ℕ) (x : Fin n → X), (gram k x).PosSemidef) : IsPSD k := by
  refine ⟨hsymm, fun n x c => ?_⟩
  rw [quad_eq_dotProduct]
  simpa using ((Matrix.posSemidef_iff_dotProduct_mulVec.1 (h n x)).2 c)

/-- Feature-map kernels are PSD. -/
theorem isPSD_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : X → E) :
    IsPSD fun x y => inner ℝ (φ x) (φ y) := by
  refine ⟨fun x y => real_inner_comm _ _, fun n x c => ?_⟩
  have : quad (fun x y => inner ℝ (φ x) (φ y)) x c =
      inner ℝ (∑ i, c i • φ (x i)) (∑ j, c j • φ (x j)) := by
    rw [quad, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [this]
  exact real_inner_self_nonneg

/-- Nonnegative constants are PSD kernels. -/
theorem isPSD_const {a : ℝ} (ha : 0 ≤ a) : IsPSD fun (_ _ : X) => a := by
  refine ⟨fun _ _ => rfl, fun n x c => ?_⟩
  have : quad (fun (_ _ : X) => a) x c = a * (∑ i, c i) ^ 2 := by
    rw [quad, sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [this]
  positivity

theorem IsPSD.add {k k' : X → X → ℝ} (hk : IsPSD k) (hk' : IsPSD k') :
    IsPSD fun x y => k x y + k' x y := by
  refine ⟨fun x y => by simp only [hk.1 x y, hk'.1 x y], fun n x c => ?_⟩
  have : quad (fun x y => k x y + k' x y) x c = quad k x c + quad k' x c := by
    simp only [quad, mul_add, sum_add_distrib]
  rw [this]
  exact add_nonneg (hk.2 n x c) (hk'.2 n x c)

theorem IsPSD.smul {k : X → X → ℝ} (hk : IsPSD k) {a : ℝ} (ha : 0 ≤ a) :
    IsPSD fun x y => a * k x y := by
  refine ⟨fun x y => by simp only [hk.1 x y], fun n x c => ?_⟩
  have : quad (fun x y => a * k x y) x c = a * quad k x c := by
    simp only [quad, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [this]
  exact mul_nonneg ha (hk.2 n x c)

theorem IsPSD.sum {ι : Type*} (s : Finset ι) {k : ι → X → X → ℝ} (hk : ∀ i ∈ s, IsPSD (k i)) :
    IsPSD fun x y => ∑ i ∈ s, k i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPSD_const (X := X) le_rfl
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hk a (mem_insert_self a s)).add (ih fun i hi => hk i (mem_insert_of_mem hi))

/-- **The Schur product theorem**: products of PSD kernels are PSD. -/
theorem IsPSD.mul {k k' : X → X → ℝ} (hk : IsPSD k) (hk' : IsPSD k') :
    IsPSD fun x y => k x y * k' x y := by
  refine isPSD_of_posSemidef (fun x y => by simp only [hk.1 x y, hk'.1 x y]) fun n x => ?_
  have : gram (fun x y => k x y * k' x y) x = gram k x ⊙ gram k' x := by
    ext i j
    simp [gram]
  rw [this]
  exact (hk.posSemidef x).hadamard (hk'.posSemidef x)

theorem IsPSD.pow {k : X → X → ℝ} (hk : IsPSD k) (d : ℕ) : IsPSD fun x y => k x y ^ d := by
  induction d with
  | zero => simpa using isPSD_const (X := X) zero_le_one
  | succ d ih =>
    simp only [pow_succ]
    exact ih.mul hk

/-- Conformal transformations `f x f y k(x, y)` preserve positive semidefiniteness. -/
theorem IsPSD.conformal {k : X → X → ℝ} (hk : IsPSD k) (f : X → ℝ) :
    IsPSD fun x y => f x * f y * k x y := by
  refine ⟨fun x y => by simp only [hk.1 x y, mul_comm (f x)], fun n x c => ?_⟩
  have : quad (fun x y => f x * f y * k x y) x c = quad k x fun i => c i * f (x i) := by
    simp only [quad]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [this]
  exact hk.2 n x _

/-- Pointwise limits of PSD kernels are PSD. -/
theorem IsPSD.of_tendsto {k : X → X → ℝ} {K : ℕ → X → X → ℝ} (hK : ∀ N, IsPSD (K N))
    (hsymm : ∀ x y, k x y = k y x) (h : ∀ x y, Tendsto (fun N => K N x y) atTop (𝓝 (k x y))) :
    IsPSD k := by
  refine ⟨hsymm, fun n x c => ?_⟩
  have hq : Tendsto (fun N => quad (K N) x c) atTop (𝓝 (quad k x c)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (h (x i) (x j)).const_mul _
  exact ge_of_tendsto' hq fun N => (hK N).2 n x c

/-- The exponential of a PSD kernel is PSD. -/
theorem IsPSD.exp {k : X → X → ℝ} (hk : IsPSD k) : IsPSD fun x y => Real.exp (k x y) := by
  refine IsPSD.of_tendsto (K := fun N x y => ∑ m ∈ range N, (1 / (m.factorial : ℝ)) * k x y ^ m)
    (fun N => IsPSD.sum _ fun m _ => (hk.pow m).smul (by positivity))
    (fun x y => by simp only [hk.1 x y]) fun x y => ?_
  have h := NormedSpace.expSeries_div_hasSum_exp (k x y)
  rw [← Real.exp_eq_exp_ℝ] at h
  refine (h.tendsto_sum_nat).congr fun N => sum_congr rfl fun m _ => ?_
  rw [div_eq_inv_mul, one_div]

/-- **The polynomial kernel** `(c + ⟪x, y⟫)ᵈ` is PSD for `c ≥ 0`. -/
theorem isPSD_poly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ}
    (hc : 0 ≤ c) (d : ℕ) : IsPSD fun x y : E => (c + inner ℝ x y) ^ d :=
  ((isPSD_const hc).add (isPSD_inner id)).pow d

/-- **The Gaussian (RBF) kernel** `exp (-γ ‖x - y‖²)` is PSD for `γ ≥ 0`. -/
theorem isPSD_gaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ}
    (hγ : 0 ≤ γ) : IsPSD fun x y : E => Real.exp (-γ * ‖x - y‖ ^ 2) := by
  have h := (((isPSD_inner (id : E → E)).smul (by positivity : (0 : ℝ) ≤ 2 * γ)).exp).conformal
    fun x : E => Real.exp (-γ * ‖x‖ ^ 2)
  refine ⟨fun x y => by simp only [norm_sub_rev x y], fun n x c => ?_⟩
  convert h.2 n x c using 4 with i _ j _
  simp only [id]
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
  congr 1
  ring

end Kernels
