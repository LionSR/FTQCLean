/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.FourierMotzkin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Linear programming duality

Over an ordered field `K`, consider the primal program `max c·x` subject to `A x ≤ b` and the
dual program `min y·b` subject to `y ≥ 0`, `yᵀ A = c`.

* `LPDuality.certificate_of_not_feasible`: the theorem of the alternative for an arbitrary
  finite set of variables.
* `LPDuality.weak_duality`: `c·x ≤ y·b` for feasible `x`, `y`.
* `LPDuality.strong_duality` (von Neumann, Gale–Kuhn–Tucker): if both programs are feasible,
  there are feasible `x`, `y` with `c·x = y·b`; these are optimal.
* `LPDuality.complementary_slackness`: feasible `x`, `y` have equal objective values iff
  `y_i (b_i - (A x)_i) = 0` for every `i`.
* `LPDuality.gordan` (Gordan 1873): `A x < 0` has a solution iff no nonzero `y ≥ 0` has
  `yᵀ A = 0`.
-/

namespace LPDuality

open Matrix Finset FourierMotzkin

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Theorem of the alternative** for any finite type of variables. -/
theorem certificate_of_not_feasible {ι n : Type*} [Fintype ι] [Fintype n]
    (A : Matrix ι n K) (b : ι → K) (h : ¬ Feasible A b) : ∃ y, Certificate A b y := by
  classical
  let e := Fintype.equivFin n
  let A' : Matrix ι (Fin (Fintype.card n)) K := fun i k => A i (e.symm k)
  have h' : ¬ Feasible A' b := by
    rintro ⟨x, hx⟩
    refine h ⟨x ∘ e, fun i => ?_⟩
    have := hx i
    simp only [mulVec, dotProduct, A'] at this ⊢
    have hs := e.symm.sum_comp (fun j => A i j * x (e j))
    simp only [Equiv.apply_symm_apply] at hs
    simp only [Function.comp]
    rw [← hs]; exact this
  obtain ⟨y, hy0, hyA, hyb⟩ := FourierMotzkin.certificate_of_not_feasible _ A' b h'
  refine ⟨y, hy0, funext fun j => ?_, hyb⟩
  have := congrFun hyA (e j)
  simpa [vecMul, dotProduct, A'] using this

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Scaled weak duality.** If `uᵀ A = μ c`, `A x ≤ ν b` and `u ≥ 0` then
`μ (c·x) ≤ ν (u·b)`. -/
theorem scaled_weak (A : Matrix m n K) (b : m → K) (c : n → K) {u : m → K} {x : n → K}
    {μ ν : K} (hu : 0 ≤ u) (huA : ∀ j, ∑ i, u i * A i j = μ * c j)
    (hx : ∀ i, ∑ j, A i j * x j ≤ ν * b i) :
    μ * ∑ j, c j * x j ≤ ν * ∑ i, u i * b i := by
  calc μ * ∑ j, c j * x j = ∑ j, (∑ i, u i * A i j) * x j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [huA j, mul_assoc]
    _ = ∑ i, u i * ∑ j, A i j * x j := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, u i * (ν * b i) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hu i)
    _ = ν * ∑ i, u i * b i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- **Weak duality.** -/
theorem weak_duality (A : Matrix m n K) (b : m → K) (c : n → K) {x : n → K} {y : m → K}
    (hx : ∀ i, ∑ j, A i j * x j ≤ b i) (hy : 0 ≤ y) (hyA : ∀ j, ∑ i, y i * A i j = c j) :
    ∑ j, c j * x j ≤ ∑ i, y i * b i := by
  have := scaled_weak A b c (μ := 1) (ν := 1) hy (fun j => by rw [hyA j, one_mul])
    (fun i => by rw [one_mul]; exact hx i)
  simpa using this

/-- The combined primal–dual system in the variables `(x, y)`. -/
noncomputable def B (A : Matrix m n K) (b : m → K) (c : n → K) :
    Matrix (m ⊕ m ⊕ n ⊕ n ⊕ Unit) (n ⊕ m) K
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (Sum.inl _), Sum.inl _ => 0
  | Sum.inr (Sum.inl i), Sum.inr i' => by classical exact if i' = i then -1 else 0
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
  | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr i => A i j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), Sum.inl _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), Sum.inr i => -A i j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), Sum.inl j => -c j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), Sum.inr i => b i

/-- The right-hand side of the combined system. -/
def d (b : m → K) (c : n → K) : m ⊕ m ⊕ n ⊕ n ⊕ Unit → K
  | Sum.inl i => b i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl j)) => c j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => -c j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0

/-- **Strong duality.** If both programs are feasible then some feasible pair has equal
objective values. -/
theorem strong_duality (A : Matrix m n K) (b : m → K) (c : n → K)
    (hP : ∃ x : n → K, ∀ i, ∑ j, A i j * x j ≤ b i)
    (hD : ∃ y : m → K, 0 ≤ y ∧ ∀ j, ∑ i, y i * A i j = c j) :
    ∃ (x : n → K) (y : m → K), (∀ i, ∑ j, A i j * x j ≤ b i) ∧ 0 ≤ y ∧
      (∀ j, ∑ i, y i * A i j = c j) ∧ ∑ j, c j * x j = ∑ i, y i * b i := by
  classical
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨y₀, hy₀, hy₀A⟩ := hD
  by_cases hf : Feasible (B A b c) (d b c)
  · obtain ⟨z, hz⟩ := hf
    set x : n → K := fun j => z (Sum.inl j)
    set y : m → K := fun i => z (Sum.inr i)
    have hx : ∀ i, ∑ j, A i j * x j ≤ b i := fun i => by
      simpa [mulVec, dotProduct, Fintype.sum_sum_type, B, d] using hz (Sum.inl i)
    have hy : 0 ≤ y := fun i => by
      simpa [mulVec, dotProduct, Fintype.sum_sum_type, B, d] using hz (Sum.inr (Sum.inl i))
    have hyA : ∀ j, ∑ i, y i * A i j = c j := fun j => by
      have h1 := hz (Sum.inr (Sum.inr (Sum.inl j)))
      have h2 := hz (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, B, d, zero_mul, sum_const_zero,
        zero_add, neg_mul, sum_neg_distrib, neg_le_neg_iff] at h1 h2
      simp only [y]
      rw [← le_antisymm (le_trans h2.ge (by
        exact le_of_eq (sum_congr rfl fun i _ => mul_comm _ _))) (le_trans (le_of_eq
          (sum_congr rfl fun i _ => mul_comm _ _)) h1)]
    have hobj := hz (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, B, d, neg_mul, sum_neg_distrib] at hobj
    refine ⟨x, y, hx, hy, hyA, le_antisymm (weak_duality A b c hx hy hyA) ?_⟩
    have : ∑ i, y i * b i = ∑ i, b i * z (Sum.inr i) := sum_congr rfl fun i _ => mul_comm _ _
    have : ∑ j, c j * x j = ∑ j, c j * z (Sum.inl j) := rfl
    linarith
  · exfalso
    obtain ⟨w, hw0, hwB, hwd⟩ := certificate_of_not_feasible _ _ hf
    set u : m → K := fun i => w (Sum.inl i)
    set v : m → K := fun i => w (Sum.inr (Sum.inl i))
    set p : n → K := fun j => w (Sum.inr (Sum.inr (Sum.inl j)))
    set q : n → K := fun j => w (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    set l : K := w (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    have hu : 0 ≤ u := fun i => hw0 _
    have hv : ∀ i, 0 ≤ v i := fun i => hw0 _
    have hl : 0 ≤ l := hw0 _
    -- column `x_j`
    have hcolx : ∀ j, ∑ i, u i * A i j = l * c j := fun j => by
      have := congrFun hwB (Sum.inl j)
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, B, mul_zero, sum_const_zero,
        zero_add, Pi.zero_apply, Fintype.sum_unique, mul_neg] at this
      linarith
    -- column `y_i`
    have hcoly : ∀ i, ∑ j, A i j * (-(p j - q j)) = l * b i - v i := fun i => by
      have := congrFun hwB (Sum.inr i)
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, B, mul_zero, sum_const_zero,
        zero_add, Pi.zero_apply, Fintype.sum_unique, mul_neg, mul_ite, mul_one, sum_ite_eq,
        mem_univ, ↓reduceIte, sum_neg_distrib] at this
      have e : ∑ j, A i j * (-(p j - q j)) = -(∑ j, p j * A i j) + ∑ j, q j * A i j := by
        rw [← sum_neg_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [e]
      linarith
    have hval : ∑ i, u i * b i + ∑ j, c j * (p j - q j) < 0 := by
      simp only [dotProduct, Fintype.sum_sum_type, d, mul_zero, sum_const_zero, add_zero,
        zero_add, mul_neg, sum_neg_distrib] at hwd
      have e : ∑ j, c j * (p j - q j) = ∑ j, p j * c j - ∑ j, q j * c j := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [e]; linarith
    rcases hl.lt_or_eq with hl | hl
    · have := scaled_weak A b c hu hcolx (x := fun j => -(p j - q j)) (ν := l)
        (fun i => by rw [hcoly i]; linarith [hv i])
      have e : ∑ j, c j * (-(p j - q j)) = -∑ j, c j * (p j - q j) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [e] at this
      nlinarith
    · have h1 := scaled_weak A b c hu (μ := 0) (ν := 1) (x := x₀)
        (fun j => by rw [hcolx j, ← hl])
        (fun i => by rw [one_mul]; exact hx₀ i)
      have h2 := scaled_weak A b c hy₀ (μ := 1) (ν := 0) (x := fun j => -(p j - q j))
        (fun j => by rw [hy₀A j, one_mul]) (fun i => by rw [hcoly i, ← hl]; linarith [hv i])
      have e : ∑ j, c j * (-(p j - q j)) = -∑ j, c j * (p j - q j) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [e] at h2
      linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The duality gap as a sum of slacks. -/
theorem gap_eq (A : Matrix m n K) (b : m → K) (c : n → K) {x : n → K} {y : m → K}
    (hyA : ∀ j, ∑ i, y i * A i j = c j) :
    ∑ i, y i * b i - ∑ j, c j * x j = ∑ i, y i * (b i - ∑ j, A i j * x j) := by
  have : ∑ j, c j * x j = ∑ i, y i * ∑ j, A i j * x j := by
    simp only [← hyA, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [this, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **Complementary slackness.** -/
theorem complementary_slackness (A : Matrix m n K) (b : m → K) (c : n → K) {x : n → K}
    {y : m → K} (hx : ∀ i, ∑ j, A i j * x j ≤ b i) (hy : 0 ≤ y)
    (hyA : ∀ j, ∑ i, y i * A i j = c j) :
    ∑ j, c j * x j = ∑ i, y i * b i ↔ ∀ i, y i * (b i - ∑ j, A i j * x j) = 0 := by
  have hgap := gap_eq A b c (x := x) hyA
  have hnn : ∀ i ∈ univ, 0 ≤ y i * (b i - ∑ j, A i j * x j) := fun i _ =>
    mul_nonneg (hy i) (sub_nonneg.2 (hx i))
  constructor
  · intro h i
    have h0 : ∑ i, y i * (b i - ∑ j, A i j * x j) = 0 := by rw [← hgap, h, sub_self]
    exact (sum_eq_zero_iff_of_nonneg hnn).1 h0 i (mem_univ i)
  · intro h
    have h0 : ∑ i, y i * (b i - ∑ j, A i j * x j) = 0 := sum_eq_zero fun i _ => h i
    rw [h0, sub_eq_zero] at hgap
    exact hgap.symm

/-- **Gordan's theorem.** -/
theorem gordan (A : Matrix m n K) :
    (∃ x : n → K, ∀ i, ∑ j, A i j * x j < 0) ↔
      ¬ ∃ y : m → K, 0 ≤ y ∧ y ≠ 0 ∧ ∀ j, ∑ i, y i * A i j = 0 := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy0, hyne, hyA⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
      by_contra h; push Not at h; exact hyne (funext h)
    have hsum : ∑ i, y i * ∑ j, A i j * x j = 0 := by
      have := gap_eq A (fun _ => 0) (fun _ => 0) (x := x) hyA
      simp only [mul_zero, sum_const_zero, zero_mul, sub_self, zero_sub, mul_neg,
        sum_neg_distrib] at this
      linarith
    have hlt : ∑ i, y i * ∑ j, A i j * x j < ∑ _i : m, (0 : K) :=
      sum_lt_sum (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hy0 i) (hx i).le)
        ⟨i₀, mem_univ _, mul_neg_of_pos_of_neg (lt_of_le_of_ne (hy0 i₀) (Ne.symm hi₀)) (hx i₀)⟩
    rw [sum_const_zero, hsum] at hlt
    exact lt_irrefl _ hlt
  · intro h
    by_contra hx
    have hf : ¬ Feasible A (fun _ => (-1 : K)) := by
      rintro ⟨x, hx'⟩
      exact hx ⟨x, fun i => by
        have := hx' i; simp only [mulVec, dotProduct] at this; linarith⟩
    obtain ⟨y, hy0, hyA, hyb⟩ := certificate_of_not_feasible _ _ hf
    refine h ⟨y, hy0, fun hy => ?_, fun j => ?_⟩
    · rw [hy, zero_dotProduct] at hyb; exact lt_irrefl _ hyb
    · simpa [vecMul, dotProduct] using congrFun hyA j

end LPDuality
