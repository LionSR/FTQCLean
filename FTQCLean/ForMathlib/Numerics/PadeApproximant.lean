/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Padé approximants

Let `f` be a formal power series over a field `K`. An `[m/n]` **Padé form** of `f` is a pair of
polynomials `P, Q` with `deg P ≤ m`, `deg Q ≤ n`, `Q ≠ 0` and
`Q f - P = O(X^{m+n+1})` (`Pade.IsPadeForm`).

* `Pade.exists_isPadeForm` : Padé forms exist for every `m, n`. The `n` conditions on the
  coefficients `m+1, …, m+n` of `Q f` are linear in the `n + 1` coefficients of `Q`, so they have
  a nonzero solution; then `P` is the truncation of `Q f` below degree `m + 1`.
* `Pade.IsPadeForm.unique` : the Padé approximant `P / Q` is unique: any two forms satisfy
  `P Q' = P' Q`. Indeed `P Q' - P' Q = Q (Q' f - P') - Q' (Q f - P)` is divisible by
  `X^{m+n+1}` but has degree at most `m + n`.
* `Pade.isPadeForm_zero_iff` : the `[m/0]` approximant is the Taylor polynomial.
-/

open Polynomial

namespace Pade

variable {K : Type*} [Field K]

/-- `(P, Q)` is an `[m/n]` Padé form of `f`. -/
structure IsPadeForm (f : PowerSeries K) (m n : ℕ) (P Q : K[X]) : Prop where
  natDegree_num : P.natDegree ≤ m
  natDegree_den : Q.natDegree ≤ n
  den_ne_zero : Q ≠ 0
  coeff_eq_zero : ∀ k ≤ m + n,
    PowerSeries.coeff k ((Q : PowerSeries K) * f - (P : PowerSeries K)) = 0

/-- The linear conditions on the denominator: the coefficients `m + 1, …, m + n` of `Q f`. -/
noncomputable def cond (f : PowerSeries K) (m n : ℕ) : degreeLT K (n + 1) →ₗ[K] Fin n → K where
  toFun Q i := PowerSeries.coeff (m + 1 + i) (((Q : K[X]) : PowerSeries K) * f)
  map_add' Q₁ Q₂ := by
    funext i
    simp [Polynomial.coe_add, add_mul]
  map_smul' c Q := by
    funext i
    simp [Polynomial.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc]

/-- **Existence of Padé forms.** -/
theorem exists_isPadeForm (f : PowerSeries K) (m n : ℕ) : ∃ P Q, IsPadeForm f m n P Q := by
  have : FiniteDimensional K (degreeLT K (n + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv K (n + 1)).symm
  have hker : LinearMap.ker (cond f m n) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [(degreeLTEquiv K (n + 1)).finrank_eq]
    simp
  obtain ⟨Q, hQ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hQdeg : (Q : K[X]).degree < (n + 1 : ℕ) := mem_degreeLT.mp Q.property
  refine ⟨PowerSeries.trunc (m + 1) ((Q : K[X]) * f), Q, ?_, ?_, ?_, ?_⟩
  · exact Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ m)
  · have := natDegree_lt_iff_degree_lt (p := (Q : K[X])) (n := n + 1)
    by_cases h0 : (Q : K[X]) = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h0).mpr hQdeg)
  · exact fun h => hQ0 (Subtype.ext h)
  · intro k hk
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    by_cases hkm : k < m + 1
    · simp only [hkm, ↓reduceIte, sub_self]
    · simp only [hkm, ↓reduceIte, sub_zero]
      have hQk : PowerSeries.coeff (m + 1 + (k - (m + 1)))
          (((Q : K[X]) : PowerSeries K) * f) = 0 :=
        congrFun (LinearMap.mem_ker.mp hQ) ⟨k - (m + 1), by omega⟩
      rwa [show m + 1 + (k - (m + 1)) = k by omega] at hQk

/-- A polynomial of degree at most `N` divisible by `X^{N+1}` as a power series is zero. -/
lemma eq_zero_of_coeff {D : K[X]} {N : ℕ} (hD : D.natDegree ≤ N)
    (h : ∀ k ≤ N, PowerSeries.coeff k (D : PowerSeries K) = 0) : D = 0 := by
  ext k
  rw [coeff_zero]
  by_cases hk : k ≤ N
  · rw [← Polynomial.coeff_coe]; exact h k hk
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma coeff_mul_eq_zero {A E : PowerSeries K} {N : ℕ}
    (h : ∀ k ≤ N, PowerSeries.coeff k E = 0) : ∀ k ≤ N, PowerSeries.coeff k (A * E) = 0 := by
  obtain ⟨E', rfl⟩ : (PowerSeries.X : PowerSeries K) ^ (N + 1) ∣ E :=
    PowerSeries.X_pow_dvd_iff.mpr fun k hk => h k (by omega)
  intro k hk
  rw [mul_left_comm, PowerSeries.coeff_X_pow_mul']
  simp only [show ¬ N + 1 ≤ k by omega, ↓reduceIte]

/-- **Uniqueness of the Padé approximant.** Two `[m/n]` Padé forms define the same rational
function. -/
theorem IsPadeForm.unique {f : PowerSeries K} {m n : ℕ} {P Q P' Q' : K[X]}
    (h : IsPadeForm f m n P Q) (h' : IsPadeForm f m n P' Q') : P * Q' = P' * Q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_coeff (N := m + n) ?_ ?_
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := h.natDegree_num; have := h'.natDegree_den; omega)
    · exact natDegree_mul_le.trans (by have := h'.natDegree_num; have := h.natDegree_den; omega)
  · have key : ((P * Q' - P' * Q : K[X]) : PowerSeries K) =
        (Q : PowerSeries K) * ((Q' : PowerSeries K) * f - (P' : PowerSeries K)) -
          (Q' : PowerSeries K) * ((Q : PowerSeries K) * f - (P : PowerSeries K)) := by
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
      ring
    intro k hk
    rw [key, map_sub, coeff_mul_eq_zero h'.coeff_eq_zero k hk,
      coeff_mul_eq_zero h.coeff_eq_zero k hk, sub_zero]

/-- The `[m/0]` Padé forms are the nonzero constant multiples of the Taylor polynomial. -/
theorem isPadeForm_zero_iff {f : PowerSeries K} {m : ℕ} {P Q : K[X]} :
    IsPadeForm f m 0 P Q ↔ ∃ c ≠ 0, Q = C c ∧ P = C c * PowerSeries.trunc (m + 1) f := by
  constructor
  · intro h
    have hQ : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero h.natDegree_den
    have hc : Q.coeff 0 ≠ 0 := fun h0 => h.den_ne_zero (by rw [hQ, h0, C_0])
    refine ⟨Q.coeff 0, hc, hQ, ?_⟩
    ext k
    rw [coeff_C_mul, PowerSeries.coeff_trunc]
    by_cases hk : k < m + 1
    · have := h.coeff_eq_zero k (by omega)
      rw [hQ, map_sub, Polynomial.coe_C, PowerSeries.coeff_C_mul, Polynomial.coeff_coe,
        sub_eq_zero] at this
      simp only [hk, ↓reduceIte, this]
    · simp only [hk, ↓reduceIte, mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (by have := h.natDegree_num; omega)
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨?_, by rw [natDegree_C], fun h0 => hc (C_eq_zero.mp h0), ?_⟩
    · exact natDegree_C_mul_le _ _ |>.trans
        (Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ m))
    · intro k hk
      rw [map_sub, Polynomial.coe_C, PowerSeries.coeff_C_mul, Polynomial.coeff_coe, coeff_C_mul,
        PowerSeries.coeff_trunc]
      simp only [show k < m + 1 by omega, ↓reduceIte, sub_self]

end Pade
