/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Hermite interpolation

Let `x₁, …, x_s` be distinct points of a field `K` with multiplicities `μ₁, …, μ_s`, and
`N = ∑ μᵢ`. Write `P = ∏ (X - xᵢ)^{μᵢ}`, a monic polynomial of degree `N`.

* `HermiteInterp.eq_zero_of_dvd` : a polynomial of degree `< N` divisible by every
  `(X - xᵢ)^{μᵢ}` is zero.
* `HermiteInterp.existsUnique_dvd` (polynomial Chinese remaindering) : for any polynomials
  `qᵢ` there is a unique `p` of degree `< N` with `(X - xᵢ)^{μᵢ} ∣ p - qᵢ` for every `i`.
* `HermiteInterp.existsUnique_deriv` (**Hermite interpolation**, characteristic `0`) : for any
  data `y i k` (`k < μᵢ`) there is a unique `p` of degree `< N` with
  `p⁽ᵏ⁾(xᵢ) = y i k` for all `i` and `k < μᵢ`. The evaluation map from the `N`-dimensional
  space of polynomials of degree `< N` to the `N`-dimensional data space is injective, since
  `p⁽ᵏ⁾(xᵢ) = 0` for `k < μᵢ` means `(X - xᵢ)^{μᵢ} ∣ p`.

With all `μᵢ = 1` this is Lagrange interpolation; with one point it is the Taylor polynomial.
-/

open Polynomial Function

namespace HermiteInterp

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {x : ι → K} (μ : ι → ℕ)

/-- The node polynomial `∏ (X - xᵢ)^{μᵢ}`. -/
noncomputable def P (x : ι → K) : K[X] := ∏ i, (X - C (x i)) ^ μ i

omit [Fintype ι] in
lemma coprime (hx : Function.Injective x) :
    Pairwise (IsCoprime on fun i => (X - C (x i)) ^ μ i) :=
  fun _ _ h => (pairwise_coprime_X_sub_C hx h).pow

lemma P_monic : (P μ x).Monic :=
  monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C (x i)).pow (μ i)

lemma natDegree_P : (P μ x).natDegree = ∑ i, μ i := by
  rw [P, natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C (x i)).pow (μ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [natDegree_pow, natDegree_X_sub_C, mul_one]

lemma dvd_P (i : ι) : (X - C (x i)) ^ μ i ∣ P μ x :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- A polynomial of degree `< N` divisible by every `(X - xᵢ)^{μᵢ}` is zero. -/
theorem eq_zero_of_dvd (hx : Function.Injective x) {p : K[X]}
    (hp : p.degree < (∑ i, μ i : ℕ)) (h : ∀ i, (X - C (x i)) ^ μ i ∣ p) : p = 0 := by
  have hP : P μ x ∣ p :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij => coprime μ hx hij) fun i _ => h i
  by_contra h0
  have := degree_le_of_dvd hP h0
  rw [degree_eq_natDegree (P_monic μ).ne_zero, natDegree_P] at this
  exact lt_irrefl _ (this.trans_lt hp)

/-- **Polynomial Chinese remaindering.** For any `qᵢ` there is a unique `p` of degree `< N`
with `(X - xᵢ)^{μᵢ} ∣ p - qᵢ` for every `i`. -/
theorem existsUnique_dvd (hx : Function.Injective x) (q : ι → K[X]) :
    ∃! p : K[X], p.degree < (∑ i, μ i : ℕ) ∧ ∀ i, (X - C (x i)) ^ μ i ∣ p - q i := by
  have hI : Pairwise (IsCoprime on fun i => Ideal.span {(X - C (x i)) ^ μ i}) :=
    fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (coprime μ hx hij)
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hI q
  have hdeg : (r %ₘ P μ x).degree < (∑ i, μ i : ℕ) := by
    have := degree_modByMonic_lt r (P_monic μ (x := x))
    rwa [degree_eq_natDegree (P_monic μ).ne_zero, natDegree_P] at this
  have hmod : ∀ i, (X - C (x i)) ^ μ i ∣ r %ₘ P μ x - q i := by
    intro i
    have h1 := Ideal.mem_span_singleton.mp (hr i)
    have h2 : r %ₘ P μ x - q i = (r - q i) - P μ x * (r /ₘ P μ x) := by
      linear_combination modByMonic_add_div r (P μ x)
    rw [h2]
    exact dvd_sub h1 (dvd_mul_of_dvd_left (dvd_P μ i) _)
  refine ⟨r %ₘ P μ x, ⟨hdeg, hmod⟩, ?_⟩
  rintro p ⟨hp, hpq⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_dvd μ hx ((degree_sub_le _ _).trans_lt (max_lt hp hdeg)) fun i => ?_
  have := dvd_sub (hpq i) (hmod i)
  rwa [sub_sub_sub_cancel_right] at this

omit [Fintype ι] in
/-- In characteristic `0`, `(X - t)^m ∣ p` iff `p⁽ᵏ⁾(t) = 0` for all `k < m`. -/
theorem pow_dvd_iff [CharZero K] {p : K[X]} {t : K} {m : ℕ} :
    (X - C t) ^ m ∣ p ↔ ∀ k < m, (derivative^[k] p).IsRoot t := by
  by_cases hp : p = 0
  · subst hp
    simp
  rw [← le_rootMultiplicity_iff hp]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_le_iff, lt_rootMultiplicity_iff_isRoot_iterate_derivative hp]
    exact ⟨fun h k hk => h k (Nat.lt_succ_iff.mp hk), fun h k hk => h k (Nat.lt_succ_iff.mpr hk)⟩

/-- The Hermite data map `p ↦ (p⁽ᵏ⁾(xᵢ))_{i, k < μᵢ}` on polynomials of degree `< N`. -/
noncomputable def dataMap (x : ι → K) :
    degreeLT K (∑ i, μ i) →ₗ[K] (Σ i, Fin (μ i)) → K :=
  LinearMap.pi fun ik =>
    (leval (x ik.1)).comp ((derivative ^ (ik.2 : ℕ)).comp (Submodule.subtype _))

lemma dataMap_apply (p : degreeLT K (∑ i, μ i)) (ik : Σ i, Fin (μ i)) :
    dataMap μ x p ik = (derivative^[ik.2] (p : K[X])).eval (x ik.1) := by
  simp [dataMap, pow_apply_eq_iterate]

theorem dataMap_injective [CharZero K] (hx : Injective x) : Injective (dataMap μ x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have hdeg : (p : K[X]).degree < (∑ i, μ i : ℕ) := mem_degreeLT.mp p.property
  refine Subtype.ext (eq_zero_of_dvd μ hx hdeg fun i => pow_dvd_iff.mpr fun k hk => ?_)
  have := congrFun hp ⟨i, ⟨k, hk⟩⟩
  rwa [dataMap_apply] at this

theorem dataMap_bijective [CharZero K] (hx : Injective x) : Bijective (dataMap μ x) := by
  have : FiniteDimensional K (degreeLT K (∑ i, μ i)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv K _).symm
  refine ⟨dataMap_injective μ hx, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact dataMap_injective μ hx
  · rw [(degreeLTEquiv K _).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_fin]
    simp

/-- **Hermite interpolation.** In characteristic `0`, for any data `y i k` (`k < μᵢ`) there is a
unique polynomial `p` of degree `< ∑ μᵢ` with `p⁽ᵏ⁾(xᵢ) = y i k`. -/
theorem existsUnique_deriv [CharZero K] (hx : Injective x) (y : (i : ι) → Fin (μ i) → K) :
    ∃! p : K[X], p.degree < (∑ i, μ i : ℕ) ∧
      ∀ i (k : Fin (μ i)), (derivative^[k] p).eval (x i) = y i k := by
  obtain ⟨p, hp⟩ := (dataMap_bijective μ hx).2 fun ik => y ik.1 ik.2
  refine ⟨p, ⟨mem_degreeLT.mp p.property, fun i k => ?_⟩, ?_⟩
  · rw [← dataMap_apply μ p ⟨i, k⟩, hp]
  · rintro q ⟨hq, hqy⟩
    have := (dataMap_bijective μ hx).1 (a₁ := ⟨q, mem_degreeLT.mpr hq⟩) (a₂ := p) (by
      funext ik
      rw [dataMap_apply, hp]
      exact hqy ik.1 ik.2)
    exact congrArg Subtype.val this

end HermiteInterp
