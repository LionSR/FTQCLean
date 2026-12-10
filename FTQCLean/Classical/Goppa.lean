/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import FTQCLean.Binary.F2
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness

/-!
# Binary Goppa codes

Let `K ⊇ 𝔽₂` be a field of degree `m`, `β : ι → K` distinct points and `g ∈ K[X]` a polynomial
with no root among them. The binary **Goppa code** `Γ(β, g)` consists of the words
`c ∈ 𝔽₂^ι` with `∑ⱼ cⱼ / (X - βⱼ) ≡ 0 (mod g)`. Clearing the denominators, which are units
modulo `g`, this says `g ∣ ∑ⱼ cⱼ ∏_{k ≠ j} (X - β_k)` (`Goppa.code`, `Goppa.mem_code`).

* **Dimension** (`Goppa.card_le_finrank_add`): `Γ(β, g)` is the kernel of a map into
  `K[X] / (g)`, of dimension `m deg g` over `𝔽₂`, so `dim Γ ≥ n - m deg g`.
* **Distance** (`Goppa.le_hammingNorm`): if `c` has support `T` and `f = ∏_{j ∈ T} (X - βⱼ)`,
  the defining polynomial is `∏_{k ∉ T} (X - β_k) · f'` (`Goppa.res_eq`), and the first factor
  is prime to `g`. So `c ∈ Γ` iff `g ∣ f'`. Since `f` has distinct roots it is separable, so
  `f' ≠ 0`, and `deg g ≤ deg f' < |T|`.
* **Binary improvement** (`Goppa.two_mul_le_hammingNorm`): in characteristic two every
  derivative is a square, `f' = r²` (`Goppa.exists_derivative_eq_sq`; only even powers of `X`
  survive and the field is perfect). If `g` is squarefree, `g ∣ r²` forces `g ∣ r`, so
  `g² ∣ f'` and `2 deg g < |T|`.

With `|K| = 2^m`, `n ≤ 2^m` and `g` squarefree of degree `t`, the code has length `n`,
dimension at least `n - m t` and distance at least `2 t + 1` (`Goppa.binary`). Narrow-sense BCH
codes are the special case `g = X^{2t}` up to the squarefree improvement; Goppa codes are the
codes of the McEliece cryptosystem.

## References

* V. D. Goppa, *A new class of linear correcting codes*, Probl. Peredachi Inf. 6, 24 (1970).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 12 §3.
-/

open Finset Polynomial Module

namespace Goppa

variable {K ι : Type*} [Field K] [Algebra F2 K] [Fintype ι] [DecidableEq ι]

/-- The polynomial `∏_{j ∈ S} (X - βⱼ)`. -/
noncomputable def loc (β : ι → K) (S : Finset ι) : K[X] := ∏ j ∈ S, (X - C (β j))

/-- The polynomial `∑ⱼ cⱼ ∏_{k ≠ j} (X - β_k)`, which is `∑ⱼ cⱼ / (X - βⱼ)` with the
denominators cleared. -/
noncomputable def res (β : ι → K) : (ι → F2) →ₗ[F2] K[X] where
  toFun c := ∑ j, C (algebraMap F2 K (c j)) * loc β (univ.erase j)
  map_add' c c' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp [Algebra.smul_def, Finset.mul_sum, mul_assoc, Polynomial.algebraMap_apply]

theorem res_apply (β : ι → K) (c : ι → F2) :
    res β c = ∑ j, C (algebraMap F2 K (c j)) * loc β (univ.erase j) := rfl

/-- The binary Goppa code `Γ(β, g)`. -/
noncomputable def code (β : ι → K) (g : K[X]) : LinearCode F2 ι :=
  ((Ideal.span {g}).restrictScalars F2).comap (res β)

theorem mem_code {β : ι → K} {g : K[X]} {c : ι → F2} : c ∈ code β g ↔ g ∣ res β c := by
  simp [code, Ideal.mem_span_singleton]

/-- The defining polynomial of a binary word with support `T` is `∏_{k ∉ T} (X - β_k) · f'` with
`f = ∏_{j ∈ T} (X - βⱼ)`. -/
theorem res_eq (β : ι → K) (c : ι → F2) :
    res β c = loc β {j | c j = 0} * derivative (loc β {j | c j ≠ 0}) := by
  set T : Finset ι := {j | c j ≠ 0}
  have h1 : res β c = ∑ j ∈ T, loc β (univ.erase j) := by
    rw [res_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · have : c j = 1 := by revert hj; generalize c j = u; revert u; decide
      simp [this]
  rw [h1]
  simp only [loc]
  rw [derivative_prod_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hsplit : (univ.erase j : Finset ι) = ({j | c j = 0} : Finset ι) ∪ T.erase j := by
    ext k
    simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    by_cases hk : c k = 0
    · simp only [hk, true_or, iff_true]
      rintro rfl
      simp [T, hk] at hj
    · simp [hk]
  have hdisj : Disjoint ({j | c j = 0} : Finset ι) (T.erase j) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [T, hk] at hk'
  rw [hsplit, Finset.prod_union hdisj, derivative_X_sub_C, mul_one]

omit [Algebra F2 K] [Fintype ι] [DecidableEq ι] in
/-- A polynomial without roots among the `βⱼ` is prime to `∏_{j ∈ S} (X - βⱼ)`. -/
theorem isCoprime_loc {β : ι → K} {g : K[X]} (hg : ∀ j, g.eval (β j) ≠ 0) (S : Finset ι) :
    IsCoprime g (loc β S) :=
  IsCoprime.prod_right fun j _ =>
    ((irreducible_X_sub_C (β j)).coprime_iff_not_dvd.2 fun h => hg j (dvd_iff_isRoot.1 h)).symm

/-- Membership in the Goppa code is divisibility of `f'` by `g`. -/
theorem mem_code_iff_dvd {β : ι → K} {g : K[X]} (hg : ∀ j, g.eval (β j) ≠ 0) {c : ι → F2} :
    c ∈ code β g ↔ g ∣ derivative (loc β {j | c j ≠ 0}) := by
  rw [mem_code, res_eq]
  exact ⟨fun h => (isCoprime_loc hg _).dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

omit [Algebra F2 K] [Fintype ι] [DecidableEq ι] in
theorem natDegree_loc (β : ι → K) (S : Finset ι) : (loc β S).natDegree = S.card := by
  rw [loc, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (β j)]
  simp

omit [Algebra F2 K] [Fintype ι] [DecidableEq ι] in
/-- `f = ∏_{j ∈ T} (X - βⱼ)` with distinct roots has nonzero derivative when `T` is nonempty. -/
theorem derivative_loc_ne_zero {β : ι → K} (hβ : Function.Injective β) {S : Finset ι}
    (hS : S.Nonempty) : derivative (loc β S) ≠ 0 := by
  intro h0
  have hsep : (loc β S).Separable := separable_prod_X_sub_C_iff'.2 hβ.injOn
  rw [separable_def, h0] at hsep
  have := natDegree_eq_zero_of_isUnit (isCoprime_zero_right.1 hsep)
  rw [natDegree_loc] at this
  exact hS.card_pos.ne' this

omit [Algebra F2 K] [DecidableEq ι] in
theorem natDegree_le_of_dvd_derivative {β : ι → K} (hβ : Function.Injective β) {g : K[X]}
    {c : ι → F2} (hc0 : c ≠ 0) {n : ℕ} (h : g ^ n ∣ derivative (loc β {j | c j ≠ 0})) :
    n * g.natDegree + 1 ≤ hammingNorm c := by
  classical
  have hS : ({j | c j ≠ 0} : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hc0 (funext fun j => by simpa using h (Finset.mem_univ j))
  have h1 := natDegree_le_of_dvd h (derivative_loc_ne_zero hβ hS)
  have h2 := natDegree_derivative_le (loc β {j | c j ≠ 0})
  rw [natDegree_loc] at h2
  have h3 : (g ^ n).natDegree = n * g.natDegree := natDegree_pow g n
  have h4 : ({j | c j ≠ 0} : Finset ι).card = hammingNorm c := by
    simp only [hammingNorm]
  have := hS.card_pos
  omega

/-- **Goppa bound.** A nonzero codeword of `Γ(β, g)` has weight greater than `deg g`. -/
theorem le_hammingNorm {β : ι → K} (hβ : Function.Injective β) {g : K[X]}
    (hg : ∀ j, g.eval (β j) ≠ 0) {c : ι → F2} (hc : c ∈ code β g) (hc0 : c ≠ 0) :
    g.natDegree + 1 ≤ hammingNorm c := by
  have := natDegree_le_of_dvd_derivative hβ hc0 (n := 1) (by rwa [pow_one, ← mem_code_iff_dvd hg])
  simpa using this

omit [Algebra F2 K] [Fintype ι] [DecidableEq ι] in
/-- In characteristic two over a perfect field every derivative is a square. -/
theorem exists_derivative_eq_sq [Finite K] [CharP K 2] (f : K[X]) :
    ∃ r : K[X], derivative f = r ^ 2 := by
  have hdd : derivative (derivative f) = 0 := by
    ext i
    rw [coeff_derivative, coeff_derivative, coeff_zero]
    have : (((i + 1 : ℕ) : K) + 1) * ((i : K) + 1) = 0 := by
      rw [show (((i + 1 : ℕ) : K) + 1) * ((i : K) + 1) = (((i + 1) * (i + 1 + 1) : ℕ) : K) by
        push_cast; ring]
      exact (CharP.cast_eq_zero_iff K 2 _).2 (Nat.even_mul_succ_self (i + 1)).two_dvd
    rw [mul_assoc, this, mul_zero]
  set q := contract 2 (derivative f)
  have hq : expand K 2 q = derivative f := expand_contract 2 hdd two_ne_zero
  refine ⟨map ((frobeniusEquiv K 2).symm : K →+* K) q, ?_⟩
  rw [← map_frobenius_expand, map_expand, Polynomial.map_map, ← hq]
  congr 1
  ext i
  simp

/-- **Binary Goppa bound.** If `g` is squarefree, a nonzero codeword of `Γ(β, g)` has weight
greater than `2 deg g`. -/
theorem two_mul_le_hammingNorm [Finite K] {β : ι → K} (hβ : Function.Injective β) {g : K[X]}
    (hg : ∀ j, g.eval (β j) ≠ 0) (hsq : Squarefree g) {c : ι → F2} (hc : c ∈ code β g)
    (hc0 : c ≠ 0) : 2 * g.natDegree + 1 ≤ hammingNorm c := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap F2 K) 2).1 (ZMod.charP 2)
  refine natDegree_le_of_dvd_derivative hβ hc0 ?_
  obtain ⟨r, hr⟩ := exists_derivative_eq_sq (loc β {j | c j ≠ 0})
  have h1 := (mem_code_iff_dvd hg).1 hc
  rw [hr] at h1 ⊢
  exact pow_dvd_pow_of_dvd ((hsq.dvd_pow_iff_dvd two_ne_zero).1 h1) 2

theorem le_minDist [Finite K] {β : ι → K} (hβ : Function.Injective β) {g : K[X]}
    (hg : ∀ j, g.eval (β j) ≠ 0) (hsq : Squarefree g) :
    ((2 * g.natDegree + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (code β g : Set (ι → F2)) := by
  rw [LinearCode.natCast_le_minDist_iff]
  exact fun x hx hx0 => two_mul_le_hammingNorm hβ hg hsq hx hx0

/-- **Dimension of Goppa codes.** `dim Γ(β, g) ≥ n - m deg g` with `m = [K : 𝔽₂]`. -/
theorem card_le_finrank_add [Finite K] (β : ι → K) {g : K[X]} (hg0 : g ≠ 0) :
    Fintype.card ι ≤ finrank F2 (code β g) + finrank F2 K * g.natDegree := by
  have : Module.Finite F2 K := Module.Finite.of_finite
  have : Module.Finite K (K[X] ⧸ Ideal.span {g}) := (AdjoinRoot.powerBasis hg0).finite
  have : Module.Finite F2 (K[X] ⧸ Ideal.span {g}) := Module.Finite.trans K _
  set ψ := (Ideal.Quotient.mkₐ F2 (Ideal.span {g})).toLinearMap ∘ₗ res β
  have hker : LinearMap.ker ψ = code β g := by
    ext c
    simp [ψ, LinearMap.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      mem_code, Ideal.mem_span_singleton]
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 : finrank F2 (LinearMap.range ψ) ≤ finrank F2 K * g.natDegree := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [← Module.finrank_mul_finrank F2 K, finrank_quotient_span_eq_natDegree]
  rw [hker, Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- **Binary Goppa codes.** Over `K` with `|K| = 2^m`, a squarefree `g` of degree `t` without
roots among the distinct points `βⱼ` gives a code of dimension at least `n - m t` and distance
at least `2t + 1`. -/
theorem binary [Fintype K] {m : ℕ} (hK : Fintype.card K = 2 ^ m) {β : ι → K}
    (hβ : Function.Injective β) {g : K[X]} (hg : ∀ j, g.eval (β j) ≠ 0) (hsq : Squarefree g) :
    Fintype.card ι ≤ finrank F2 (code β g) + m * g.natDegree ∧
      ((2 * g.natDegree + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (code β g : Set (ι → F2)) := by
  have hm : finrank F2 K = m := by
    have := Module.card_eq_pow_finrank (K := F2) (V := K)
    rw [hK, ZMod.card] at this
    exact (Nat.pow_right_injective le_rfl this).symm
  refine ⟨?_, le_minDist hβ hg hsq⟩
  have := card_le_finrank_add β hsq.ne_zero
  rwa [hm] at this

end Goppa
