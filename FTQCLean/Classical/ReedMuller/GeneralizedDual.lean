/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedMuller.Generalized
import FTQCLean.Classical.Dual

/-!
# Dimension and duality of generalized Reed–Muller codes

Let `K = GF(q)`. The evaluation vectors `x ↦ ∏_i x_i^{e_i}` of the `q^m` reduced monomials
(`0 ≤ e_i ≤ q - 1`) span all functions `K^m → K` (`MvPolynomial.map_restrict_dom_evalₗ`), so they
form a basis (`GRM.linearIndependent_mon`). The code `RM_q(r, m)` is spanned by the reduced
monomials of degree at most `r` (`GRM.code_eq_span`), hence

  `dim RM_q(r, m) = #{e ∈ {0, …, q-1}^m : ∑ e_i ≤ r}`   (`GRM.finrank_code`).

**Duality** (`GRM.dual_code`). If `r + s + 1 = m (q - 1)` then

  `RM_q(r, m)^⊥ = RM_q(s, m)`.

Orthogonality: `∑_{x ∈ K^m} x^e x^f = ∏_i ∑_{y ∈ K} y^{e_i + f_i}`, and `∑_y y^k = 0` for
`0 ≤ k < 2(q - 1)`, `k ≠ q - 1`; if every factor survived, every `e_i + f_i ≥ q - 1` and
`∑ (e_i + f_i) ≥ m (q - 1) > r + s`. Dimensions: `e ↦ (q - 1) - e` maps the exponents of degree
`> r` bijectively onto those of degree `≤ s`, so the two dimensions add up to `q^m`.

## References

* P. Delsarte, J.-M. Goethals and F. J. MacWilliams, *On generalized Reed–Muller codes and their
  relatives*, Inform. Control 16 (1970).
* E. F. Assmus and J. D. Key, *Polynomial codes and finite geometries*, Handbook of Coding
  Theory, Ch. 16 (1998).
-/

open Finset MvPolynomial Module

namespace GRM

/-- The reduced exponent vectors `{0, …, q - 1}^m`. -/
def exps (q m : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => range q

/-- The reduced exponent vectors of degree at most `r`. -/
def expsLE (q m r : ℕ) : Finset (Fin m → ℕ) := (exps q m).filter fun e => ∑ i, e i ≤ r

theorem mem_exps {q m : ℕ} {e : Fin m → ℕ} : e ∈ exps q m ↔ ∀ i, e i < q := by
  simp [exps, Fintype.mem_piFinset]

theorem card_exps (q m : ℕ) : #(exps q m) = q ^ m := by
  simp [exps, Fintype.card_piFinset]

/-- **Complementary exponents**: for `r + s + 1 = m (q - 1)` the numbers of reduced exponents of
degree `≤ r` and `≤ s` add up to `q^m`. -/
theorem card_expsLE_add {q m r s : ℕ} (h : r + s + 1 = m * (q - 1)) :
    #(expsLE q m r) + #(expsLE q m s) = q ^ m := by
  have h1 := card_filter_add_card_filter_not (s := exps q m) (fun e => ∑ i, e i ≤ r)
  rw [card_exps] at h1
  rw [← h1, expsLE]
  congr 1
  have hsum : ∀ e ∈ exps q m, ∑ i, (q - 1 - e i) + ∑ i, e i = m * (q - 1) := by
    intro e he
    rw [← sum_add_distrib, sum_congr rfl fun i _ => show q - 1 - e i + e i = q - 1 by
      have := mem_exps.1 he i
      omega, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hφ : ∀ e ∈ exps q m, (fun i => q - 1 - e i) ∈ exps q m := fun e he =>
    mem_exps.2 fun i => by have := mem_exps.1 he i; omega
  have hinv : ∀ e ∈ exps q m, (fun i => q - 1 - (fun i => q - 1 - e i) i) = e := by
    intro e he
    funext i
    have := mem_exps.1 he i
    simp only
    omega
  refine card_nbij' (fun e i => q - 1 - e i) (fun e i => q - 1 - e i) ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_coe, expsLE, mem_filter] at he ⊢
    refine ⟨hφ e he.1, ?_⟩
    have := hsum e he.1
    omega
  · intro e he
    simp only [mem_coe, expsLE, mem_filter] at he ⊢
    refine ⟨hφ e he.1, ?_⟩
    have := hsum e he.1
    omega
  · intro e he
    simp only [mem_coe, expsLE, mem_filter] at he
    exact hinv e he.1
  · intro e he
    simp only [mem_coe, mem_filter] at he
    exact hinv e he.1

variable {K : Type} [Field K] [Fintype K]

/-- The evaluation vector of the monomial `x^e`. -/
def mon {m : ℕ} (e : Fin m → ℕ) : (Fin m → K) → K := fun x => ∏ i, x i ^ e i

omit [Fintype K] in
theorem mon_eq_evalₗ {m : ℕ} (e : Fin m → ℕ) :
    (mon e : (Fin m → K) → K) =
      evalₗ K (Fin m) (monomial (Finsupp.equivFunOnFinite.symm e) 1) := by
  funext x
  simp only [mon, evalₗ_apply, eval_monomial, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

omit [Fintype K] in
theorem evalₗ_monomial {m : ℕ} (s : Fin m →₀ ℕ) (c : K) :
    evalₗ K (Fin m) (monomial s c) = c • mon (s : Fin m → ℕ) := by
  rw [mon_eq_evalₗ, Finsupp.equivFunOnFinite_symm_coe, ← map_smul, smul_monomial, smul_eq_mul,
    mul_one]

/-- `RM_q(r, m)` is spanned by the evaluations of the reduced monomials of degree at most `r`. -/
theorem code_eq_span (m r : ℕ) :
    code K m r = Submodule.span K (mon '' (expsLE (Fintype.card K) m r : Set (Fin m → ℕ))) := by
  classical
  apply le_antisymm
  · rintro c ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hp
    rw [mem_restrictTotalDegree] at h2
    have hq : 1 ≤ Fintype.card K := Fintype.card_pos
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [evalₗ_monomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ?_, rfl⟩)
    rw [mem_coe, expsLE, mem_filter, mem_exps]
    refine ⟨fun i => ?_, ?_⟩
    · have := (MvPolynomial.mem_restrictDegree _ _ _).1 h1 s hs i
      omega
    · have := le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
      omega
  · rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    rw [mem_coe, expsLE, mem_filter, mem_exps] at he
    refine ⟨monomial (Finsupp.equivFunOnFinite.symm e) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩,
      (mon_eq_evalₗ e).symm⟩
    · refine (MvPolynomial.mem_restrictDegree _ _ _).2 fun t ht i => ?_
      rw [support_monomial, ite_eq_right one_ne_zero, mem_singleton] at ht
      subst ht
      have := he.1 i
      rw [Finsupp.coe_equivFunOnFinite_symm]
      omega
    · rw [mem_restrictTotalDegree, totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simpa using he.2

theorem expsLE_eq_exps {m r : ℕ} (hr : m * (Fintype.card K - 1) ≤ r) :
    expsLE (Fintype.card K) m r = exps (Fintype.card K) m := by
  refine filter_true_of_mem fun e he => ?_
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  calc ∑ i, e i ≤ ∑ _i : Fin m, (Fintype.card K - 1) :=
        sum_le_sum fun i _ => by have := mem_exps.1 he i; omega
    _ = m * (Fintype.card K - 1) := by simp
    _ ≤ r := hr

omit [Fintype K] in
theorem range_mon {m : ℕ} (s : Finset (Fin m → ℕ)) :
    Set.range (fun e : s => (mon e.val : (Fin m → K) → K)) = mon '' (s : Set (Fin m → ℕ)) := by
  ext y
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

/-- **The monomial basis**: the evaluation vectors of the `q^m` reduced monomials are linearly
independent. -/
theorem linearIndependent_mon (m : ℕ) :
    LinearIndependent K fun e : (exps (Fintype.card K) m) => (mon e.val : (Fin m → K) → K) := by
  classical
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · have h := map_restrict_dom_evalₗ K (Fin m)
    have h2 : code K m (m * (Fintype.card K - 1)) = ⊤ := by
      rw [← h, code]
      congr 1
      refine inf_eq_left.2 fun p hp => ?_
      rw [mem_restrictTotalDegree]
      refine Finset.sup_le fun s hs => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      calc ∑ i, s i ≤ ∑ _i : Fin m, (Fintype.card K - 1) :=
            sum_le_sum fun i _ => (MvPolynomial.mem_restrictDegree _ _ _).1 hp s hs i
        _ = m * (Fintype.card K - 1) := by simp
    rw [← h2, code_eq_span, expsLE_eq_exps le_rfl, range_mon]
  · rw [Fintype.card_coe, card_exps, finrank_fintype_fun_eq_card, Fintype.card_fun,
      Fintype.card_fin]

/-- **The dimension of `RM_q(r, m)`**: the number of reduced exponents of degree at most `r`. -/
theorem finrank_code (m r : ℕ) : finrank K (code K m r) = #(expsLE (Fintype.card K) m r) := by
  have hli := (linearIndependent_mon (K := K) m).comp
    (fun e : (expsLE (Fintype.card K) m r) => (⟨e.val, (mem_filter.1 e.property).1⟩ :
      (exps (Fintype.card K) m))) (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have := finrank_span_eq_card hli
  rw [Fintype.card_coe] at this
  rw [code_eq_span, ← range_mon]
  exact this

/-- Power sums over `GF(q)`: `∑_y y^k = 0` for `k < 2(q - 1)`, `k ≠ q - 1`. -/
theorem sum_pow_eq_zero {k : ℕ} (hk : k < 2 * (Fintype.card K - 1))
    (hk' : k ≠ Fintype.card K - 1) : ∑ y : K, y ^ k = 0 := by
  rcases lt_or_gt_of_ne hk' with h | h
  · exact FiniteField.sum_pow_lt_card_sub_one K k h
  · have e : ∀ y : K, y ^ k = y ^ (k - (Fintype.card K - 1)) := by
      intro y
      by_cases hy : y = 0
      · rw [hy, zero_pow (by omega), zero_pow (by omega)]
      · conv_lhs => rw [show k = (k - (Fintype.card K - 1)) + (Fintype.card K - 1) by omega,
          pow_add, FiniteField.pow_card_sub_one_eq_one y hy, mul_one]
    rw [sum_congr rfl fun y _ => e y]
    exact FiniteField.sum_pow_lt_card_sub_one K _ (by omega)

/-- **Orthogonality of monomials.** -/
theorem mon_dotProduct_mon {m : ℕ} {e f : Fin m → ℕ} (he : ∀ i, e i < Fintype.card K)
    (hf : ∀ i, f i < Fintype.card K) (hef : ∑ i, e i + ∑ i, f i < m * (Fintype.card K - 1)) :
    (mon e : (Fin m → K) → K) ⬝ᵥ mon f = 0 := by
  classical
  have h1 : (mon e : (Fin m → K) → K) ⬝ᵥ mon f = ∏ i, ∑ y : K, y ^ (e i + f i) := by
    rw [Fintype.prod_sum, dotProduct]
    refine sum_congr rfl fun x _ => ?_
    simp only [mon, ← prod_mul_distrib, pow_add]
  rw [h1]
  by_contra hne
  have hall : ∀ i, Fintype.card K - 1 ≤ e i + f i := by
    intro i
    by_contra hlt
    push Not at hlt
    have := he i
    have := hf i
    exact hne (prod_eq_zero (mem_univ i) (sum_pow_eq_zero (by omega) (by omega)))
  have : m * (Fintype.card K - 1) ≤ ∑ i, e i + ∑ i, f i := by
    rw [← sum_add_distrib]
    calc m * (Fintype.card K - 1) = ∑ _i : Fin m, (Fintype.card K - 1) := by simp
      _ ≤ _ := sum_le_sum fun i _ => hall i
  omega

/-- **Duality of generalized Reed–Muller codes**: `RM_q(r, m)^⊥ = RM_q(s, m)` when
`r + s + 1 = m (q - 1)`. -/
theorem dual_code {m r s : ℕ} (h : r + s + 1 = m * (Fintype.card K - 1)) :
    LinearCode.dual (code K m r) = code K m s := by
  classical
  have hle : code K m s ≤ LinearCode.dual (code K m r) := by
    rw [code_eq_span m s, Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [mem_coe, expsLE, mem_filter, mem_exps] at hf
    rw [SetLike.mem_coe, LinearCode.mem_dual]
    intro x hx
    rw [code_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, he, rfl⟩ := hy
      rw [mem_coe, expsLE, mem_filter, mem_exps] at he
      exact mon_dotProduct_mon he.1 hf.1 (by omega)
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := LinearCode.finrank_dual_add_finrank (code K m r)
  rw [Fintype.card_fun, Fintype.card_fin, finrank_code] at h1
  have h2 := card_expsLE_add h
  rw [finrank_code]
  omega

end GRM
