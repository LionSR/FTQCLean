/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Dvir's finite-field Kakeya theorem

A **Kakeya set** in `𝔽_qⁿ` is a set `K` containing a full line in every direction: for every
`b ≠ 0` there is `a` with `a + t b ∈ K` for all `t ∈ 𝔽_q`.

**Theorem** (`Kakeya.choose_le_card`, Dvir 2009). A nonempty Kakeya set in `𝔽_qⁿ` has at least
`C(q + n - 1, n) ≥ qⁿ / n!` points.

**Proof (polynomial method).**

* **Vanishing lemma** (`Kakeya.eq_zero_of_vanish`). A polynomial `f` of total degree `e < q`
  vanishing on a Kakeya set is zero. Restricted to a line `a + t b ⊆ K`, `f` becomes a
  univariate polynomial of degree `≤ e < q` vanishing on all of `𝔽_q`, hence zero; its
  coefficient of `tᵉ` is the top homogeneous part `f_e(b)` (`Kakeya.coeff_line`). So `f_e`
  vanishes on all of `𝔽_qⁿ`, which the Combinatorial Nullstellensatz forbids when `f_e ≠ 0`.
* **Interpolation.** There are `C(q + n - 1, n)` monomials of degree `< q`
  (`Kakeya.card_monos`). If `|K|` were smaller, some nonzero combination of them would vanish
  on `K`, by linear algebra.

## References

* Z. Dvir, *On the size of Kakeya sets in finite fields*, J. Amer. Math. Soc. 22 (2009).
* L. Guth, *Polynomial Methods in Combinatorics*, AMS (2016), §2.
-/

open Finset MvPolynomial

namespace Kakeya

variable {F : Type*} [Field F] {ι : Type*}

/-- The polynomial `t ↦ f(a + t b)`. -/
noncomputable def line [Fintype ι] (f : MvPolynomial ι F) (a b : ι → F) : Polynomial F :=
  ∑ s ∈ f.support, Polynomial.C (f.coeff s) *
    ∏ i, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ s i

theorem eval_line [Fintype ι] (f : MvPolynomial ι F) (a b : ι → F) (t : F) :
    (line f a b).eval t = eval (a + t • b) f := by
  rw [line, eval_eq', Polynomial.eval_finsetSum]
  refine sum_congr rfl fun s _ => ?_
  simp [Polynomial.eval_prod, mul_comm t]

theorem degree_le_totalDegree {f : MvPolynomial ι F} {s : ι →₀ ℕ} (hs : s ∈ f.support) :
    s.degree ≤ f.totalDegree :=
  le_totalDegree hs

theorem natDegree_lin (a b : F) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  compute_degree

theorem natDegree_prod_le [Fintype ι] (a b : ι → F) (s : ι →₀ ℕ) :
    (∏ i, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ s i).natDegree ≤
      s.degree := by
  rw [Finsupp.degree_eq_sum]
  refine (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine Polynomial.natDegree_pow_le.trans ?_
  have := natDegree_lin (a i) (b i)
  nlinarith

theorem natDegree_line_le [Fintype ι] (f : MvPolynomial ι F) (a b : ι → F) :
    (line f a b).natDegree ≤ f.totalDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_prod_le a b s).trans (degree_le_totalDegree hs)

/-- `coeff_{∑ nᵢ} (∏ pᵢ) = ∏ coeff_{nᵢ} pᵢ` when `deg pᵢ ≤ nᵢ`. -/
theorem coeff_prod_sum {α : Type*} (u : Finset α) (p : α → Polynomial F) (n : α → ℕ)
    (h : ∀ i ∈ u, (p i).natDegree ≤ n i) :
    (∏ i ∈ u, p i).coeff (∑ i ∈ u, n i) = ∏ i ∈ u, (p i).coeff (n i) := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons a u ha ih =>
    rw [prod_cons, sum_cons, prod_cons,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (mem_cons_self a u))
        ((Polynomial.natDegree_prod_le _ _).trans
          (sum_le_sum fun i hi => h i (mem_cons_of_mem hi))),
      ih fun i hi => h i (mem_cons_of_mem hi)]

theorem coeff_prod_degree [Fintype ι] (a b : ι → F) (s : ι →₀ ℕ) :
    (∏ i, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ s i).coeff s.degree =
      ∏ i, b i ^ s i := by
  rw [Finsupp.degree_eq_sum, coeff_prod_sum _ _ _ fun i _ =>
    Polynomial.natDegree_pow_le.trans (by have := natDegree_lin (a i) (b i); nlinarith)]
  refine prod_congr rfl fun i _ => ?_
  have := Polynomial.coeff_pow_of_natDegree_le (m := s i) (natDegree_lin (a i) (b i))
  rw [mul_one] at this
  rw [this]
  simp

/-- The top coefficient of `t ↦ f(a + t b)` is the top homogeneous part of `f` at `b`. -/
theorem coeff_line [Fintype ι] (f : MvPolynomial ι F) (a b : ι → F) :
    (line f a b).coeff f.totalDegree = eval b (homogeneousComponent f.totalDegree f) := by
  rw [line, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, sum_filter]
  refine sum_congr rfl fun s hs => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), ← h, coeff_prod_degree]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    exact (natDegree_prod_le a b s).trans_lt
      (lt_of_le_of_ne (degree_le_totalDegree hs) h)

variable [Fintype F]

/-- **Vanishing lemma.** A polynomial of total degree `< q` vanishing on a nonempty Kakeya set
is zero. -/
theorem eq_zero_of_vanish [Finite ι] {K : Finset (ι → F)} (hne : K.Nonempty)
    (hK : ∀ b : ι → F, b ≠ 0 → ∃ a, ∀ t : F, a + t • b ∈ K) {f : MvPolynomial ι F}
    (hf : f.totalDegree < Fintype.card F) (hv : ∀ x ∈ K, eval x f = 0) : f = 0 := by
  cases nonempty_fintype ι
  by_contra hf0
  set e := f.totalDegree with he
  obtain ⟨s0, hs0, hs0e⟩ := exists_mem_eq_sup f.support (support_nonempty.mpr hf0)
    (fun s => s.sum fun _ e => e)
  have hs0d : s0.degree = e := hs0e.symm
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · obtain ⟨x, hx⟩ := hne
    have hC := totalDegree_eq_zero_iff_eq_C.mp he0
    have := hv x hx
    rw [hC, eval_C] at this
    exact hf0 (by rw [hC, this, C_0])
  set h := homogeneousComponent e f with hh
  have hcoeff : h.coeff s0 ≠ 0 := by
    rw [hh, coeff_homogeneousComponent, ite_eq_left_of_eq_true _ _ (eq_true hs0d)]
    exact mem_support_iff.mp hs0
  have hh0 : h ≠ 0 := fun h0 => hcoeff (by rw [h0]; simp)
  have hvan : ∀ b, eval b h = 0 := by
    intro b
    by_cases hb : b = 0
    · subst hb
      rw [show (0 : ι → F) = fun _ => 0 from rfl, eval_zero', constantCoeff_eq, hh,
        coeff_homogeneousComponent,
        ite_eq_right_of_eq_false _ _ (eq_false (by rw [map_zero]; omega))]
    · obtain ⟨a, ha⟩ := hK b hb
      have hl : line f a b = 0 := by
        refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ
          (fun t _ => by rw [eval_line]; exact hv _ (ha t)) ?_
        rw [card_univ]
        exact (natDegree_line_le f a b).trans_lt hf
      rw [hh, ← coeff_line f a b, hl, Polynomial.coeff_zero]
  have htot : h.totalDegree = s0.degree := by
    rw [hs0d, (homogeneousComponent_isHomogeneous e f).totalDegree hh0]
  obtain ⟨x, -, hx⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero h s0 hcoeff htot
    (fun _ => univ) (fun i => by
      rw [card_univ]
      refine lt_of_le_of_lt ?_ hf
      rw [← hs0d, Finsupp.degree_eq_sum]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact hx (hvan x)

/-- The monomials of degree `< q`. -/
noncomputable def monos [Fintype ι] [DecidableEq ι] (q : ℕ) : Finset (ι →₀ ℕ) :=
  (range q).biUnion fun e => univ.finsuppAntidiag e

theorem mem_monos [Fintype ι] [DecidableEq ι] {q : ℕ} {s : ι →₀ ℕ} :
    s ∈ monos q ↔ s.degree < q := by
  simp [monos, Finsupp.degree_eq_sum]

theorem sum_choose (n : ℕ) : ∀ Q : ℕ,
    ∑ e ∈ range (Q + 1), (n + e - 1).choose e = (n + Q).choose Q
  | 0 => by simp
  | Q + 1 => by
    rw [sum_range_succ, sum_choose n Q, show n + (Q + 1) - 1 = n + Q by omega,
      show n + (Q + 1) = (n + Q) + 1 by omega, Nat.choose_succ_succ']

theorem card_monos [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : 1 ≤ q) :
    #(monos (ι := ι) q) = (q + Fintype.card ι - 1).choose (Fintype.card ι) := by
  rw [monos, card_biUnion]
  · simp_rw [card_finsuppAntidiag_nat_eq_choose, card_univ]
    obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
    rw [sum_choose, show Q + 1 + Fintype.card ι - 1 = Fintype.card ι + Q by omega,
      Nat.choose_symm_add]
  · intro e _ e' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [mem_finsuppAntidiag] at hs hs'
    exact hne (hs.1.symm.trans hs'.1)

omit [Fintype F] in
/-- The polynomial with coefficients `c` on the monomials of `M`. -/
noncomputable def poly {M : Finset (ι →₀ ℕ)} (c : M → F) : MvPolynomial ι F :=
  ∑ s : M, monomial s.val (c s)

omit [Fintype F] in
theorem coeff_poly {M : Finset (ι →₀ ℕ)} (c : M → F) (s : M) : (poly c).coeff s.val = c s := by
  classical
  rw [poly, coeff_sum]
  simp_rw [coeff_monomial]
  rw [sum_eq_single s]
  · simp
  · intro u _ hu; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hu (Subtype.ext h))
  · simp

omit [Fintype F] in
/-- Evaluating `poly c` on `K`, as a linear map in `c`. -/
noncomputable def evalMap (M : Finset (ι →₀ ℕ)) (K : Finset (ι → F)) :
    (M → F) →ₗ[F] (K → F) where
  toFun c x := eval x.val (poly c)
  map_add' c c' := by
    funext x
    simp [poly, ← sum_add_distrib, map_add]
  map_smul' r c := by
    funext x
    simp [poly, mul_sum, eval_monomial, mul_assoc]

/-- **Dvir's Kakeya theorem.** A nonempty Kakeya set in `𝔽_qⁿ` has at least `C(q + n - 1, n)`
points. -/
theorem choose_le_card [Fintype ι] {K : Finset (ι → F)} (hne : K.Nonempty)
    (hK : ∀ b : ι → F, b ≠ 0 → ∃ a, ∀ t : F, a + t • b ∈ K) :
    (Fintype.card F + Fintype.card ι - 1).choose (Fintype.card ι) ≤ #K := by
  classical
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [← card_monos (ι := ι) hq]
  by_contra! hlt
  have hfin : Module.finrank F (K → F) <
      Module.finrank F (monos (ι := ι) (Fintype.card F) → F) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := evalMap _ K) hfin)
  obtain ⟨s, hs⟩ : ∃ s, c s ≠ 0 := by
    by_contra! h; exact hc0 (funext h)
  have hpoly : poly c ≠ 0 := fun h0 => hs (by rw [← coeff_poly c s, h0]; simp)
  apply hpoly
  refine eq_zero_of_vanish hne hK ?_ fun x hx => by
    have := congrFun (LinearMap.mem_ker.mp hc) ⟨x, hx⟩
    exact this
  have : (poly c).totalDegree ≤ Fintype.card F - 1 := by
    refine totalDegree_finsetSum_le fun u _ => (totalDegree_monomial_le _ _).trans ?_
    have := mem_monos.mp u.property
    rw [Finsupp.degree_apply] at this
    change u.val.sum (fun _ => id) ≤ _
    rw [Finsupp.sum]
    simp only [id]
    omega
  omega

end Kakeya
