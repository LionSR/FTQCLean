/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.BCHBound
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The key equation for decoding BCH and Reed–Solomon codes

Let errors of value `Y_i ≠ 0` sit at distinct nonzero **locators** `X_i` (`i ∈ T`). For a code
with zeros `α, …, α^{2t}` and `X_i = α^i`, the received word determines the **syndromes**
`S_j = ∑_{i ∈ T} Y_i X_i^j` for `1 ≤ j ≤ 2t`. With the syndrome polynomial
`S(x) = ∑_{j < 2t} S_{j+1} x^j`, the **error locator** `Λ(x) = ∏_{i ∈ T} (1 - X_i x)` and the
**error evaluator** `Ω(x) = ∑_{i ∈ T} Y_i X_i ∏_{l ≠ i} (1 - X_l x)`, we have:

* **The key equation** (`CyclicCode.KeyEq.key_equation`): `Λ S ≡ Ω (mod x^{2t})`.
* **Uniqueness** (`CyclicCode.KeyEq.locator_mul_eq`, `CyclicCode.KeyEq.locator_dvd`): if
  `|T| ≤ t`, every pair `(Λ', Ω')` with `Λ' S ≡ Ω' (mod x^{2t})`, `deg Λ' ≤ t`, `deg Ω' < t`
  satisfies `Λ Ω' = Λ' Ω`. Since `Λ` and `Ω` are coprime, `Λ ∣ Λ'`. So the error positions are
  roots of every solution (`CyclicCode.KeyEq.eval_eq_zero`), and the solution with
  `deg Λ' ≤ |T|` and `Λ'(0) = 1` is `Λ` itself (`CyclicCode.KeyEq.eq_locator`). This is what
  the Berlekamp–Massey and Sugiyama algorithms compute.
* **Forney's formula** (`CyclicCode.KeyEq.forney`): `Ω(X_i⁻¹) = -Y_i Λ'(X_i⁻¹)`, where `Λ'` is
  the formal derivative, and `Λ'(X_i⁻¹) ≠ 0`. So the error values follow.
* **Syndromes of received words** (`CyclicCode.KeyEq.aeval_toPoly_add`): for a codeword `c`
  of a code whose generator vanishes at `α^j`, `y = c + e` has syndrome
  `aeval (α^j) y = ∑_{i ∈ supp e} e_i (α^i)^j`; so the syndrome polynomial of the received word is
  that of the error (`syndrome_received`), and every key-equation solution computed from the
  received word vanishes at the inverse error locators (`eval_eq_zero_of_received`).
-/

open Polynomial Finset

namespace CyclicCode.KeyEq

variable {L : Type*} [Field L] {ι : Type*} [DecidableEq ι] (T : Finset ι) (X Y : ι → L)

/-- The error locator `Λ(x) = ∏_{i ∈ T} (1 - X_i x)`. -/
noncomputable def locator : L[X] := ∏ i ∈ T, (1 - C (X i) * Polynomial.X)

/-- The error evaluator `Ω(x) = ∑_{i ∈ T} Y_i X_i ∏_{l ≠ i} (1 - X_l x)`. -/
noncomputable def evaluator : L[X] :=
  ∑ i ∈ T, C (Y i * X i) * ∏ l ∈ T.erase i, (1 - C (X l) * Polynomial.X)

/-- The syndrome polynomial `∑_{j < m} S_{j+1} x^j` with `S_j = ∑_{i ∈ T} Y_i X_i^j`. -/
noncomputable def syndrome (m : ℕ) : L[X] :=
  ∑ j ∈ range m, C (∑ i ∈ T, Y i * X i ^ (j + 1)) * Polynomial.X ^ j

omit [DecidableEq ι] in
theorem syndrome_eq (m : ℕ) :
    syndrome T X Y m =
      ∑ i ∈ T, C (Y i * X i) * ∑ j ∈ range m, (C (X i) * Polynomial.X) ^ j := by
  simp only [syndrome, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← C_pow, pow_succ, ← mul_assoc, C_mul, C_mul, C_mul]
  ring

/-- **The key equation.** `Λ S ≡ Ω (mod x^m)`. -/
theorem key_equation (m : ℕ) :
    Polynomial.X ^ m ∣ locator T X * syndrome T X Y m - evaluator T X Y := by
  have h : locator T X * syndrome T X Y m - evaluator T X Y =
      ∑ i ∈ T, C (Y i * X i) * (∏ l ∈ T.erase i, (1 - C (X l) * Polynomial.X)) *
        (-(C (X i) * Polynomial.X) ^ m) := by
    rw [syndrome_eq, evaluator, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [locator, ← Finset.mul_prod_erase T _ hi]
    have := mul_neg_geom_sum (C (X i) * Polynomial.X) m
    linear_combination (C (Y i * X i) * ∏ l ∈ T.erase i, (1 - C (X l) * Polynomial.X)) * this
  rw [h]
  refine Finset.dvd_sum fun i _ => Dvd.dvd.mul_left ?_ _
  rw [mul_pow, ← neg_mul]
  exact Dvd.intro_left _ rfl

omit [DecidableEq ι] in
theorem natDegree_locator_le : (locator T X).natDegree ≤ #T := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  refine (natDegree_sub_le _ _).trans ?_
  simp only [natDegree_one, zero_le, max_eq_right]
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem natDegree_prod_erase_le (i : ι) :
    (∏ l ∈ T.erase i, (1 - C (X l) * Polynomial.X)).natDegree ≤ #(T.erase i) := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans (by simp)
  refine (natDegree_sub_le _ _).trans ?_
  simp only [natDegree_one, zero_le, max_eq_right]
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem natDegree_evaluator_lt (hT : T.Nonempty) : (evaluator T X Y).natDegree < #T := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := #T - 1) fun i hi => ?_) ?_
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_erase_le T X i).trans ?_)
    rw [card_erase_of_mem hi]
  · have := hT.card_pos
    omega

/-- **Uniqueness.** If `|T| ≤ t` and `(Λ', Ω')` solves the key equation modulo `x^{2t}` with
`deg Λ' ≤ t` and `deg Ω' < t`, then `Λ Ω' = Λ' Ω`. -/
theorem locator_mul_eq {t : ℕ} (hT : #T ≤ t) {Λ' Ω' : L[X]}
    (h : Polynomial.X ^ (2 * t) ∣ Λ' * syndrome T X Y (2 * t) - Ω')
    (hΛ : Λ'.natDegree ≤ t) (hΩ : Ω'.natDegree < t) :
    locator T X * Ω' = Λ' * evaluator T X Y := by
  have hdvd : Polynomial.X ^ (2 * t) ∣ locator T X * Ω' - Λ' * evaluator T X Y := by
    have h1 := key_equation T X Y (2 * t)
    have : locator T X * Ω' - Λ' * evaluator T X Y =
        Λ' * (locator T X * syndrome T X Y (2 * t) - evaluator T X Y) -
          locator T X * (Λ' * syndrome T X Y (2 * t) - Ω') := by ring
    rw [this]
    exact dvd_sub (h1.mul_left _) (h.mul_left _)
  have hlt : (locator T X * Ω' - Λ' * evaluator T X Y).natDegree < 2 * t := by
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (natDegree_mul_le).trans_lt ?_
      have := natDegree_locator_le T X
      omega
    · refine (natDegree_mul_le).trans_lt ?_
      rcases T.eq_empty_or_nonempty with hT0 | hT0
      · simp only [evaluator, hT0, sum_empty, natDegree_zero]
        omega
      · have := natDegree_evaluator_lt T X Y hT0
        omega
  have h0 := eq_zero_of_dvd_of_natDegree_lt hdvd (by rwa [natDegree_X_pow])
  exact sub_eq_zero.1 h0

variable {T X Y}

theorem eval_inv_prod_erase (hX : ∀ i ∈ T, X i ≠ 0) (hinj : Set.InjOn X T) {i : ι} (hi : i ∈ T) :
    (∏ l ∈ T.erase i, (1 - C (X l) * Polynomial.X)).eval (X i)⁻¹ ≠ 0 := by
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun l hl => ?_
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h' : X l * (X i)⁻¹ = 1 := by linear_combination -h
  rw [mul_inv_eq_one₀ (hX i hi)] at h'
  exact (Finset.ne_of_mem_erase hl) (hinj (Finset.mem_of_mem_erase hl) hi h')

omit [DecidableEq ι] in
theorem eval_inv_factor {i l : ι} (hX : X i ≠ 0) (hil : l = i) :
    (1 - C (X l) * Polynomial.X).eval (X i)⁻¹ = 0 := by
  subst hil
  simp [mul_inv_cancel₀ hX]

theorem eval_inv_prod_erase_of_ne {i l : ι} (hX : X i ≠ 0) (hi : i ∈ T) (hli : l ≠ i) :
    (∏ m ∈ T.erase l, (1 - C (X m) * Polynomial.X)).eval (X i)⁻¹ = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hli.symm, hi⟩) (eval_inv_factor hX rfl)

theorem eval_evaluator (hX : ∀ i ∈ T, X i ≠ 0) {i : ι} (hi : i ∈ T) :
    (evaluator T X Y).eval (X i)⁻¹ =
      Y i * X i * (∏ l ∈ T.erase i, (1 - C (X l) * Polynomial.X)).eval (X i)⁻¹ := by
  rw [evaluator, eval_finsetSum, Finset.sum_eq_single i (fun l _ hli => by
    rw [eval_mul, eval_inv_prod_erase_of_ne (hX i hi) hi hli, mul_zero]) (fun h => absurd hi h),
    eval_mul, eval_C]

/-- The locator and the evaluator are coprime. -/
theorem isCoprime_locator_evaluator (hX : ∀ i ∈ T, X i ≠ 0) (hY : ∀ i ∈ T, Y i ≠ 0)
    (hinj : Set.InjOn X T) : IsCoprime (locator T X) (evaluator T X Y) := by
  refine IsCoprime.prod_left fun i hi => ?_
  have hfac : (1 - C (X i) * Polynomial.X) = C (-X i) * (Polynomial.X - C (X i)⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (hX i hi), C_neg, C_neg, C_1]
    ring
  rw [hfac]
  refine IsCoprime.mul_left (isCoprime_one_left.of_isCoprime_of_dvd_left
    (C_dvd_iff_dvd_coeff _ _ |>.2 fun _ => ?_)) ?_
  · exact ⟨_, (mul_inv_cancel_left₀ (neg_ne_zero.2 (hX i hi)) _).symm⟩
  · rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot,
      eval_evaluator hX hi]
    exact mul_ne_zero (mul_ne_zero (hY i hi) (hX i hi)) (eval_inv_prod_erase hX hinj hi)

omit [DecidableEq ι] in
/-- **The error locator divides every solution of the key equation.** -/
theorem locator_dvd (hX : ∀ i ∈ T, X i ≠ 0) (hY : ∀ i ∈ T, Y i ≠ 0) (hinj : Set.InjOn X T)
    {t : ℕ} (hT : #T ≤ t) {Λ' Ω' : L[X]}
    (h : Polynomial.X ^ (2 * t) ∣ Λ' * syndrome T X Y (2 * t) - Ω')
    (hΛ : Λ'.natDegree ≤ t) (hΩ : Ω'.natDegree < t) : locator T X ∣ Λ' := by
  classical
  have heq := locator_mul_eq T X Y hT h hΛ hΩ
  exact (isCoprime_locator_evaluator hX hY hinj).dvd_of_dvd_mul_right ⟨Ω', heq.symm⟩

omit [DecidableEq ι] in
/-- **Error positions are roots of every solution.** -/
theorem eval_eq_zero (hX : ∀ i ∈ T, X i ≠ 0) (hY : ∀ i ∈ T, Y i ≠ 0) (hinj : Set.InjOn X T)
    {t : ℕ} (hT : #T ≤ t) {Λ' Ω' : L[X]}
    (h : Polynomial.X ^ (2 * t) ∣ Λ' * syndrome T X Y (2 * t) - Ω')
    (hΛ : Λ'.natDegree ≤ t) (hΩ : Ω'.natDegree < t) {i : ι} (hi : i ∈ T) :
    Λ'.eval (X i)⁻¹ = 0 := by
  obtain ⟨q, hq⟩ := locator_dvd hX hY hinj hT h hΛ hΩ
  rw [hq, eval_mul, locator, eval_prod, Finset.prod_eq_zero hi (eval_inv_factor (hX i hi) rfl),
    zero_mul]

omit [DecidableEq ι] in
theorem eval_zero_locator : (locator T X).eval 0 = 1 := by
  simp [locator, eval_prod]

omit [DecidableEq ι] in
theorem locator_ne_zero : locator T X ≠ 0 := fun h => by
  have := eval_zero_locator (T := T) (X := X)
  rw [h, eval_zero] at this
  exact zero_ne_one this

omit [DecidableEq ι] in
theorem natDegree_locator (hX : ∀ i ∈ T, X i ≠ 0) : (locator T X).natDegree = #T := by
  have h1 : ∀ i ∈ T, (1 - C (X i) * Polynomial.X).natDegree = 1 := fun i hi => by
    have : (1 : L[X]) - C (X i) * Polynomial.X = C (-X i) * Polynomial.X + C 1 := by
      rw [C_neg, C_1]
      ring
    rw [this, natDegree_add_C, natDegree_C_mul_X _ (neg_ne_zero.2 (hX i hi))]
  have hnz : ∀ i ∈ T, (1 - C (X i) * Polynomial.X) ≠ 0 := fun i hi h => by
    have := h1 i hi
    rw [h, natDegree_zero] at this
    exact zero_ne_one this
  rw [locator, natDegree_prod _ _ hnz, Finset.sum_congr rfl h1]
  simp

omit [DecidableEq ι] in
/-- **The locator is the normalized solution of least degree.** A solution `Λ'` of the key
equation with `deg Λ' ≤ |T|` and `Λ'(0) = 1` is the error locator. -/
theorem eq_locator (hX : ∀ i ∈ T, X i ≠ 0) (hY : ∀ i ∈ T, Y i ≠ 0) (hinj : Set.InjOn X T)
    {t : ℕ} (hT : #T ≤ t) {Λ' Ω' : L[X]}
    (h : Polynomial.X ^ (2 * t) ∣ Λ' * syndrome T X Y (2 * t) - Ω')
    (hΛ : Λ'.natDegree ≤ #T) (hΩ : Ω'.natDegree < t) (h0 : Λ'.eval 0 = 1) :
    Λ' = locator T X := by
  obtain ⟨q, hq⟩ := locator_dvd hX hY hinj hT h (hΛ.trans hT) hΩ
  have hΛ0 : Λ' ≠ 0 := fun h' => by rw [h', eval_zero] at h0; exact zero_ne_one h0
  have hq0 : q ≠ 0 := fun h' => hΛ0 (by rw [hq, h', mul_zero])
  have hdeg := congrArg natDegree hq
  rw [natDegree_mul locator_ne_zero hq0, natDegree_locator hX] at hdeg
  have hqdeg : q.natDegree = 0 := by omega
  rw [natDegree_eq_zero] at hqdeg
  obtain ⟨c, rfl⟩ := hqdeg
  have hc : c = 1 := by
    have := congrArg (eval 0) hq
    rwa [eval_mul, eval_zero_locator, eval_C, one_mul, h0, eq_comm] at this
  rw [hq, hc, C_1, mul_one]

/-- **Forney's formula.** `Ω(X_i⁻¹) = -Y_i Λ'(X_i⁻¹)` with `Λ'(X_i⁻¹) ≠ 0`, so the error value is
`Y_i = -Ω(X_i⁻¹) / Λ'(X_i⁻¹)`. -/
theorem forney (hX : ∀ i ∈ T, X i ≠ 0) (hinj : Set.InjOn X T) {i : ι} (hi : i ∈ T) :
    (derivative (locator T X)).eval (X i)⁻¹ ≠ 0 ∧
      (evaluator T X Y).eval (X i)⁻¹ = -Y i * (derivative (locator T X)).eval (X i)⁻¹ := by
  have hder : (derivative (locator T X)).eval (X i)⁻¹ =
      -X i * (∏ l ∈ T.erase i, (1 - C (X l) * Polynomial.X)).eval (X i)⁻¹ := by
    rw [locator, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single i
      (fun l _ hli => by rw [eval_mul, eval_inv_prod_erase_of_ne (hX i hi) hi hli, zero_mul])
      (fun h => absurd hi h), eval_mul]
    simp only [derivative_sub, derivative_one, derivative_C_mul_X, zero_sub, eval_neg, eval_C]
    ring
  refine ⟨?_, ?_⟩
  · rw [hder]
    exact mul_ne_zero (neg_ne_zero.2 (hX i hi)) (eval_inv_prod_erase hX hinj hi)
  · rw [hder, eval_evaluator hX hi]
    ring

/-! ### Syndromes of received words -/

variable {K : Type*} [Field K] [Algebra K L] {n : ℕ} [NeZero n]

/-- **Syndromes of a received word.** If `g` vanishes at `β` with `β^n = 1` and `c ∈ gen g`,
the syndrome of `c + e` at `β` is that of the error `e`. -/
theorem aeval_toPoly_add [DecidableEq K] {g : K[X]} {c e : ZMod n → K} (hc : c ∈ gen n g) {β : L}
    (hβn : β ^ n = 1) (hβ : aeval β g = 0) :
    aeval β (toPoly K (c + e)) = ∑ i ∈ univ.filter (fun i => e i ≠ 0),
      algebraMap K L (e i) * (β ^ i.val) := by
  have hadd : toPoly K (c + e) = toPoly K c + toPoly K e := by
    simp [toPoly, Finset.sum_add_distrib]
  rw [hadd, map_add, aeval_toPoly_eq_zero hc hβn hβ, zero_add, aeval_toPoly]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
  simp only [mem_filter, mem_univ, true_and, not_not] at hi
  rw [hi, map_zero, zero_mul]

/-- **The received syndrome polynomial.** If `g` vanishes at `α, …, α^{m}` (`α` a primitive
`n`-th root of unity) and `c ∈ gen g`, the syndrome polynomial computed from `y = c + e` is the
syndrome polynomial of the error pattern `e` with locators `α^i` and values `e_i`. -/
theorem syndrome_received [DecidableEq K] {α : L} (hα : IsPrimitiveRoot α n) {g : K[X]} {m : ℕ}
    (hroots : ∀ j < m, aeval (α ^ (j + 1)) g = 0) {c : ZMod n → K} (hc : c ∈ gen n g)
    (e : ZMod n → K) :
    ∑ j ∈ range m, C (aeval (α ^ (j + 1)) (toPoly K (c + e))) * Polynomial.X ^ j =
      syndrome (univ.filter fun i => e i ≠ 0) (fun i => α ^ i.val)
        (fun i => algebraMap K L (e i)) m := by
  unfold syndrome
  refine Finset.sum_congr rfl fun j hj => ?_
  have hβn : (α ^ (j + 1)) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  rw [aeval_toPoly_add hc hβn (hroots j (Finset.mem_range.1 hj))]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm i.val]

/-- **Locating the errors from the received word.** Let `g` vanish at `α, …, α^{2t}` and let
`y = c + e` with `c ∈ gen g` and at most `t` errors. Every solution `(Λ', Ω')` of the key equation
`Λ' S_y ≡ Ω' (mod x^{2t})` for the received syndrome polynomial `S_y`, with `deg Λ' ≤ t` and
`deg Ω' < t`, vanishes at `α^{-i}` for every error position `i`. -/
theorem eval_eq_zero_of_received [DecidableEq K] {α : L} (hα : IsPrimitiveRoot α n) {g : K[X]}
    {t : ℕ} (hroots : ∀ j < 2 * t, aeval (α ^ (j + 1)) g = 0) {c e : ZMod n → K}
    (hc : c ∈ gen n g) (he : hammingNorm e ≤ t) {Λ' Ω' : L[X]}
    (h : Polynomial.X ^ (2 * t) ∣
      Λ' * (∑ j ∈ range (2 * t), C (aeval (α ^ (j + 1)) (toPoly K (c + e))) * Polynomial.X ^ j) -
        Ω')
    (hΛ : Λ'.natDegree ≤ t) (hΩ : Ω'.natDegree < t) {i : ZMod n} (hi : e i ≠ 0) :
    Λ'.eval (α ^ i.val)⁻¹ = 0 := by
  rw [syndrome_received hα hroots hc e] at h
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  exact eval_eq_zero (T := univ.filter fun i => e i ≠ 0) (X := fun i => α ^ i.val)
    (fun i _ => pow_ne_zero _ hα0)
    (fun i hi => by simpa using (mem_filter.1 hi).2)
    (fun i _ i' _ h => ZMod.val_injective n (hα.pow_inj (ZMod.val_lt i) (ZMod.val_lt i') h))
    he h hΛ hΩ (by simpa using hi)

end CyclicCode.KeyEq
