/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoderLower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Pair phases with random frames

Let qubits evolve with `exp (-i H)`, `H = ∑ J (a, b) Z_a Z_b`, between a random string of bit flips
and the same string. The result is a Pauli channel. The probability of the set `E` of `Z` errors is
`errorProb J E`, the squared Fourier coefficient of the phase as a function of the signs of the
qubits. That this is the channel is not proved here.

* `sum_errorProb_superset_le`: **the errors contain `S` with probability at most `(e R) ^ #S`**, if
  `R ≤ 1` bounds the row sums inside `S` of the strengths `|J (a, b)| + |J (b, a)|`, and twice the
  row sums inside `S` of the square of this matrix. The couplings have any signs. For couplings
  `(1 + d) ^ (-α)` in two dimensions with `1 < α ≤ 2` such an `R` exists for sparse sets `S`, but
  not for all sets, so the noise need not be locally stochastic.

The steps are:

* `expect_prod_lin_le`: the mean of a product of linear forms in random signs, with nonnegative
  coefficients, is at most `ρ ^ n` for `2 n` forms, if `ρ` bounds the row sums of their covariances.
* `sum_superset_le_topPart`: the weight of the Fourier coefficients of all sets that contain `S` is
  at most the mean square of `topPart S`.
* `norm_topPart_le`: a bound for `topPart S` of the phase by a sum over the sets of pairs inside
  `S`.
-/

open Finset
open scoped BigOperators

namespace PairPhases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Signs -/

theorem abs_sg (b : F2) : |F2.sign ℝ b| = 1 := by simp only [F2.sign_eq_ite]; split_ifs <;> norm_num

/-- The product of the signs of the bits in `T`. -/
def ch (T : Finset ι) (z : ι → F2) : ℝ := ∏ a ∈ T, F2.sign ℝ (z a)

omit [Fintype ι] in
theorem sg_mul_ch (b : ι) (T : Finset ι) (z : ι → F2) :
    F2.sign ℝ (z b) * ch T z = ch (symmDiff {b} T) z := by
  unfold ch
  by_cases h : b ∈ T
  · rw [← mul_prod_erase T _ h, ← mul_assoc, F2.sign_mul_self, one_mul]
    congr 1
    ext x; simp only [mem_erase, mem_symmDiff, mem_singleton]
    constructor
    · exact fun hx => Or.inr ⟨hx.2, hx.1⟩
    · rintro (⟨rfl, h2⟩ | h2)
      exacts [absurd h h2, ⟨h2.2, h2.1⟩]
  · rw [← prod_insert (f := fun a => F2.sign ℝ (z a)) h]
    congr 1
    ext x; simp only [mem_insert, mem_symmDiff, mem_singleton]
    constructor
    · rintro (rfl | h2)
      exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨h2, fun h3 => h (h3 ▸ h2)⟩]
    · rintro (h2 | h2)
      exacts [Or.inl h2.1, Or.inr h2.1]

/-! ### Moments of linear forms in random signs -/

/-- All correlations of `f` with products of signs are at most those of `F`. -/
def Dom (f F : (ι → F2) → ℝ) : Prop := ∀ T, |𝔼 z, f z * ch T z| ≤ 𝔼 z, F z * ch T z

/-- The linear form with the coefficients `c`. -/
def lin (c : ι → ℝ) (z : ι → F2) : ℝ := ∑ b, c b * F2.sign ℝ (z b)

theorem Dom.sg_mul {f F : (ι → F2) → ℝ} (h : Dom f F) (b : ι) :
    Dom (fun z => F2.sign ℝ (z b) * f z) fun z => F2.sign ℝ (z b) * F z := fun T => by
  have h1 : ∀ g : (ι → F2) → ℝ, 𝔼 z, F2.sign ℝ (z b) * g z * ch T z =
      𝔼 z, g z * ch (symmDiff {b} T) z := fun g => expect_congr rfl fun z _ => by
    rw [← sg_mul_ch]; ring
  rw [h1, h1]
  exact h _

theorem expect_lin_mul (c : ι → ℝ) (g : (ι → F2) → ℝ) :
    𝔼 z, lin c z * g z = ∑ b, c b * 𝔼 z, F2.sign ℝ (z b) * g z := by
  simp only [lin, sum_mul, mul_expect]
  rw [expect_sum_comm]
  exact sum_congr rfl fun b _ => expect_congr rfl fun z _ => by ring

theorem Dom.lin_mul {f F : (ι → F2) → ℝ} (h : Dom f F) {c C : ι → ℝ} (hc : ∀ b, |c b| ≤ C b) :
    Dom (fun z => lin c z * f z) fun z => lin C z * F z := fun T => by
  simp only [mul_assoc, expect_lin_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  have h1 := h.sg_mul b T
  simp only [mul_assoc] at h1
  exact mul_le_mul (hc b) h1 (abs_nonneg _) ((abs_nonneg _).trans (hc b))

theorem dom_one : Dom (fun _ : ι → F2 => (1 : ℝ)) fun _ => 1 := fun T => by
  have h0 : 0 ≤ 𝔼 z : ι → F2, 1 * ch T z := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact expect_nonneg fun z _ => by simp [ch]
    · refine le_of_eq ?_
      let e : Equiv.Perm (ι → F2) := Equiv.addRight (Pi.single b 1)
      have h1 : ∀ z, (1 : ℝ) * ch T (e z) = -(1 * ch T z) := fun z => by
        simp only [ch, one_mul]
        rw [← mul_prod_erase T _ hb, ← mul_prod_erase T (fun a => F2.sign ℝ (z a)) hb, ← neg_mul]
        congr 1
        · simp only [e, Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same, F2.sign_add]
          simp [F2.sign_eq_ite]
        · refine prod_congr rfl fun a ha => ?_
          simp [e, Pi.single_eq_of_ne (ne_of_mem_erase ha)]
      have h2 := Fintype.expect_equiv e (fun z => (1 : ℝ) * ch T (e z)) (fun z => 1 * ch T z)
        fun _ => rfl
      rw [expect_congr rfl fun z _ => h1 z, expect_neg_distrib] at h2
      linarith
  rw [abs_of_nonneg h0]

theorem Dom.nonneg {f F : (ι → F2) → ℝ} (h : Dom f F) : 0 ≤ 𝔼 z, F z := by
  have := (abs_nonneg _).trans (h ∅)
  simpa [ch] using this

theorem dom_prod {κ : Type*} (K : Finset κ) {c C : κ → ι → ℝ}
    (hc : ∀ k b, |c k b| ≤ C k b) :
    Dom (fun z => ∏ k ∈ K, lin (c k) z) fun z => ∏ k ∈ K, lin (C k) z := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using dom_one
  | insert k K hk ih => simpa only [prod_insert hk] using ih.lin_mul (hc k)

/-- One factor `z b` is paired with one of the forms. -/
theorem expect_sg_mul_prod_le {κ : Type*} [DecidableEq κ] (b : ι) (K : Finset κ) {C : κ → ι → ℝ}
    (hC : ∀ k a, 0 ≤ C k a) {g : (ι → F2) → ℝ} (hg : Dom g g)
    (hgb : ∀ z, g (z + Pi.single b 1) = g z) :
    𝔼 z, F2.sign ℝ (z b) * (g z * ∏ k ∈ K, lin (C k) z) ≤
      ∑ j ∈ K, C j b * 𝔼 z, g z * ∏ k ∈ K.erase j, lin (C k) z := by
  classical
  induction K using Finset.induction_on generalizing g with
  | empty =>
    rw [sum_empty]
    let e : Equiv.Perm (ι → F2) := Equiv.addRight (Pi.single b 1)
    have h1 : ∀ z, F2.sign ℝ (e z b) * (g (e z) * ∏ k ∈ (∅ : Finset κ), lin (C k) (e z)) =
        -(F2.sign ℝ (z b) * (g z * ∏ k ∈ (∅ : Finset κ), lin (C k) z)) := fun z => by
      have h2 : g (e z) = g z := hgb z
      have h3 : F2.sign ℝ (e z b) = -F2.sign ℝ (z b) := by
        simp only [e, Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same, F2.sign_add]
        simp [F2.sign_eq_ite]
      rw [h2, h3, prod_empty, prod_empty]; ring
    have h2 := Fintype.expect_equiv e _
      (fun z => F2.sign ℝ (z b) * (g z * ∏ k ∈ (∅ : Finset κ), lin (C k) z)) fun _ => rfl
    rw [expect_congr rfl fun z _ => h1 z, expect_neg_distrib] at h2
    linarith
  | insert m K hm ih =>
    set c := Function.update (C m) b 0 with hc
    have hc0 : ∀ a, 0 ≤ c a := fun a => by
      by_cases h : a = b
      · subst h; simp [hc]
      · simp [hc, Function.update_of_ne h, hC m a]
    have hsplit : ∀ z, lin (C m) z = C m b * F2.sign ℝ (z b) + lin c z := fun z => by
      unfold lin
      rw [← add_sum_erase univ _ (mem_univ b), ← add_sum_erase univ (fun a => c a * F2.sign ℝ (z a))
        (mem_univ b)]
      simp only [hc, Function.update_self, zero_mul, zero_add]
      congr 1
      exact sum_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
    have hg' : Dom (fun z => lin c z * g z) fun z => lin c z * g z :=
      hg.lin_mul fun a => (abs_of_nonneg (hc0 a)).le
    have hgb' : ∀ z, lin c (z + Pi.single b 1) * g (z + Pi.single b 1) = lin c z * g z :=
      fun z => by
      rw [hgb z]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      by_cases h : a = b
      · subst h; simp [hc]
      · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    have h1 := ih hg' hgb'
    have hG : ∀ K' : Finset κ, Dom (fun z => g z * ∏ k ∈ K', lin (C k) z)
        fun z => g z * ∏ k ∈ K', lin (C k) z := by
      intro K'
      induction K' using Finset.induction_on with
      | empty => simpa using hg
      | insert k K' hk ih' =>
        have := ih'.lin_mul (c := C k) (C := C k) fun a => (abs_of_nonneg (hC k a)).le
        simpa only [prod_insert hk, mul_left_comm (g _)] using this
    calc _ = C m b * 𝔼 z, g z * ∏ k ∈ K, lin (C k) z +
          𝔼 z, F2.sign ℝ (z b) * (lin c z * g z * ∏ k ∈ K, lin (C k) z) := by
          rw [mul_expect, ← expect_add_distrib]
          refine expect_congr rfl fun z _ => ?_
          rw [prod_insert hm, hsplit]
          linear_combination (C m b * g z * ∏ k ∈ K, lin (C k) z) * F2.sign_mul_self (R := ℝ)  (z b)
      _ ≤ C m b * 𝔼 z, g z * ∏ k ∈ K, lin (C k) z +
          ∑ j ∈ K, C j b * 𝔼 z, lin c z * g z * ∏ k ∈ K.erase j, lin (C k) z := by gcongr
      _ ≤ C m b * 𝔼 z, g z * ∏ k ∈ K, lin (C k) z +
          ∑ j ∈ K, C j b * 𝔼 z, g z * ∏ k ∈ (insert m K).erase j, lin (C k) z := by
          refine add_le_add le_rfl (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hC j b))
          have hjm : j ≠ m := fun h => hm (h ▸ hj)
          have h2 := ((hG (K.erase j)).sg_mul b).nonneg
          have h3 : 𝔼 z, g z * ∏ k ∈ (insert m K).erase j, lin (C k) z =
              C m b * 𝔼 z, F2.sign ℝ (z b) * (g z * ∏ k ∈ K.erase j, lin (C k) z) +
                𝔼 z, lin c z * g z * ∏ k ∈ K.erase j, lin (C k) z := by
            rw [mul_expect, ← expect_add_distrib]
            refine expect_congr rfl fun z _ => ?_
            rw [erase_insert_of_ne hjm.symm, prod_insert fun h => hm (mem_of_mem_erase h), hsplit]
            ring
          rw [h3]
          linarith [mul_nonneg (hC m b) h2]
      _ = _ := by rw [sum_insert hm, erase_insert hm]

/-- **Moments of nonnegative linear forms.** If for the forms in `K` the row sums of the matrix of
the products `∑ b, C i b * C j b` are at most `ρ`, the mean of the product of the forms is at most
`ρ ^ (#K / 2)`. -/
theorem expect_prod_lin_le {κ : Type*} {C : κ → ι → ℝ} (hC : ∀ k a, 0 ≤ C k a)
    {ρ : ℝ} (n : ℕ) (K : Finset κ) (hK : #K = 2 * n)
    (hρ : ∀ i ∈ K, ∑ j ∈ K, ∑ b, C i b * C j b ≤ ρ) :
    𝔼 z, ∏ k ∈ K, lin (C k) z ≤ ρ ^ n := by
  classical
  induction n generalizing K with
  | zero =>
    have h0 : K = ∅ := card_eq_zero.1 (by simpa using hK)
    simp [h0]
  | succ n ih =>
    obtain ⟨i, hi⟩ : K.Nonempty := card_pos.1 (by omega)
    have hinner : ∀ i j, 0 ≤ ∑ b, C i b * C j b := fun i j =>
      sum_nonneg fun b _ => mul_nonneg (hC i b) (hC j b)
    have hρ0 : 0 ≤ ρ := (sum_nonneg fun j _ => hinner i j).trans (hρ i hi)
    have h1 : 𝔼 z, ∏ k ∈ K, lin (C k) z ≤ ∑ j ∈ K.erase i, (∑ b, C i b * C j b) *
        𝔼 z, ∏ k ∈ (K.erase i).erase j, lin (C k) z := by
      calc _ = 𝔼 z, lin (C i) z * ∏ k ∈ K.erase i, lin (C k) z :=
            expect_congr rfl fun z _ => (mul_prod_erase K _ hi).symm
        _ = ∑ b, C i b * 𝔼 z, F2.sign ℝ (z b) * ∏ k ∈ K.erase i, lin (C k) z := expect_lin_mul _ _
        _ ≤ ∑ b, C i b * ∑ j ∈ K.erase i, C j b *
              𝔼 z, ∏ k ∈ (K.erase i).erase j, lin (C k) z := by
            refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hC i b)
            simpa only [one_mul] using expect_sg_mul_prod_le b (K.erase i) hC (g := fun _ => 1)
              dom_one fun _ => rfl
        _ = _ := by
            simp only [mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring
    calc _ ≤ _ := h1
      _ ≤ ∑ j ∈ K.erase i, (∑ b, C i b * C j b) * ρ ^ n := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ih _ ?_ fun a ha => ?_)
            (hinner i j)
          · rw [card_erase_of_mem hj, card_erase_of_mem hi]; omega
          · have haK := mem_of_mem_erase (mem_of_mem_erase ha)
            exact (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans (erase_subset _ _))
              fun j _ _ => hinner a j).trans (hρ a haK)
      _ ≤ ρ * ρ ^ n := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun j _ _ => hinner i j).trans (hρ i hi)) (pow_nonneg hρ0 n)
      _ = _ := (pow_succ' ρ n).symm

/-! ### Fourier coefficients -/

omit [Fintype ι] in
theorem ch_piecewise {S E : Finset ι} (h : S ⊆ E) (y z : ι → F2) :
    ch E (S.piecewise y z) = ch S y * ch (E \ S) z := by
  unfold ch
  rw [← prod_sdiff h, mul_comm]
  congr 1 <;> refine prod_congr rfl fun a ha => ?_
  · rw [piecewise_eq_of_mem _ _ _ ha]
  · rw [piecewise_eq_of_notMem _ _ _ (mem_sdiff.1 ha).2]

/-- The mean does not change if the values on `S` are averaged first. -/
theorem expect_piecewise (S : Finset ι) (f : (ι → F2) → ℂ) :
    𝔼 z, 𝔼 y, f (S.piecewise y z) = 𝔼 z, f z := by
  let e : (ι → F2) × (ι → F2) → (ι → F2) × (ι → F2) := fun q =>
    (S.piecewise q.2 q.1, S.piecewise q.1 q.2)
  have he : Function.Involutive e := fun q => by
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;>
      by_cases ha : a ∈ S <;> simp [e, ha]
  calc _ = 𝔼 q : (ι → F2) × (ι → F2), f (e q).1 := by
        rw [← univ_product_univ, expect_product]
    _ = 𝔼 q : (ι → F2) × (ι → F2), f q.1 :=
        Fintype.expect_equiv (Function.Involutive.toPerm e he) _ _ fun _ => rfl
    _ = _ := by rw [← univ_product_univ, expect_product]; simp

omit [DecidableEq ι] in
theorem sum_ch_mul_ch (z z' : ι → F2) :
    ∑ E : Finset ι, ch E z * ch E z' = if z = z' then 2 ^ Fintype.card ι else 0 := by
  classical
  have h1 : ∑ E : Finset ι, ch E z * ch E z' = ∏ a, (1 + F2.sign ℝ (z a) * F2.sign ℝ (z' a)) := by
    rw [prod_one_add, powerset_univ]
    exact sum_congr rfl fun E _ => by simp only [ch, prod_mul_distrib]
  rw [h1]
  split_ifs with h
  · subst h
    simp only [F2.sign_mul_self]
    norm_num
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    refine prod_eq_zero (mem_univ a) ?_
    have h2 : ∀ x y : F2, x ≠ y → (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0) := by decide
    rcases h2 _ _ ha with h3 | h3 <;> simp [F2.sign_eq_ite, h3.1, h3.2]

/-- **Parseval's identity** for two functions. -/
theorem sum_expect_mul_star (f g : (ι → F2) → ℂ) :
    ∑ E : Finset ι, (𝔼 z, f z * (ch E z : ℂ)) * star (𝔼 z, g z * (ch E z : ℂ)) =
      𝔼 z, f z * star (g z) := by
  have hN : (Fintype.card (ι → F2) : ℂ) = 2 ^ Fintype.card ι := by
    simp [ZMod.card]
  have h0 : (2 : ℂ) ^ Fintype.card ι ≠ 0 := by positivity
  simp only [Fintype.expect_eq_sum_div_card, hN, star_div₀, star_sum, star_mul', star_pow,
    Complex.star_def, Complex.conj_ofReal, map_ofNat]
  calc _ = ∑ E : Finset ι, ∑ z, ∑ z', f z * (starRingEnd ℂ) (g z') *
        ((ch E z * ch E z' : ℝ) : ℂ) / (2 ^ Fintype.card ι * 2 ^ Fintype.card ι) := by
        refine sum_congr rfl fun E _ => ?_
        rw [div_mul_div_comm, sum_mul_sum, sum_div]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_div]
        exact sum_congr rfl fun z' _ => by push_cast; ring
    _ = ∑ z, ∑ z', f z * (starRingEnd ℂ) (g z') *
        ((∑ E : Finset ι, ch E z * ch E z' : ℝ) : ℂ) /
          (2 ^ Fintype.card ι * 2 ^ Fintype.card ι) := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun z' _ => ?_
        rw [Complex.ofReal_sum, mul_sum, sum_div]
    _ = _ := by
        rw [sum_div]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_eq_single_of_mem z (mem_univ z) fun z' _ hz => by
          rw [sum_ch_mul_ch, ite_eq_right hz.symm]; simp]
        rw [sum_ch_mul_ch, ite_eq_left rfl]
        push_cast
        field_simp

/-- **Parseval's identity.** -/
theorem sum_norm_sq_expect (f : (ι → F2) → ℂ) :
    ∑ E : Finset ι, ‖𝔼 z, f z * (ch E z : ℂ)‖ ^ 2 = 𝔼 z, ‖f z‖ ^ 2 := by
  have h1 : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ((∑ E : Finset ι, ‖𝔼 z, f z * (ch E z : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ((𝔼 z, ‖f z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, sum_congr rfl fun E _ => h1 _, sum_expect_mul_star,
      Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
      sum_congr rfl fun z _ => h1 _, Complex.ofReal_natCast]
  exact_mod_cast h2

/-- The part of `f` with the signs of all sites in `S`, without these signs. -/
noncomputable def topPart (S : Finset ι) (f : (ι → F2) → ℂ) (z : ι → F2) : ℂ :=
  𝔼 y, (ch S y : ℂ) * f (S.piecewise y z)

/-- The weight of the Fourier coefficients of all sets that contain `S`. -/
theorem sum_superset_le_topPart (S : Finset ι) (f : (ι → F2) → ℂ) :
    ∑ E with S ⊆ E, ‖𝔼 z, f z * (ch E z : ℂ)‖ ^ 2 ≤ 𝔼 z, ‖topPart S f z‖ ^ 2 := by
  have h1 : ∀ E : Finset ι, S ⊆ E → 𝔼 z, f z * (ch E z : ℂ) =
      𝔼 z, topPart S f z * (ch (E \ S) z : ℂ) := fun E hE => by
    rw [← expect_piecewise S]
    refine expect_congr rfl fun z _ => ?_
    rw [topPart, expect_mul]
    refine expect_congr rfl fun y _ => ?_
    rw [ch_piecewise hE]; push_cast; ring
  rw [← sum_norm_sq_expect]
  rw [sum_congr rfl fun E hE => by rw [h1 E (mem_filter.1 hE).2]]
  rw [← sum_image (s := univ.filter (S ⊆ ·)) (g := fun E => E \ S)
    (f := fun E => ‖𝔼 z, topPart S f z * (ch E z : ℂ)‖ ^ 2) fun E hE E' hE' h => by
      have h2 := (mem_filter.1 (mem_coe.1 hE)).2
      have h3 := (mem_filter.1 (mem_coe.1 hE')).2
      rw [← sdiff_union_of_subset h2, ← sdiff_union_of_subset h3]
      exact congrArg (· ∪ S) h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

/-! ### Pair phases -/

/-- The energy `∑ J (a, b) s_a s_b` of the signs, over all ordered pairs of different sites. -/
def energy (J : ι × ι → ℝ) (z : ι → F2) : ℝ :=
  ∑ p with p.1 ≠ p.2, J p * (F2.sign ℝ (z p.1) * F2.sign ℝ (z p.2))

/-- The total strength of the coupling of two sites. -/
def strength (J : ι × ι → ℝ) (a b : ι) : ℝ := if a = b then 0 else |J (a, b)| + |J (b, a)|

/-- **The probability of the set `E` of `Z` errors** for the evolution with `energy J` and random
frames: the squared Fourier coefficient of the phase. -/
noncomputable def errorProb (J : ι × ι → ℝ) (E : Finset ι) : ℝ :=
  ‖𝔼 z, Complex.exp (-(Complex.I * energy J z)) * (ch E z : ℂ)‖ ^ 2

/-- The coefficients of the field at `a ∈ S` from the sites outside `S`. -/
def fieldCoef (J : ι × ι → ℝ) (S : Finset ι) (a b : ι) : ℝ :=
  if b ∈ S then 0 else J (a, b) + J (b, a)

/-- The pairs inside `S`. -/
def pairsIn (S : Finset ι) : Finset (ι × ι) := univ.filter fun p => p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S

theorem energy_piecewise (J : ι × ι → ℝ) (S : Finset ι) (y z : ι → F2) :
    energy J (S.piecewise y z) = ∑ p ∈ pairsIn S, J p * (F2.sign ℝ (y p.1) * F2.sign ℝ (y p.2)) +
      ∑ a ∈ S, F2.sign ℝ (y a) * lin (fieldCoef J S a) z +
        ∑ p with p.1 ≠ p.2 ∧ p.1 ∉ S ∧ p.2 ∉ S, J p * (F2.sign ℝ (z p.1) * F2.sign ℝ (z p.2)) := by
  have h1 : ∑ a ∈ S, F2.sign ℝ (y a) * lin (fieldCoef J S a) z =
      ∑ p : ι × ι, (if p.1 ∈ S ∧ p.2 ∉ S then J p * (F2.sign ℝ (y p.1) * F2.sign ℝ (z p.2)) else 0)
        +
        ∑ p : ι × ι, if p.2 ∈ S ∧ p.1 ∉ S then J p * (F2.sign ℝ (z p.1) * F2.sign ℝ (y p.2)) else 0
          := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right, ← sum_add_distrib,
      ← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter]
    rw [sum_eq_zero (s := univ.filter (· ∉ S)) fun a ha => by simp [(mem_filter.1 ha).2], add_zero]
    refine sum_congr rfl fun a ha => ?_
    rw [lin, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ S <;> simp [fieldCoef, ha, hb]
    ring
  rw [h1, energy, pairsIn, sum_filter, sum_filter, sum_filter, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases ha : p.1 ∈ S <;> by_cases hb : p.2 ∈ S <;> by_cases hp : p.1 = p.2 <;>
    simp [ha, hb, hp]

theorem expect_prod_site (A : Finset ι) (g : ι → F2 → ℂ) :
    𝔼 u : ι → F2, ∏ a ∈ A, g a (u a) = ∏ a ∈ A, 𝔼 t, g a t := by
  let g' : ι → F2 → ℂ := fun a t => if a ∈ A then g a t else 1
  have h1 : ∀ u : ι → F2, ∏ a ∈ A, g a (u a) = ∏ a, g' a (u a) := fun u => by
    simp only [g', prod_ite_mem, univ_inter]
  have h2 : ∏ a ∈ A, 𝔼 t, g a t = ∏ a, 𝔼 t, g' a t := by
    rw [← prod_subset (subset_univ A) fun a _ ha => by simp [g', ha]]
    exact prod_congr rfl fun a ha => by simp [g', ha]
  rw [h2, expect_congr rfl fun u _ => h1 u]
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  simp

/-- The mean over the sign of one site. -/
theorem norm_expect_site_le (h : ℝ) :
    ‖𝔼 t : F2, (F2.sign ℝ t : ℂ) * Complex.exp (-(Complex.I * (F2.sign ℝ t * h : ℝ)))‖ ≤ |h| := by
  have h1 : ∀ f : F2 → ℂ, ∑ t, f t = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [Fintype.expect_eq_sum_div_card, h1]
  have h2 : F2.sign ℝ 0 = 1 := by simp [F2.sign_eq_ite]
  have h3 : F2.sign ℝ 1 = -1 := by simp [F2.sign_eq_ite]
  have h4 : ((F2.sign ℝ 0 : ℂ) * Complex.exp (-(Complex.I * (F2.sign ℝ 0 * h : ℝ))) +
      (F2.sign ℝ 1 : ℂ) * Complex.exp (-(Complex.I * (F2.sign ℝ 1 * h : ℝ)))) / (Fintype.card F2 :
        ℂ) =
        -(Complex.I * (Real.sin h : ℂ)) := by
    rw [h2, h3, Complex.ofReal_sin, Complex.sin]
    simp only [ZMod.card]
    push_cast
    rw [show -(Complex.I * (1 * (h : ℂ))) = -(h : ℂ) * Complex.I by ring,
      show -(Complex.I * (-1 * (h : ℂ))) = (h : ℂ) * Complex.I by ring]
    linear_combination ((Complex.exp (-(h : ℂ) * Complex.I) -
      Complex.exp ((h : ℂ) * Complex.I)) / 2) * Complex.I_mul_I
  rw [h4, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_abs

/-- The sites in `A`, on which `r` does not depend, can be averaged first. -/
theorem norm_expect_prod_le {A S : Finset ι} (hA : A ⊆ S) {g : ι → F2 → ℂ}
    (hg : ∀ a t, ‖g a t‖ ≤ 1) {r : (ι → F2) → ℂ} {ρ : ℝ} (hr : ∀ y, ‖r y‖ ≤ ρ)
    (hrA : ∀ u y, r (A.piecewise u y) = r y) {H : ι → ℝ} (hH : ∀ a ∈ A, ‖𝔼 t, g a t‖ ≤ H a) :
    ‖𝔼 y, r y * ∏ a ∈ S, g a (y a)‖ ≤ ρ * ∏ a ∈ A, H a := by
  have hin : ∀ y, 𝔼 u, r (A.piecewise u y) * ∏ a ∈ S, g a (A.piecewise u y a) =
      r y * (∏ a ∈ S \ A, g a (y a)) * ∏ a ∈ A, 𝔼 t, g a t := fun y => by
    rw [← expect_prod_site, mul_expect]
    refine expect_congr rfl fun u _ => ?_
    rw [hrA, ← prod_sdiff hA, mul_assoc]
    congr 2 <;> refine prod_congr rfl fun a ha => ?_
    · rw [piecewise_eq_of_notMem _ _ _ (mem_sdiff.1 ha).2]
    · rw [piecewise_eq_of_mem _ _ _ ha]
  rw [← expect_piecewise A, expect_congr rfl fun y _ => hin y, ← expect_mul, norm_mul, norm_prod]
  refine mul_le_mul ?_ (prod_le_prod₀ (fun _ _ => norm_nonneg _) hH) (by positivity)
    ((norm_nonneg _).trans (hr 0))
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun y _ => ?_)
  rw [norm_mul, norm_prod]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hg a _)).trans (hr y)

/-- The sites of the pairs in `F`. -/
def sitesOf (F : Finset (ι × ι)) : Finset ι := F.image Prod.fst ∪ F.image Prod.snd

/-- **Expansion in the pairs inside `S`.** -/
theorem norm_topPart_le (J : ι × ι → ℝ) (S : Finset ι) (z : ι → F2) :
    ‖topPart S (fun z => Complex.exp (-(Complex.I * energy J z))) z‖ ≤
      ∑ F ∈ (pairsIn S).powerset, (∏ p ∈ F, |J p|) *
        ∏ a ∈ S \ sitesOf F, |lin (fieldCoef J S a) z| := by
  set h : ι → ℝ := fun a => lin (fieldCoef J S a) z
  set o : ℝ := ∑ p with p.1 ≠ p.2 ∧ p.1 ∉ S ∧ p.2 ∉ S, J p * (F2.sign ℝ (z p.1) * F2.sign ℝ (z p.2))
  let g : ι → F2 → ℂ := fun a t => (F2.sign ℝ t : ℂ) * Complex.exp (-(Complex.I * (F2.sign ℝ t * h a
    : ℝ)))
  let σ : (ι → F2) → ι × ι → ℝ := fun y p => F2.sign ℝ (y p.1) * F2.sign ℝ (y p.2)
  let c : Finset (ι × ι) → ℂ := fun F =>
    Complex.exp (-(Complex.I * o)) * ∏ p ∈ pairsIn S \ F, (Real.cos (J p) : ℂ)
  let r : Finset (ι × ι) → (ι → F2) → ℂ := fun F y =>
    ∏ p ∈ F, -(Complex.I * (σ y p : ℂ) * (Real.sin (J p) : ℂ))
  have hσ : ∀ y p, σ y p = 1 ∨ σ y p = -1 := fun y p => by
    simp only [σ, F2.sign_eq_ite]; split_ifs <;> norm_num
  have hpair : ∀ y p, Complex.exp (-(Complex.I * (J p * σ y p : ℝ))) =
      -(Complex.I * (σ y p : ℂ) * (Real.sin (J p) : ℂ)) + (Real.cos (J p) : ℂ) := fun y p => by
    rcases hσ y p with h1 | h1 <;> rw [h1]
    · rw [show -(Complex.I * ((J p * 1 : ℝ) : ℂ)) = ((-J p : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
      push_cast [Complex.cos_neg, Complex.sin_neg]; ring
    · rw [show -(Complex.I * ((J p * -1 : ℝ) : ℂ)) = ((J p : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
      push_cast; ring
  have hexp : ∀ y, (ch S y : ℂ) * Complex.exp (-(Complex.I * energy J (S.piecewise y z))) =
      ∑ F ∈ (pairsIn S).powerset, c F * (r F y * ∏ a ∈ S, g a (y a)) := fun y => by
    have h1 : -(Complex.I * (energy J (S.piecewise y z) : ℂ)) =
        ∑ p ∈ pairsIn S, -(Complex.I * (J p * σ y p : ℝ)) +
          ∑ a ∈ S, -(Complex.I * (F2.sign ℝ (y a) * h a : ℝ)) + -(Complex.I * o) := by
      have h2 : energy J (S.piecewise y z) = ∑ p ∈ pairsIn S, J p * σ y p +
          ∑ a ∈ S, F2.sign ℝ (y a) * h a + o := energy_piecewise J S y z
      rw [h2, sum_neg_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum]
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_sum, Complex.exp_sum,
      prod_congr rfl fun p _ => hpair y p, prod_add, sum_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun F _ => ?_
    simp only [c, r, g, prod_mul_distrib, ch, Complex.ofReal_prod]
    ring
  have hr : ∀ F y, ‖r F y‖ ≤ ∏ p ∈ F, |J p| := fun F y => by
    rw [norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    rcases hσ y p with h1 | h1 <;> rw [h1] <;> simpa using Real.abs_sin_le_abs
  have hc : ∀ F, ‖c F‖ ≤ 1 := fun F => by
    rw [norm_mul, norm_prod, show -(Complex.I * (o : ℂ)) = ((-o : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hg : ∀ a t, ‖g a t‖ ≤ 1 := fun a t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sg, one_mul,
      show -(Complex.I * ((F2.sign ℝ t * h a : ℝ) : ℂ)) =
        ((-(F2.sign ℝ t * h a) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [topPart, expect_congr rfl fun y _ => hexp y, expect_sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun F _ => ?_)
  rw [← mul_expect, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hc F)).trans ?_
  refine norm_expect_prod_le sdiff_subset hg (hr F) (fun u y => ?_) fun a _ =>
    norm_expect_site_le (h a)
  refine prod_congr rfl fun p hp => ?_
  have h2 : p.1 ∉ S \ sitesOf F := fun h => (mem_sdiff.1 h).2
    (mem_union_left _ (mem_image_of_mem _ hp))
  have h3 : p.2 ∉ S \ sitesOf F := fun h => (mem_sdiff.1 h).2
    (mem_union_right _ (mem_image_of_mem _ hp))
  simp only [σ, piecewise_eq_of_notMem _ _ _ h2, piecewise_eq_of_notMem _ _ _ h3]

/-- The mean of the product of the squares of the fields. -/
theorem expect_prod_field_sq_le (J : ι × ι → ℝ) {S A : Finset ι} (hA : A ⊆ S) {R : ℝ}
    (h2 : ∀ a ∈ S, 2 * ∑ a' ∈ S, ∑ b, strength J a b * strength J a' b ≤ R) :
    𝔼 z, (∏ a ∈ A, |lin (fieldCoef J S a) z|) ^ 2 ≤ R ^ #A := by
  have h0 : ∀ a b, 0 ≤ strength J a b := fun a b => by unfold strength; split_ifs <;> positivity
  let C : ι × Bool → ι → ℝ := fun k b => if b ∈ S then 0 else strength J k.1 b
  have hC0 : ∀ k b, 0 ≤ C k b := fun k b => by simp only [C]; split_ifs; exacts [le_rfl, h0 _ _]
  let c : ι × Bool → ι → ℝ := fun k b => if k.1 ∈ S then fieldCoef J S k.1 b else 0
  have hc : ∀ k b, |c k b| ≤ C k b := fun k b => by
    by_cases hk : k.1 ∈ S <;> by_cases hb : b ∈ S <;> simp only [c, C, fieldCoef, hk, hb, ite_true,
      ite_false, abs_zero, le_refl, h0]
    have hne : k.1 ≠ b := fun h => hb (by rw [← h]; exact hk)
    rw [strength, ite_eq_right hne]
    exact abs_add_le _ _
  calc _ = 𝔼 z, ∏ k ∈ A ×ˢ univ, lin (c k) z := expect_congr rfl fun z _ => by
        rw [prod_product, ← prod_pow]
        refine prod_congr rfl fun a ha => ?_
        have h3 : ∀ i, lin (c (a, i)) z = lin (fieldCoef J S a) z := fun i =>
          sum_congr rfl fun b _ => by simp only [c, hA ha, ite_true]
        simp only [h3, prod_const, card_univ, Fintype.card_bool, sq_abs]
    _ ≤ 𝔼 z, ∏ k ∈ A ×ˢ univ, lin (C k) z := by
        have := (le_abs_self _).trans (dom_prod (A ×ˢ (univ : Finset Bool)) hc ∅)
        simpa [ch] using this
    _ ≤ _ := by
        refine expect_prod_lin_le hC0 #A _ (by rw [card_product]; simp [mul_comm]) fun k hk => ?_
        refine le_trans ?_ (h2 k.1 (hA (mem_product.1 hk).1))
        have hCs : ∀ a b, C (a, true) b ≤ strength J a b ∧ C (a, false) b ≤ strength J a b :=
          fun a b => by simp only [C]; split_ifs <;> simp [h0]
        have hCk : ∀ b, C k b ≤ strength J k.1 b := fun b => by
          simp only [C]; split_ifs; exacts [h0 _ _, le_rfl]
        rw [sum_product, mul_sum]
        refine (sum_le_sum fun a _ => ?_).trans (sum_le_sum_of_subset_of_nonneg hA fun a _ _ =>
          mul_nonneg two_pos.le (sum_nonneg fun b _ => mul_nonneg (h0 _ _) (h0 _ _)))
        rw [Fintype.sum_bool, two_mul]
        exact add_le_add
          (sum_le_sum fun b _ => mul_le_mul (hCk b) (hCs a b).1 (hC0 _ _) (h0 _ _))
          (sum_le_sum fun b _ => mul_le_mul (hCk b) (hCs a b).2 (hC0 _ _) (h0 _ _))

/-- **The error sets that contain `S`.** Let `R ≤ 1` be a bound for the row sums of the strengths
inside `S`, and for twice the row sums of the square of the matrix of the strengths. Then the errors
contain `S` with probability at most `(e R) ^ #S`. -/
theorem sum_errorProb_superset_le (J : ι × ι → ℝ) (S : Finset ι) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (h1 : ∀ a ∈ S, ∑ b ∈ S, strength J a b ≤ R)
    (h2 : ∀ a ∈ S, 2 * ∑ a' ∈ S, ∑ b, strength J a b * strength J a' b ≤ R) :
    ∑ E with S ⊆ E, errorProb J E ≤ (Real.exp 1 * R) ^ #S := by
  set x := √R
  have hx0 : 0 < x := Real.sqrt_pos.2 hR0
  have hx1 : x ≤ 1 := Real.sqrt_le_one.2 hR1
  have hxR : x ^ 2 = R := Real.sq_sqrt hR0.le
  let α : Finset (ι × ι) → ℝ := fun F => ∏ p ∈ F, |J p|
  let ξ : Finset (ι × ι) → ℝ := fun F => x ^ #(S \ sitesOf F)
  let X : Finset (ι × ι) → (ι → F2) → ℝ := fun F z =>
    ∏ a ∈ S \ sitesOf F, |lin (fieldCoef J S a) z|
  have hα : ∀ F, 0 ≤ α F := fun F => prod_nonneg fun _ _ => abs_nonneg _
  have hξ : ∀ F, 0 < ξ F := fun F => pow_pos hx0 _
  set Pw := (pairsIn S).powerset
  set W₀ := ∑ F ∈ Pw, α F * ξ F
  have hW0 : 0 ≤ W₀ := sum_nonneg fun F _ => mul_nonneg (hα F) (hξ F).le
  -- the triangle inequality in the mean square
  have hmean : ∑ E with S ⊆ E, errorProb J E ≤ W₀ ^ 2 := by
    calc _ ≤ 𝔼 z, ‖topPart S (fun z => Complex.exp (-(Complex.I * energy J z))) z‖ ^ 2 :=
          sum_superset_le_topPart S _
      _ ≤ 𝔼 z, W₀ * ∑ F ∈ Pw, α F / ξ F * X F z ^ 2 := expect_le_expect fun z _ => by
          refine (pow_le_pow_left₀ (norm_nonneg _) (norm_topPart_le J S z) 2).trans ?_
          refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun F _ => mul_nonneg (hα F) (hξ F).le)
            (fun F _ => mul_nonneg (div_nonneg (hα F) (hξ F).le) (sq_nonneg _)) fun F _ =>
              le_of_eq ?_
          have := (hξ F).ne'
          simp only [α, X]
          field_simp
      _ = W₀ * ∑ F ∈ Pw, α F / ξ F * 𝔼 z, X F z ^ 2 := by
          rw [← mul_expect, expect_sum_comm]
          simp only [mul_expect]
      _ ≤ W₀ * W₀ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun F _ => ?_) hW0
          calc _ ≤ α F / ξ F * ξ F ^ 2 := by
                refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hα F) (hξ F).le)
                refine (expect_prod_field_sq_le J sdiff_subset h2).trans (le_of_eq ?_)
                rw [← hxR, ← pow_mul, ← pow_mul, mul_comm]
            _ = _ := by have := (hξ F).ne'; field_simp
      _ = _ := (sq _).symm
  -- the sum over the sets of pairs
  have hstr : 2 * ∑ p ∈ pairsIn S, |J p| ≤ #S * R := by
    have h3 : ∑ a ∈ S, ∑ b ∈ S, strength J a b = 2 * ∑ p ∈ pairsIn S, |J p| := by
      have h4 : ∑ p ∈ pairsIn S, |J p| =
          ∑ a ∈ S, ∑ b ∈ S, if a = b then 0 else |J (a, b)| := by
        rw [← sum_product' (f := fun a b => if a = b then 0 else |J (a, b)|),
          show pairsIn S = (S ×ˢ S).filter fun p => ¬ p.1 = p.2 by
            ext p; simp only [pairsIn, mem_filter, mem_univ, true_and, mem_product]; tauto,
          sum_filter]
        exact sum_congr rfl fun p _ => by split_ifs <;> simp_all
      have h5 : ∑ a ∈ S, ∑ b ∈ S, (if a = b then 0 else |J (b, a)|) =
          ∑ a ∈ S, ∑ b ∈ S, if a = b then 0 else |J (a, b)| := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp only [eq_comm]
      rw [h4, two_mul]
      nth_rw 2 [← h5]
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
        unfold strength; split_ifs <;> simp
    rw [← h3, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ h1
  have hsum : W₀ ≤ x ^ #S * Real.exp (∑ p ∈ pairsIn S, |J p| / R) := by
    calc W₀ ≤ ∑ F ∈ Pw, x ^ #S * ∏ p ∈ F, |J p| / R := sum_le_sum fun F _ => by
          have h3 : #S ≤ #(S \ sitesOf F) + 2 * #F := by
            have h4 := card_union_le (F.image Prod.fst) (F.image Prod.snd)
            have h5 := card_image_le (s := F) (f := Prod.fst)
            have h6 := card_image_le (s := F) (f := Prod.snd)
            have h7 := le_card_sdiff (sitesOf F) S
            simp only [sitesOf] at h7 ⊢
            omega
          rw [prod_div_distrib, prod_const, ← hxR, ← pow_mul, mul_div_assoc', le_div_iff₀
            (pow_pos hx0 _), mul_comm (x ^ #S), mul_assoc, ← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 h3) (hα F)
      _ = x ^ #S * ∏ p ∈ pairsIn S, (1 + |J p| / R) := by rw [← mul_sum, prod_one_add]
      _ ≤ _ := by
          rw [Real.exp_sum]
          gcongr with p
          rw [add_comm]; exact Real.add_one_le_exp _
  calc _ ≤ W₀ ^ 2 := hmean
    _ ≤ (x ^ #S * Real.exp (∑ p ∈ pairsIn S, |J p| / R)) ^ 2 := pow_le_pow_left₀ hW0 hsum 2
    _ = R ^ #S * Real.exp (2 * ∑ p ∈ pairsIn S, |J p| / R) := by
        rw [mul_pow, ← pow_mul, mul_comm #S, pow_mul, hxR, two_mul, Real.exp_add, sq (Real.exp _)]
    _ ≤ R ^ #S * Real.exp #S := by
        gcongr
        rw [← sum_div, ← mul_div_assoc, div_le_iff₀ hR0]
        exact hstr
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul, mul_one, mul_comm]

end PairPhases
