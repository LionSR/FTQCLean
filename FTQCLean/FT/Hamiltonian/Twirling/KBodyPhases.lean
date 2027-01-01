/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Twirling.PairPhases

/-!
# `k`-body phases with random frames

Let qubits evolve with `exp (-i H)`, `H = ∑_T J_T Z_T` with `Z_T = ∏_{a ∈ T} Z_a`, terms on any
sets `T` of qubits, between a random string of bit flips and the same string. As in
`FTQCLean.FT.Hamiltonian.Twirling.PairPhases` (whose Fourier set-up is used here), the result is a
Pauli `Z` channel whose probability of the error set `E` is the squared Fourier coefficient
`errorProbK J E` of the phase. That this is the channel is not proved here.

## Main result

* `sum_errorProbK_superset_le`: **the errors contain `S` with probability at most
  `(e ε) ^ (2 #S)`**, if `0 < ε ≤ 1` and every `a ∈ S` has
  `∑_{T ∋ a} |J_T| ε^{-#(T ∩ S)} ≤ 1`.

## Comparison

* With `KBodyThreshold` (Preskill's Hamiltonian noise, no frames, operator norms): the weighted
  criterion there gives the amplitude rate `ε`. Here the random frames turn amplitudes into
  probabilities, so the rate is squared, `(e ε)²` per site.
* Only the part `T ∩ S` of a term inside `S` is charged, not `#T`.
* No factorials enter, since the terms are indexed by sets.
* For pairs this is the absolute-summability part of `PairPhases.sum_errorProb_superset_le`. That
  theorem also handles the fields from outside `S` by their **square** sums (Gaussian domination,
  Wick's formula, `haf² ≤ perm`). For `k ≥ 3` the fields `∑_{T ∩ S = A} J_T Z_{T \ S}` are
  Rademacher chaoses of degree up to `k - 1`, whose moment sums run over even covers by hyperedges,
  not pairings. A square-summable version for `k ≥ 3` would need a hypergraph analogue of
  `haf² ≤ perm`; it is **open** (`docs/research/baths/kbody_random_frames.md`).
-/

open Finset
open scoped BigOperators

namespace KBodyPhases

open PairPhases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The energy `∑_T J_T ∏_{a ∈ T} s_a` of the signs. -/
def energyK (J : Finset ι → ℝ) (z : ι → F2) : ℝ := ∑ T, J T * ch T z

/-- The probability of the set `E` of `Z` errors: the squared Fourier coefficient of the phase. -/
noncomputable def errorProbK (J : Finset ι → ℝ) (E : Finset ι) : ℝ :=
  ‖𝔼 z, Complex.exp (-(Complex.I * energyK J z)) * (ch E z : ℂ)‖ ^ 2

/-- The field on the set `A ⊆ S` from the terms with `T ∩ S = A`. -/
def field (J : Finset ι → ℝ) (S A : Finset ι) (z : ι → F2) : ℝ :=
  ∑ T with T ∩ S = A, J T * ch (T \ S) z

/-- Its size: `κ_A = ∑_{T ∩ S = A} |J_T|`. -/
def kappa (J : Finset ι → ℝ) (S A : Finset ι) : ℝ := ∑ T with T ∩ S = A, |J T|

omit [Fintype ι] in
theorem ch_piecewise' (T S : Finset ι) (y z : ι → F2) :
    ch T (S.piecewise y z) = ch (T ∩ S) y * ch (T \ S) z := by
  unfold ch
  rw [← prod_filter_mul_prod_filter_not T (· ∈ S), filter_mem_eq_inter,
    show T.filter (· ∉ S) = T \ S by ext; simp]
  congr 1 <;> refine prod_congr rfl fun a ha => ?_
  · rw [piecewise_eq_of_mem _ _ _ (mem_inter.1 ha).2]
  · rw [piecewise_eq_of_notMem _ _ _ (mem_sdiff.1 ha).2]

omit [Fintype ι] [DecidableEq ι] in
theorem ch_eq_one_or (T : Finset ι) (z : ι → F2) : ch T z = 1 ∨ ch T z = -1 := by
  classical
  unfold ch
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> simp only [F2.sign_eq_ite] <;> split_ifs <;> simp

theorem abs_field_le (J : Finset ι → ℝ) (S A : Finset ι) (z : ι → F2) :
    |field J S A z| ≤ kappa J S A := by
  unfold field kappa
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => ?_)
  rw [abs_mul]
  rcases ch_eq_one_or (T \ S) z with h | h <;> rw [h] <;> simp

/-- The energy splits by the trace `A = T ∩ S` of the terms. -/
theorem energyK_piecewise (J : Finset ι → ℝ) (S : Finset ι) (y z : ι → F2) :
    energyK J (S.piecewise y z) =
      field J S ∅ z + ∑ A ∈ S.powerset.erase ∅, ch A y * field J S A z := by
  have hsplit : energyK J (S.piecewise y z) =
      ∑ A ∈ S.powerset, ch A y * field J S A z := by
    unfold energyK field
    simp_rw [ch_piecewise', mul_sum]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := S.powerset) (g := fun T => T ∩ S)
      (fun T _ => mem_powerset.2 inter_subset_right)]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with h
    · rw [h]; ring
    · rfl
  rw [hsplit, ← add_sum_erase _ _ (mem_powerset.2 (empty_subset S))]
  simp [ch]

/-- With a sign `c = ±1`, `exp (-i c h) = cos h - i c sin h`. -/
theorem exp_sign_mul {c : ℝ} (hc : c = 1 ∨ c = -1) (h : ℝ) :
    Complex.exp (-(Complex.I * ((c * h : ℝ) : ℂ))) =
      (Real.cos h : ℂ) + -(Complex.I * (c : ℂ) * (Real.sin h : ℂ)) := by
  rcases hc with rfl | rfl
  · rw [show -(Complex.I * (((1 : ℝ) * h : ℝ) : ℂ)) = ((-h : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    push_cast [Complex.cos_neg, Complex.sin_neg]; ring
  · rw [show -(Complex.I * (((-1 : ℝ) * h : ℝ) : ℂ)) = ((h : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    push_cast; ring

/-- The mean of `ch S y ∏_{A ∈ 𝓕} ch A y` vanishes unless the sets of `𝓕` cover `S`. -/
theorem expect_ch_mul_prod_eq_zero (S : Finset ι) (𝓕 : Finset (Finset ι))
    (h : ¬ S ⊆ 𝓕.biUnion id) :
    𝔼 y : ι → F2, ch S y * ∏ A ∈ 𝓕, ch A y = 0 := by
  obtain ⟨a, haS, haF⟩ := not_subset.1 h
  have hA : ∀ A ∈ 𝓕, a ∉ A := fun A hA haA => haF (mem_biUnion.2 ⟨A, hA, haA⟩)
  let e : (ι → F2) → (ι → F2) := fun y => Function.update y a (y a + 1)
  have h11 : (1 : F2) + 1 = 0 := by decide
  have he : Function.Involutive e := fun y => by
    funext b; by_cases hb : b = a
    · subst hb; simp [e, add_assoc, h11]
    · simp [e, hb]
  have hchA : ∀ (A : Finset ι) (y : ι → F2), a ∉ A → ch A (e y) = ch A y := fun A y haA =>
    prod_congr rfl fun b hb => by
      simp [e, Function.update_of_ne (fun h : b = a => haA (h ▸ hb))]
  have hchS : ∀ y, ch S (e y) = - ch S y := fun y => by
    unfold ch
    rw [← mul_prod_erase S (fun b => F2.sign ℝ (e y b)) haS,
      ← mul_prod_erase S (fun b => F2.sign ℝ (y b)) haS]
    have hrest : ∏ b ∈ S.erase a, F2.sign ℝ (e y b) = ∏ b ∈ S.erase a, F2.sign ℝ (y b) :=
      prod_congr rfl fun b hb => by simp [e, Function.update_of_ne (ne_of_mem_erase hb)]
    rw [hrest]
    simp only [e, Function.update_self, F2.sign_add]
    have : F2.sign ℝ 1 = -1 := by simp [F2.sign_eq_ite]
    rw [this]; ring
  have hflip : 𝔼 y : ι → F2, ch S y * ∏ A ∈ 𝓕, ch A y =
      𝔼 y : ι → F2, ch S (e y) * ∏ A ∈ 𝓕, ch A (e y) :=
    (Fintype.expect_equiv he.toPerm _ _ fun _ => rfl).symm
  simp_rw [hchS, fun y => prod_congr rfl fun A hA' => hchA A y (hA A hA'), neg_mul,
    expect_neg_distrib] at hflip
  linarith

theorem abs_expect_ch_mul_prod_le (S : Finset ι) (𝓕 : Finset (Finset ι)) :
    |𝔼 y : ι → F2, ch S y * ∏ A ∈ 𝓕, ch A y| ≤ 1 := by
  have h1 : ∀ (T : Finset ι) (y : ι → F2), |ch T y| = 1 := fun T y => by
    rcases ch_eq_one_or T y with h | h <;> rw [h] <;> simp
  have hb : ∀ y : ι → F2, |ch S y * ∏ A ∈ 𝓕, ch A y| ≤ 1 := fun y => by
    rw [abs_mul, abs_prod, h1, prod_congr rfl fun A _ => h1 A y]; simp
  refine abs_le.2 ⟨?_, ?_⟩
  · have := expect_le_expect (s := (univ : Finset (ι → F2)))
      (f := fun _ => (-1 : ℝ)) fun y _ => (abs_le.1 (hb y)).1
    rwa [expect_const univ_nonempty] at this
  · have := expect_le_expect (s := (univ : Finset (ι → F2)))
      (g := fun _ => (1 : ℝ)) fun y _ => (abs_le.1 (hb y)).2
    rwa [expect_const univ_nonempty] at this

/-- **Expansion in the covering families.** -/
theorem norm_topPart_le_cover (J : Finset ι → ℝ) (S : Finset ι) (z : ι → F2) :
    ‖topPart S (fun z => Complex.exp (-(Complex.I * energyK J z))) z‖ ≤
      ∑ 𝓕 ∈ (S.powerset.erase ∅).powerset with S ⊆ 𝓕.biUnion id,
        ∏ A ∈ 𝓕, kappa J S A := by
  set P := S.powerset.erase ∅
  let K : Finset (Finset ι) → ℂ := fun 𝓕 =>
    Complex.exp (-(Complex.I * (field J S ∅ z : ℂ))) *
      ((∏ A ∈ 𝓕, -(Complex.I * (Real.sin (field J S A z) : ℂ))) *
        ∏ A ∈ P \ 𝓕, (Real.cos (field J S A z) : ℂ))
  have hexp : ∀ y, (ch S y : ℂ) * Complex.exp (-(Complex.I * energyK J (S.piecewise y z))) =
      ∑ 𝓕 ∈ P.powerset, K 𝓕 * ((ch S y * ∏ A ∈ 𝓕, ch A y : ℝ) : ℂ) := fun y => by
    rw [energyK_piecewise]
    push_cast
    rw [mul_add, neg_add, Complex.exp_add, mul_sum, ← sum_neg_distrib, Complex.exp_sum]
    have hfac : ∀ A ∈ P, Complex.exp (-(Complex.I * ((ch A y : ℂ) * (field J S A z : ℂ)))) =
        -(Complex.I * (Real.sin (field J S A z) : ℂ)) * (ch A y : ℂ) +
          (Real.cos (field J S A z) : ℂ) := by
      intro A _
      have := exp_sign_mul (ch_eq_one_or A y) (field J S A z)
      push_cast at this ⊢; rw [this]; ring
    rw [prod_congr rfl hfac, prod_add, mul_sum, mul_sum]
    refine sum_congr rfl fun 𝓕 _ => ?_
    simp only [K, prod_mul_distrib]
    push_cast
    ring
  rw [topPart, expect_congr rfl fun y _ => hexp y, expect_sum_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun 𝓕 _ => ?_
  rw [← mul_expect, norm_mul]
  have hκ0 : 0 ≤ ∏ A ∈ 𝓕, kappa J S A :=
    prod_nonneg fun A _ => sum_nonneg fun _ _ => abs_nonneg _
  have hK : ‖K 𝓕‖ ≤ ∏ A ∈ 𝓕, kappa J S A := by
    have hexp1 : ‖Complex.exp (-(Complex.I * (field J S ∅ z : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (field J S ∅ z : ℂ)) = ((-field J S ∅ z : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hcos : ‖∏ A ∈ P \ 𝓕, (Real.cos (field J S A z) : ℂ)‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun A _ => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hsin : ‖∏ A ∈ 𝓕, -(Complex.I * (Real.sin (field J S A z) : ℂ))‖ ≤
        ∏ A ∈ 𝓕, kappa J S A := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun A _ => by
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_abs.trans (abs_field_le J S A z)
    simp only [K, norm_mul]
    rw [hexp1, one_mul]
    calc _ ≤ (∏ A ∈ 𝓕, kappa J S A) * 1 := mul_le_mul hsin hcos (norm_nonneg _) hκ0
      _ = _ := mul_one _
  split_ifs with hc
  · have hE : ‖𝔼 y : ι → F2, (((ch S y * ∏ A ∈ 𝓕, ch A y : ℝ)) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs]
      exact abs_expect_ch_mul_prod_le S 𝓕
    calc ‖K 𝓕‖ * _ ≤ (∏ A ∈ 𝓕, kappa J S A) * 1 := mul_le_mul hK hE (norm_nonneg _) hκ0
      _ = _ := mul_one _
  · rw [← Complex.ofReal_expect, expect_ch_mul_prod_eq_zero S 𝓕 hc]
    simp

/-- **The error sets that contain `S`, for `k`-body phases with random frames.** If
`0 < ε ≤ 1` and every `a ∈ S` has `∑_{T ∋ a} |J_T| ε^{-#(T ∩ S)} ≤ 1`, then the errors contain
`S` with probability at most `(e ε) ^ (2 #S)`. -/
theorem sum_errorProbK_superset_le (J : Finset ι → ℝ) (S : Finset ι) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hJ : ∀ a ∈ S, ∑ T with a ∈ T, |J T| * ε⁻¹ ^ #(T ∩ S) ≤ 1) :
    ∑ E with S ⊆ E, errorProbK J E ≤ (Real.exp 1 * ε) ^ (2 * #S) := by
  set P := S.powerset.erase ∅
  set x : Finset ι → ℝ := fun A => kappa J S A * ε⁻¹ ^ #A
  have hx0 : ∀ A, 0 ≤ x A := fun A => mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (pow_nonneg (inv_nonneg.2 hε.le) _)
  -- a covering family costs at most `ε ^ #S ∏ x_A`
  have hcover : ∀ 𝓕 ∈ P.powerset, S ⊆ 𝓕.biUnion id →
      ∏ A ∈ 𝓕, kappa J S A ≤ ε ^ #S * ∏ A ∈ 𝓕, x A := by
    intro 𝓕 _ hc
    have hcard : #S ≤ ∑ A ∈ 𝓕, #A := (card_le_card hc).trans card_biUnion_le
    have h1 : ∏ A ∈ 𝓕, kappa J S A = (∏ A ∈ 𝓕, x A) * ε ^ ∑ A ∈ 𝓕, #A := by
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun A _ => ?_
      simp only [x]
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, mul_one]
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.le hε1 hcard)
      (prod_nonneg fun A _ => hx0 A)
  -- the sum of the weights
  have hsumx : ∑ A ∈ P, x A ≤ #S := by
    have h1 : ∑ A ∈ P, x A = ∑ T with (T ∩ S).Nonempty, |J T| * ε⁻¹ ^ #(T ∩ S) := by
      simp only [x, kappa, sum_mul, sum_filter, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [sum_ite_eq]
      have hiff : T ∩ S ∈ P ↔ (T ∩ S).Nonempty := by
        rw [mem_erase, mem_powerset, ← ne_empty_iff_nonempty]
        exact ⟨fun h => h.1, fun h => ⟨h, inter_subset_right⟩⟩
      by_cases hne : (T ∩ S).Nonempty
      · simp only [hiff.2 hne, hne, ↓reduceIte]
      · simp only [show T ∩ S ∉ P from fun h => hne (hiff.1 h), hne, ↓reduceIte]
    rw [h1]
    calc ∑ T with (T ∩ S).Nonempty, |J T| * ε⁻¹ ^ #(T ∩ S)
        ≤ ∑ T, (#(T ∩ S) : ℝ) * (|J T| * ε⁻¹ ^ #(T ∩ S)) := by
          rw [sum_filter]
          refine sum_le_sum fun T _ => ?_
          have hw : 0 ≤ |J T| * ε⁻¹ ^ #(T ∩ S) :=
            mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.2 hε.le) _)
          split_ifs with hne
          · exact le_mul_of_one_le_left hw (by exact_mod_cast hne.card_pos)
          · exact mul_nonneg (Nat.cast_nonneg _) hw
      _ = ∑ a ∈ S, ∑ T with a ∈ T, |J T| * ε⁻¹ ^ #(T ∩ S) := by
          simp_rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul, one_mul]
          rw [sum_comm' (t' := S) (s' := fun a => univ.filter fun T => a ∈ T)]
          intro T a; simp [mem_inter, and_comm]
      _ ≤ ∑ _a ∈ S, (1 : ℝ) := sum_le_sum hJ
      _ = #S := by simp
  -- the bound for the top part
  have htop : ∀ z, ‖topPart S (fun z => Complex.exp (-(Complex.I * energyK J z))) z‖ ≤
      (Real.exp 1 * ε) ^ #S := fun z => by
    refine (norm_topPart_le_cover J S z).trans ?_
    calc ∑ 𝓕 ∈ P.powerset with S ⊆ 𝓕.biUnion id, ∏ A ∈ 𝓕, kappa J S A
        ≤ ∑ 𝓕 ∈ P.powerset with S ⊆ 𝓕.biUnion id, ε ^ #S * ∏ A ∈ 𝓕, x A :=
          sum_le_sum fun 𝓕 h𝓕 => hcover 𝓕 (mem_filter.1 h𝓕).1 (mem_filter.1 h𝓕).2
      _ ≤ ∑ 𝓕 ∈ P.powerset, ε ^ #S * ∏ A ∈ 𝓕, x A :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun 𝓕 _ _ =>
            mul_nonneg (pow_nonneg hε.le _) (prod_nonneg fun A _ => hx0 A)
      _ = ε ^ #S * ∏ A ∈ P, (1 + x A) := by rw [← mul_sum, prod_one_add]
      _ ≤ ε ^ #S * Real.exp (∑ A ∈ P, x A) := by
          rw [Real.exp_sum]
          refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun A _ => by linarith [hx0 A])
            (fun A _ => by rw [add_comm]; exact Real.add_one_le_exp _)) (pow_nonneg hε.le _)
      _ ≤ ε ^ #S * Real.exp #S :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsumx) (pow_nonneg hε.le _)
      _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul, mul_one, mul_comm]
  calc _ ≤ 𝔼 z, ‖topPart S (fun z => Complex.exp (-(Complex.I * energyK J z))) z‖ ^ 2 :=
        sum_superset_le_topPart S _
    _ ≤ 𝔼 _z : ι → F2, ((Real.exp 1 * ε) ^ #S) ^ 2 :=
        expect_le_expect fun z _ => pow_le_pow_left₀ (norm_nonneg _) (htop z) 2
    _ = _ := by rw [expect_const univ_nonempty, ← pow_mul, Nat.mul_comm]

end KBodyPhases
