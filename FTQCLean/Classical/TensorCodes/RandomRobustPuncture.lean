/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.RandomRobust

/-!
# Random parity-check codes: robustness with resistance to puncturing

Fix `C₁ ≤ K^ι₁` of distance at least `D₁`, and let `C₂ = ker H` for a uniformly random
`r × n₂` matrix `H`. This file bounds the number of `H` for which some puncturing
`C₁|_{A'} ⊞ C₂|_T`, with at most `p` positions removed in all, contains a *bad light word*: a word
of weight at most `w` with at least `m = (q₀ - 1) ℓ + 1` rows meeting its columns of weight at
most `ℓ` (`LinearCode.card_not_noBadLight_le`). The bound is

  `(2^{n₁ + n₂} + 1) V_q(n₁ n₂, w) q^{r n₂} (q^p / q^r)^{q₀}`,

a union over the `2^{n₁ + n₂}` pairs of puncturings and the unpunctured pair, of the light-word
bound of `FTQCLean.Classical.TensorCodes.RandomRobust`. When no bad light word exists, the distances
give robustness of every such puncturing (`LinearCode.NoBadLight.isRobust_puncture`) and of the
unpunctured pair (`LinearCode.NoBadLight.isRobust`). These are the finite counting statements
behind Theorem 9 of Leverrier–Zémor, for the parity-check side; the choice of `w`, `ℓ`, `p`, `r` as
powers of `Δ` and the limit `Δ → ∞`, which give Theorem 9 itself, are not made here (both random
sides are combined in `FTQCLean.Classical.TensorCodes.RandomLocalCodes`, also at fixed parameters);
we also count parity-check matrices with a light kernel word
(`LinearCode.card_exists_light_mem_ofCheck_le`), the distance half of the Gilbert–Varshamov
argument for the same side.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Definition 8,
  Theorem 9 and Appendix A.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

variable {K ι ι₁ ι₂ : Type*} [Field K]

theorem hammingBallCard_mono_length (q t : ℕ) {n n' : ℕ} (h : n ≤ n') :
    hammingBallCard q n t ≤ hammingBallCard q n' t :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h)

/-! ### Light kernel words -/

section Distance

variable [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- **Light kernel words.** At most `V_q(n, d) (q ^ (n - 1)) ^ r` matrices `H` with `r` rows
have a nonzero kernel word of weight at most `d`. -/
theorem card_exists_light_mem_ofCheck_le (r d : ℕ) :
    #{H : Matrix (Fin r) ι K | ∃ x ∈ ofCheck H, x ≠ 0 ∧ hammingNorm x ≤ d} ≤
      hammingBallCard (Fintype.card K) (Fintype.card ι) d *
        (Fintype.card K ^ (Fintype.card ι - 1)) ^ r := by
  have hsub : ({H : Matrix (Fin r) ι K | ∃ x ∈ ofCheck H, x ≠ 0 ∧ hammingNorm x ≤ d} :
      Finset _) ⊆ ({x : ι → K | hammingDist 0 x ≤ d} : Finset _).biUnion fun x =>
        ({H : Matrix (Fin r) ι K | x ≠ 0 ∧ K ∙ x ≤ ofCheck H} : Finset _) := by
    intro H hH
    obtain ⟨x, hx, hx0, hxd⟩ := (mem_filter.1 hH).2
    refine mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, by rwa [hammingDist_zero_left]⟩, ?_⟩
    exact mem_filter.2 ⟨mem_univ _, hx0, (Submodule.span_singleton_le_iff_mem _ _).2 hx⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← card_hammingDist_le (0 : ι → K) d, card_eq_sum_ones, sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  · have := card_le_ofCheck (κ := Fin r) (K ∙ x)
    rw [finrank_span_singleton hx0, Fintype.card_fin] at this
    rw [one_mul, ← this]
    exact card_le_card fun H hH => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hH).2.2⟩

end Distance

/-! ### No bad light words in any puncturing -/

section Puncture

variable [DecidableEq K] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **No bad light words**: neither `C₁ ⊞ C₂` nor any puncturing `C₁|_{A'} ⊞ C₂|_T` with at most
`p` positions removed contains a word of weight at most `w` with `m` or more light rows. -/
def NoBadLight (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) (p w ℓ m : ℕ) : Prop :=
  (∀ x ∈ dualTensor C₁ C₂, hammingNorm x ≤ w → (lightRows x ℓ).card < m) ∧
    ∀ (A' : Finset ι₁) (T : Finset ι₂), A'ᶜ.card + Tᶜ.card ≤ p →
      ∀ x ∈ dualTensor (C₁.puncture A') (C₂.puncture T), hammingNorm x ≤ w →
        (lightRows x ℓ).card < m

/-- Without bad light words, `C₁ ⊞ C₂` is `w`-robust. -/
theorem NoBadLight.isRobust {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {D₁ D₂ p w ℓ m : ℕ}
    (h : NoBadLight C₁ C₂ p w ℓ m) (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a)
    (h₂ : ∀ b ∈ C₂, b ≠ 0 → D₂ ≤ hammingNorm b) (hm : m - 1 < D₁) (hw : w / (ℓ + 1) < D₂) :
    IsRobust C₁ C₂ (D₁ - (m - 1)) (D₂ - w / (ℓ + 1)) w :=
  isRobust_of_forall_not_bad h₁ h₂ hm hw h.1

/-- Without bad light words, every puncturing removing at most `p` positions is `w`-robust,
with parameters lowered by `p`. -/
theorem NoBadLight.isRobust_puncture {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {D₁ D₂ p w ℓ m : ℕ} (h : NoBadLight C₁ C₂ p w ℓ m)
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a) (h₂ : ∀ b ∈ C₂, b ≠ 0 → D₂ ≤ hammingNorm b)
    (hm : m - 1 + p < D₁) (hw : w / (ℓ + 1) + p < D₂) (A' : Finset ι₁) (T : Finset ι₂)
    (hAT : A'ᶜ.card + Tᶜ.card ≤ p) :
    IsRobust (C₁.puncture A') (C₂.puncture T) (D₁ - p - (m - 1)) (D₂ - p - w / (ℓ + 1)) w := by
  have hr := isRobust_of_forall_not_bad (D₁ := D₁ - A'ᶜ.card) (D₂ := D₂ - Tᶜ.card)
    (le_hammingNorm_puncture h₁ A') (le_hammingNorm_puncture h₂ T) (by omega) (by omega)
    (h.2 A' T hAT)
  intro x hx hxw
  obtain ⟨R, S, hR, hS, hvan⟩ := hr x hx hxw
  refine ⟨R, S, le_trans (Nat.mul_le_mul_left _ (by omega)) hR,
    le_trans (Nat.mul_le_mul_left _ (by omega)) hS, hvan⟩

variable [Fintype K]

omit [DecidableEq ι₁] [DecidableEq ι₂] in
open scoped Classical in
/-- The light-word bound for one pair of codes, given a subspace bound for the random side. -/
theorem card_exists_bad_le {Ω ι₁' ι₂' : Type*} [Fintype Ω] [Fintype ι₁'] [Fintype ι₂']
    (C₁ : LinearCode K ι₁') (C₂ : Ω → LinearCode K ι₂') {D₁ : ℕ}
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hW : ∀ W : Submodule K (ι₂' → K), (#{ω | W ≤ C₂ ω} : ℝ) ≤ Fintype.card Ω * θ ^ finrank K W)
    {w ℓ q₀ N : ℕ} (hq : q₀ * ℓ < D₁) (hN : Fintype.card ι₁' * Fintype.card ι₂' ≤ N) :
    (#{ω | ∃ x ∈ dualTensor C₁ (C₂ ω), hammingNorm x ≤ w ∧
        (q₀ - 1) * ℓ + 1 ≤ (lightRows x ℓ).card} : ℝ) ≤
      hammingBallCard (Fintype.card K) N w * (Fintype.card Ω * θ ^ q₀) := by
  set B : Finset (ι₁' × ι₂' → K) :=
    {x | hammingNorm x ≤ w ∧ (q₀ - 1) * ℓ + 1 ≤ (lightRows x ℓ).card}
  have hB : ∀ x ∈ B, q₀ ≤ finrank K (C₁.dual.map (rowComb x)) := by
    intro x hx
    simp only [B, mem_filter, mem_univ, true_and] at hx
    exact le_finrank_of_lightRows h₁ (by omega) hq
  have hcard : #B ≤ hammingBallCard (Fintype.card K) N w := by
    calc #B ≤ #{x : ι₁' × ι₂' → K | hammingDist 0 x ≤ w} := by
          refine card_le_card fun x hx => ?_
          simp only [B, mem_filter, mem_univ, true_and] at hx ⊢
          rw [hammingDist_zero_left]
          exact hx.1
      _ = hammingBallCard (Fintype.card K) (Fintype.card ι₁' * Fintype.card ι₂') w := by
          rw [card_hammingDist_le, Fintype.card_prod]
      _ ≤ _ := hammingBallCard_mono_length _ _ hN
  have hmain := card_exists_mem_dualTensor_le C₁ C₂ hθ0 hθ1 hW B hB
  have hsub : (#{ω | ∃ x ∈ dualTensor C₁ (C₂ ω), hammingNorm x ≤ w ∧
      (q₀ - 1) * ℓ + 1 ≤ (lightRows x ℓ).card} : ℝ) ≤ #{ω | ∃ x ∈ B, x ∈ dualTensor C₁ (C₂ ω)} := by
    refine Nat.cast_le.2 (card_le_card fun ω hω => ?_)
    obtain ⟨x, hx, hxw, hxl⟩ := (mem_filter.1 hω).2
    exact mem_filter.2 ⟨mem_univ _, x, mem_filter.2 ⟨mem_univ _, hxw, hxl⟩, hx⟩
  refine hsub.trans (hmain.trans ?_)
  gcongr

open scoped Classical in
/-- **Robustness with resistance to puncturing for random parity-check codes**
(the counting behind Leverrier–Zémor, Theorem 9 and Theorem 30). Let `C₁` have distance at
least `D₁`, and `q₀ ℓ + p < D₁`, `p ≤ r`. At most
`(2^{n₁ + n₂} + 1) V_q(n₁ n₂, w) q^{r n₂} (q^p / q^r)^{q₀}` matrices `H` with `r` rows leave a
bad light word in `C₁ ⊞ ker H` or one of its puncturings. -/
theorem card_not_noBadLight_le (C₁ : LinearCode K ι₁) {D₁ : ℕ}
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a) {r p w ℓ q₀ : ℕ} (hpr : p ≤ r)
    (hq : q₀ * ℓ + p < D₁) :
    (#{H : Matrix (Fin r) ι₂ K | ¬ NoBadLight C₁ (ofCheck H) p w ℓ ((q₀ - 1) * ℓ + 1)} : ℝ) ≤
      (2 ^ (Fintype.card ι₁ + Fintype.card ι₂) + 1) *
        (hammingBallCard (Fintype.card K) (Fintype.card ι₁ * Fintype.card ι₂) w *
          ((Fintype.card K : ℝ) ^ (r * Fintype.card ι₂) *
            ((Fintype.card K : ℝ) ^ p / (Fintype.card K : ℝ) ^ r) ^ q₀)) := by
  set q := Fintype.card K
  set n₂ := Fintype.card ι₂
  set V := hammingBallCard q (Fintype.card ι₁ * n₂) w
  set θ : ℝ := (q : ℝ) ^ p / (q : ℝ) ^ r
  set E : ℝ := V * ((q : ℝ) ^ (r * n₂) * θ ^ q₀)
  set m := (q₀ - 1) * ℓ + 1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < q := by linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_right₀ hq1 hpr
  have hΩ : (Fintype.card (Matrix (Fin r) ι₂ K) : ℝ) = (q : ℝ) ^ (r * n₂) := by
    have : Fintype.card (Matrix (Fin r) ι₂ K) = q ^ (r * n₂) := by
      rw [Fintype.card_eq_nat_card]
      simp [Matrix, ← pow_mul, mul_comm, q, n₂]
    rw [this]
    push_cast
    rfl
  -- the subspace bound for a puncturing to `T`
  have hWT : ∀ T : Finset ι₂, Tᶜ.card ≤ p → ∀ W : Submodule K (T → K),
      (#{H : Matrix (Fin r) ι₂ K | W ≤ (ofCheck H).puncture T} : ℝ) ≤
        Fintype.card (Matrix (Fin r) ι₂ K) * θ ^ finrank K W := by
    intro T hT W
    have hk : finrank K W ≤ n₂ := by
      have := Submodule.finrank_le W
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
      exact this.trans (card_le_univ T)
    have h28 := card_le_puncture_ofCheck_le (κ := Fin r) T W
    rw [Fintype.card_fin] at h28
    refine (Nat.cast_le.2 h28).trans ?_
    rw [hΩ]
    push_cast
    have hθT : (q : ℝ) ^ Tᶜ.card / (q : ℝ) ^ r ≤ θ :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hq1 hT) (by positivity)
    calc ((q : ℝ) ^ Tᶜ.card) ^ finrank K W * ((q : ℝ) ^ (n₂ - finrank K W)) ^ r
        = (q : ℝ) ^ (r * n₂) * ((q : ℝ) ^ Tᶜ.card / (q : ℝ) ^ r) ^ finrank K W := by
          rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          have : r * n₂ = (n₂ - finrank K W) * r + r * finrank K W := by
            rw [Nat.sub_mul, mul_comm r n₂, mul_comm r]
            have : finrank K W * r ≤ n₂ * r := Nat.mul_le_mul_right _ hk
            omega
          rw [this, pow_add]
          field_simp
      _ ≤ _ := by gcongr
  -- the subspace bound for the unpunctured pair
  have hW0 : ∀ W : Submodule K (ι₂ → K), (#{H : Matrix (Fin r) ι₂ K | W ≤ ofCheck H} : ℝ) ≤
      Fintype.card (Matrix (Fin r) ι₂ K) * θ ^ finrank K W := by
    intro W
    have hk : finrank K W ≤ n₂ := by
      have := Submodule.finrank_le W
      rwa [Module.finrank_fintype_fun_eq_card] at this
    rw [card_le_ofCheck, Fintype.card_fin, hΩ]
    push_cast
    have hθr : 1 / (q : ℝ) ^ r ≤ θ :=
      div_le_div_of_nonneg_right (one_le_pow₀ hq1) (by positivity)
    calc ((q : ℝ) ^ (n₂ - finrank K W)) ^ r = (q : ℝ) ^ (r * n₂) * (1 / (q : ℝ) ^ r) ^
          finrank K W := by
          rw [div_pow, one_pow, ← pow_mul, ← pow_mul]
          have : r * n₂ = (n₂ - finrank K W) * r + r * finrank K W := by
            rw [Nat.sub_mul, mul_comm r n₂, mul_comm r]
            have : finrank K W * r ≤ n₂ * r := Nat.mul_le_mul_right _ hk
            omega
          rw [this, pow_add]
          field_simp
      _ ≤ _ := by gcongr
  -- the union
  set P := ((univ : Finset (Finset ι₁)) ×ˢ (univ : Finset (Finset ι₂))).filter
    fun AT => AT.1ᶜ.card + AT.2ᶜ.card ≤ p
  have hsub : ({H : Matrix (Fin r) ι₂ K | ¬ NoBadLight C₁ (ofCheck H) p w ℓ m} : Finset _) ⊆
      ({H : Matrix (Fin r) ι₂ K | ∃ x ∈ dualTensor C₁ (ofCheck H), hammingNorm x ≤ w ∧
        m ≤ (lightRows x ℓ).card} : Finset _) ∪ P.biUnion fun AT =>
          ({H : Matrix (Fin r) ι₂ K | ∃ x ∈ dualTensor (C₁.puncture AT.1)
            ((ofCheck H).puncture AT.2), hammingNorm x ≤ w ∧ m ≤ (lightRows x ℓ).card} :
              Finset _) := by
    intro H hH
    simp only [mem_filter, mem_univ, true_and, NoBadLight, not_and_or, not_forall, not_lt]
      at hH
    rcases hH with ⟨x, hx, hxw, hxl⟩ | ⟨A', T, hAT, x, hx, hxw, hxl⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, x, hx, hxw, hxl⟩)
    · refine mem_union_right _ (mem_biUnion.2 ⟨(A', T), ?_, ?_⟩)
      · exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, hAT⟩
      · exact mem_filter.2 ⟨mem_univ _, x, hx, hxw, hxl⟩
  have hP : (#P : ℝ) ≤ 2 ^ (Fintype.card ι₁ + Fintype.card ι₂) := by
    have : #P ≤ 2 ^ (Fintype.card ι₁ + Fintype.card ι₂) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, card_univ, card_univ, Fintype.card_finset, Fintype.card_finset, pow_add]
    exact_mod_cast this
  have h0 : (#{H : Matrix (Fin r) ι₂ K | ∃ x ∈ dualTensor C₁ (ofCheck H), hammingNorm x ≤ w ∧
      m ≤ (lightRows x ℓ).card} : ℝ) ≤ E := by
    have := card_exists_bad_le C₁ (fun H : Matrix (Fin r) ι₂ K => ofCheck H) h₁ hθ0 hθ1 hW0
      (w := w) (ℓ := ℓ) (q₀ := q₀) (N := Fintype.card ι₁ * n₂) (by omega) le_rfl
    rw [hΩ] at this
    refine le_trans (Nat.cast_le.2 (card_le_card fun H hH => ?_)) this
    simp only [mem_filter, mem_univ, true_and] at hH ⊢
    exact hH
  have hAT : ∀ AT ∈ P, (#{H : Matrix (Fin r) ι₂ K | ∃ x ∈ dualTensor (C₁.puncture AT.1)
      ((ofCheck H).puncture AT.2), hammingNorm x ≤ w ∧ m ≤ (lightRows x ℓ).card} : ℝ) ≤ E := by
    intro AT hATP
    have hp := (mem_filter.1 hATP).2
    have hN : Fintype.card AT.1 * Fintype.card AT.2 ≤ Fintype.card ι₁ * n₂ := by
      rw [Fintype.card_coe, Fintype.card_coe]
      exact Nat.mul_le_mul (card_le_univ _) (card_le_univ _)
    have := card_exists_bad_le (C₁.puncture AT.1)
      (fun H : Matrix (Fin r) ι₂ K => (ofCheck H).puncture AT.2) (D₁ := D₁ - AT.1ᶜ.card)
      (le_hammingNorm_puncture h₁ AT.1) hθ0 hθ1 (hWT AT.2 (by omega)) (w := w) (ℓ := ℓ) (q₀ := q₀)
      (by omega) hN
    rw [hΩ] at this
    refine le_trans (Nat.cast_le.2 (card_le_card fun H hH => ?_)) this
    simp only [mem_filter, mem_univ, true_and] at hH ⊢
    exact hH
  calc (#{H : Matrix (Fin r) ι₂ K | ¬ NoBadLight C₁ (ofCheck H) p w ℓ m} : ℝ)
      ≤ (#{H : Matrix (Fin r) ι₂ K | ∃ x ∈ dualTensor C₁ (ofCheck H), hammingNorm x ≤ w ∧
          m ≤ (lightRows x ℓ).card} : ℝ) +
        ∑ AT ∈ P, (#{H : Matrix (Fin r) ι₂ K | ∃ x ∈ dualTensor (C₁.puncture AT.1)
          ((ofCheck H).puncture AT.2), hammingNorm x ≤ w ∧ m ≤ (lightRows x ℓ).card} : ℝ) := by
        have := (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left card_biUnion_le _))
        exact_mod_cast this
    _ ≤ E + ∑ _AT ∈ P, E := add_le_add h0 (sum_le_sum hAT)
    _ = (#P + 1) * E := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 ^ (Fintype.card ι₁ + Fintype.card ι₂) + 1) * E := by
        have : 0 ≤ E := by positivity
        gcongr

end Puncture

end LinearCode
