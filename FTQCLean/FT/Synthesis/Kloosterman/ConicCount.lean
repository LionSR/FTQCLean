/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Kloosterman.IdealSums

/-!
# The divisor sums of the values of a quadratic form on a finite family

The counting step of the circle method for the norm equation (Gottesman, Theorem 15.2 (i); see
`docs/paper-gaps/thm15_2_clause_i.tex`). For a finite family `P : B → ℤ[√2]²` and
`m(y) = c - N(P y)` with `χ(m(y)) = 1` and `Y Y₋ ≤ N m(y) ≤ Y Y₊`, the hyperbola bound and the
conic count `abs_card_filter_conic_sub_le` give (`sum_divisorSum_ge`)

`∑_y I(m(y)) ≥ |B| (7/16 - 40 (1 + log Y)²/√Y - T² (Y₊ + 1 - Y₋)/Y₋) - 3 T⁵ Λ (1 + log Y₊)⁴`,

where `T ≥ τ(n)²` for `n ≤ Y₊` and `Λ` bounds the exponential sums of the family:
`N𝔣^{3/4} E_𝔣 ≤ Λ N𝔣` for the ideals `𝔣` of odd norm at most `Y₊`.
-/

namespace CliffordTExact.NormSum

open Ideal Finset Zsqrtd

variable {𝔡 : Ideal (ℤ√2)} {c : ℤ√2} {α : Type*} (B : Finset α) (P : α → ℤ√2 × ℤ√2)

/-- The error term `N𝔡⁻² ∑_{𝔣 ∣ 𝔡, 𝔣 ≠ 1} (ρ_c(𝔡)/ρ_c(𝔣)) τ(𝔣) σ'(𝔣) N𝔣^{3/4} E_𝔣` of
`abs_card_filter_conic_sub_le`. -/
noncomputable def conicCountError (𝔡 : Ideal (ℤ√2)) (c : ℤ√2) {α : Type*} (B : Finset α)
    (P : α → ℤ√2 × ℤ√2) : ℝ :=
  (∑ 𝔣 ∈ (divisors 𝔡).erase ⊤,
    (conicCard 𝔡 c / conicCard 𝔣 c : ℝ) * conicBound 𝔣 * boxCharSum 𝔣 B P) / absNorm 𝔡 ^ 2

theorem conicCountError_nonneg : 0 ≤ conicCountError 𝔡 c B P := by
  unfold conicCountError
  refine div_nonneg (sum_nonneg fun 𝔣 _ => mul_nonneg (mul_nonneg (by positivity)
    (conicBound_nonneg 𝔣)) (boxCharSum_nonneg 𝔣 B P)) (by positivity)

variable {B P}

theorem one_le_of_hT {X : ℕ} (hX : 1 ≤ X) {T : ℝ}
    (hT : ∀ n ∈ Icc 1 X, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ T) : 1 ≤ T := by
  have := hT 1 (mem_Icc.2 ⟨le_rfl, hX⟩)
  simpa using this

theorem card_divisors_le_of_hT {X : ℕ} {T : ℝ}
    (hT : ∀ n ∈ Icc 1 X, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ T) {n : ℕ} (hn : n ∈ Icc 1 X) :
    (n.divisors.card : ℝ) ≤ T := by
  refine le_trans ?_ (hT n hn)
  exact_mod_cast Nat.le_self_pow two_ne_zero _

theorem card_divisors_ideal_le_of_hT {X : ℕ} {T : ℝ}
    (hT : ∀ n ∈ Icc 1 X, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ T) (h𝔡 : 𝔡 ∈ idealsLE X) :
    ((divisors 𝔡).card : ℝ) ≤ T := by
  obtain ⟨h0, hX⟩ := mem_idealsLE.1 h𝔡
  refine le_trans ?_ (hT _ (mem_Icc.2 ⟨absNorm_pos h0, hX⟩))
  exact_mod_cast card_divisors_le_sq h0

theorem nonneg_of_hΛ {X : ℕ} (hX : 1 ≤ X) {Λ : ℝ}
    (hΛ : ∀ 𝔣 ∈ idealsLE X, absNorm 𝔣 % 2 = 1 →
      (absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ) * boxCharSum 𝔣 B P ≤ Λ * absNorm 𝔣) : 0 ≤ Λ := by
  have h := hΛ ⊤ (mem_idealsLE.2 ⟨top_ne_bot, by rw [absNorm_top]; exact hX⟩)
    (by rw [absNorm_top])
  rw [absNorm_top, Nat.cast_one, Real.one_rpow, one_mul, mul_one] at h
  exact (boxCharSum_nonneg _ _ _).trans h

theorem ne_bot_of_chi_eq_one {𝔫 : Ideal (ℤ√2)} (h : chi 𝔫 = 1) : 𝔫 ≠ ⊥ := by
  rintro rfl
  rw [chi, absNorm_bot] at h
  exact absurd h (by decide)

theorem odd_of_chi_eq_one {𝔫 : Ideal (ℤ√2)} (h : chi 𝔫 = 1) : absNorm 𝔫 % 2 = 1 := by
  rw [chi_eq] at h
  by_contra h'
  rw [ite_eq_left (by omega)] at h
  exact absurd h (by decide)

/-- The error of one ideal: `≤ T⁴ Λ ∑_{𝔣 ∣ 𝔡} σ'(N𝔣) / N𝔡`. -/
theorem conicCountError_le {X : ℕ} (hX : 1 ≤ X) {T Λ : ℝ}
    (hT : ∀ n ∈ Icc 1 X, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ T)
    (hΛ : ∀ 𝔣 ∈ idealsLE X, absNorm 𝔣 % 2 = 1 →
      (absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ) * boxCharSum 𝔣 B P ≤ Λ * absNorm 𝔣)
    (hc : ∀ 𝔡 : Ideal (ℤ√2), 𝔡 ≠ ⊥ → absNorm 𝔡 % 2 = 1 → 𝔡 ⊔ span {c} = ⊤)
    (h𝔡 : 𝔡 ∈ idealsLE X) (hodd : absNorm 𝔡 % 2 = 1) :
    conicCountError 𝔡 c B P ≤ T ^ 4 * Λ * ∑ 𝔣 ∈ divisors 𝔡,
      (∑ e ∈ (absNorm 𝔣).divisors with e * e ∣ absNorm 𝔣, (e : ℝ)) / absNorm 𝔡 := by
  have hT1 := one_le_of_hT hX hT
  have hΛ0 := nonneg_of_hΛ hX hΛ
  have h0 := (mem_idealsLE.1 h𝔡).1
  have hN : (0 : ℝ) < absNorm 𝔡 := by exact_mod_cast absNorm_pos h0
  have hρ𝔡 : (conicCard 𝔡 c : ℝ) ≤ T * absNorm 𝔡 :=
    (conicCard_le h0 hodd (hc 𝔡 h0 hodd)).trans (mul_le_mul_of_nonneg_right
      (card_divisors_ideal_le_of_hT hT h𝔡) (Nat.cast_nonneg _))
  have hterm : ∀ 𝔣 ∈ divisors 𝔡, (conicCard 𝔡 c / conicCard 𝔣 c : ℝ) * conicBound 𝔣 *
      boxCharSum 𝔣 B P ≤ T ^ 4 * Λ *
        (∑ e ∈ (absNorm 𝔣).divisors with e * e ∣ absNorm 𝔣, (e : ℝ)) * absNorm 𝔡 := by
    intro 𝔣 h𝔣
    have h𝔣X := mem_idealsLE_of_mem_divisors h𝔡 h𝔣
    have h𝔣0 := (mem_idealsLE.1 h𝔣X).1
    have hodd𝔣 := odd_of_mem_divisors hodd h𝔣
    have hc𝔣 := hc 𝔣 h𝔣0 hodd𝔣
    have hρpos : (0 : ℝ) < conicCard 𝔣 c := by exact_mod_cast conicCard_pos h𝔣0 hodd𝔣 hc𝔣
    have hτ := card_divisors_ideal_le_of_hT hT h𝔣X
    have hρ𝔣 : (absNorm 𝔣 : ℝ) ≤ T * conicCard 𝔣 c := by
      have := absNorm_le_mul_conicCard h𝔣0 hodd𝔣 hc𝔣
      have h' : (absNorm 𝔣 : ℝ) ≤ (divisors 𝔣).card * conicCard 𝔣 c := by exact_mod_cast this
      exact h'.trans (mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg _))
    have hσ : (sqDivisorSum 𝔣 : ℝ) ≤
        T * ∑ e ∈ (absNorm 𝔣).divisors with e * e ∣ absNorm 𝔣, (e : ℝ) := by
      have h' := sqDivisorSum_le h𝔣0
      have h'' : (sqDivisorSum 𝔣 : ℝ) ≤ (((absNorm 𝔣).divisors.card *
          ∑ e ∈ (absNorm 𝔣).divisors with e * e ∣ absNorm 𝔣, e : ℕ) : ℝ) := by exact_mod_cast h'
      rw [Nat.cast_mul, Nat.cast_sum] at h''
      refine h''.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => Nat.cast_nonneg _))
      exact card_divisors_le_of_hT hT (mem_Icc.2 ⟨absNorm_pos h𝔣0, (mem_idealsLE.1 h𝔣X).2⟩)
    have hb := hΛ 𝔣 h𝔣X hodd𝔣
    set σ := ∑ e ∈ (absNorm 𝔣).divisors with e * e ∣ absNorm 𝔣, (e : ℝ)
    have hσ0 : 0 ≤ σ := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hE0 : 0 ≤ (absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ) * boxCharSum 𝔣 B P :=
      mul_nonneg (by positivity) (boxCharSum_nonneg _ _ _)
    have e1 : ((divisors 𝔣).card : ℝ) * sqDivisorSum 𝔣 *
        ((absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ) * boxCharSum 𝔣 B P) ≤ T * (T * σ) * (Λ * absNorm 𝔣) :=
      mul_le_mul (mul_le_mul hτ hσ (Nat.cast_nonneg _) (by linarith)) hb hE0
        (by positivity)
    have e2 : (conicCard 𝔡 c : ℝ) * (((divisors 𝔣).card : ℝ) * sqDivisorSum 𝔣 *
        ((absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ) * boxCharSum 𝔣 B P)) ≤
          T * absNorm 𝔡 * (T * (T * σ) * (Λ * absNorm 𝔣)) :=
      mul_le_mul hρ𝔡 e1 (by positivity) (by positivity)
    have e3 : (absNorm 𝔣 : ℝ) / conicCard 𝔣 c ≤ T := div_le_of_le_mul₀ hρpos.le (by linarith)
      (by linarith)
    calc (conicCard 𝔡 c / conicCard 𝔣 c : ℝ) * conicBound 𝔣 * boxCharSum 𝔣 B P
        = (conicCard 𝔡 c : ℝ) * (((divisors 𝔣).card : ℝ) * sqDivisorSum 𝔣 *
          ((absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ) * boxCharSum 𝔣 B P)) / conicCard 𝔣 c := by
          unfold conicBound
          ring
      _ ≤ T * absNorm 𝔡 * (T * (T * σ) * (Λ * absNorm 𝔣)) / conicCard 𝔣 c :=
          div_le_div_of_nonneg_right e2 hρpos.le
      _ = T ^ 3 * Λ * σ * absNorm 𝔡 * ((absNorm 𝔣 : ℝ) / conicCard 𝔣 c) := by ring
      _ ≤ T ^ 3 * Λ * σ * absNorm 𝔡 * T :=
          mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = T ^ 4 * Λ * σ * absNorm 𝔡 := by ring
  have hsum : ∑ 𝔣 ∈ (divisors 𝔡).erase ⊤, (conicCard 𝔡 c / conicCard 𝔣 c : ℝ) * conicBound 𝔣 *
      boxCharSum 𝔣 B P ≤ ∑ 𝔣 ∈ divisors 𝔡, T ^ 4 * Λ *
        (∑ e ∈ (absNorm 𝔣).divisors with e * e ∣ absNorm 𝔣, (e : ℝ)) * absNorm 𝔡 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun 𝔣 _ _ => mul_nonneg (mul_nonneg
      (by positivity) (conicBound_nonneg 𝔣)) (boxCharSum_nonneg 𝔣 B P)).trans
      (sum_le_sum hterm)
  unfold conicCountError
  rw [div_le_iff₀ (by positivity), mul_sum, sum_mul]
  refine hsum.trans (le_of_eq (sum_congr rfl fun 𝔣 _ => ?_))
  field_simp

/-- **The total error.** `∑_{N𝔡 ≤ X odd} (error of 𝔡) ≤ T⁵ Λ (1 + log X)⁴`. -/
theorem sum_conicCountError_le {X : ℕ} (hX : 1 ≤ X) {T Λ : ℝ}
    (hT : ∀ n ∈ Icc 1 X, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ T)
    (hΛ : ∀ 𝔣 ∈ idealsLE X, absNorm 𝔣 % 2 = 1 →
      (absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ) * boxCharSum 𝔣 B P ≤ Λ * absNorm 𝔣)
    (hc : ∀ 𝔡 : Ideal (ℤ√2), 𝔡 ≠ ⊥ → absNorm 𝔡 % 2 = 1 → 𝔡 ⊔ span {c} = ⊤) :
    ∑ 𝔡 ∈ idealsLE X with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P ≤
      T ^ 5 * Λ * (1 + Real.log X) ^ 4 := by
  have hT1 := one_le_of_hT hX hT
  have hΛ0 := nonneg_of_hΛ hX hΛ
  set σ : ℕ → ℝ := fun n => ∑ e ∈ n.divisors with e * e ∣ n, (e : ℝ)
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hK : 0 ≤ T ^ 4 * Λ := by positivity
  have h1 : ∑ 𝔡 ∈ idealsLE X with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P ≤
      ∑ 𝔡 ∈ idealsLE X, T ^ 4 * Λ * ∑ 𝔣 ∈ divisors 𝔡, σ (absNorm 𝔣) / absNorm 𝔡 := by
    refine (sum_le_sum fun 𝔡 h𝔡 => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun 𝔡 _ _ => mul_nonneg hK (sum_nonneg fun 𝔣 _ =>
        div_nonneg (hσ0 _) (Nat.cast_nonneg _)))
    obtain ⟨h𝔡, hodd⟩ := mem_filter.1 h𝔡
    exact conicCountError_le hX hT hΛ hc h𝔡 hodd
  have h2 : ∑ 𝔡 ∈ idealsLE X, ∑ 𝔣 ∈ divisors 𝔡, σ (absNorm 𝔣) / absNorm 𝔡 =
      ∑ 𝔢 ∈ idealsLE X, ∑ 𝔣 ∈ idealsLE (X / absNorm 𝔢),
        σ (absNorm 𝔢) / absNorm 𝔢 * (1 / absNorm 𝔣) := by
    rw [← sum_idealsLE_sum_divisorsAntidiagonal X
      (fun p => σ (absNorm p.1) / absNorm p.1 * (1 / absNorm p.2))]
    refine sum_congr rfl fun 𝔡 _ => ?_
    rw [← sum_divisorsAntidiagonal_fst 𝔡 (fun 𝔣 => σ (absNorm 𝔣) / absNorm 𝔡)]
    refine sum_congr rfl fun p hp => ?_
    rw [← (mem_divisorsAntidiagonal.1 hp).1, map_mul, Nat.cast_mul]
    ring
  have h3 : ∑ 𝔢 ∈ idealsLE X, ∑ 𝔣 ∈ idealsLE (X / absNorm 𝔢),
      σ (absNorm 𝔢) / absNorm 𝔢 * (1 / absNorm 𝔣) ≤
        (∑ 𝔢 ∈ idealsLE X, σ (absNorm 𝔢) / absNorm 𝔢) *
          ∑ 𝔣 ∈ idealsLE X, 1 / (absNorm 𝔣 : ℝ) := by
    rw [sum_mul]
    refine sum_le_sum fun 𝔢 _ => ?_
    rw [mul_sum]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by
      have := hσ0 (absNorm 𝔢)
      positivity
    intro 𝔣 h𝔣
    rw [mem_idealsLE] at h𝔣 ⊢
    exact ⟨h𝔣.1, h𝔣.2.trans (Nat.div_le_self _ _)⟩
  have h4 : ∑ 𝔢 ∈ idealsLE X, σ (absNorm 𝔢) / absNorm 𝔢 ≤ T * (1 + Real.log X) ^ 2 := by
    rw [sum_idealsLE_comp_absNorm X (fun n => σ n / n)]
    calc ∑ n ∈ Icc 1 X, (idealCount n : ℝ) * (σ n / n) ≤ ∑ n ∈ Icc 1 X, T * (σ n / n) := by
          refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_
            (div_nonneg (hσ0 n) (Nat.cast_nonneg _))
          have : (idealCount n : ℝ) ≤ n.divisors.card := by exact_mod_cast idealCount_le n
          exact this.trans (card_divisors_le_of_hT hT hn)
      _ = T * ∑ n ∈ Icc 1 X, σ n / n := by rw [mul_sum]
      _ ≤ T * (1 + Real.log X) ^ 2 :=
          mul_le_mul_of_nonneg_left (Nat.sum_Icc_sum_sq_dvd_div_le X) (by linarith)
  have h5 := sum_idealsLE_inv_le X
  have hS0 : 0 ≤ ∑ 𝔣 ∈ idealsLE X, 1 / (absNorm 𝔣 : ℝ) := sum_nonneg fun _ _ => by positivity
  calc ∑ 𝔡 ∈ idealsLE X with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P
      ≤ T ^ 4 * Λ * ((T * (1 + Real.log X) ^ 2) * (1 + Real.log X) ^ 2) := by
        refine h1.trans ?_
        rw [← mul_sum, h2]
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) hK
        exact mul_le_mul h4 h5 hS0 (by positivity)
    _ = T ^ 5 * Λ * (1 + Real.log X) ^ 4 := by ring

open Classical in
/-- **Main term of the divisor sums.** `∑_{N𝔡 ≤ Y} χ(𝔡) #{y : P y on the conic mod 𝔡}` is at
least `|B| (7/32 - 20 (1 + log Y)²/√Y)` minus the total error. -/
theorem sum_chi_mul_card_filter_ge {Y : ℕ} (hY : 1 ≤ Y)
    (hc : ∀ 𝔡 : Ideal (ℤ√2), 𝔡 ≠ ⊥ → absNorm 𝔡 % 2 = 1 → 𝔡 ⊔ span {c} = ⊤) :
    (B.card : ℝ) * (7 / 32 - 20 * (1 + Real.log Y) ^ 2 / Real.sqrt Y) -
        ∑ 𝔡 ∈ idealsLE Y with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P ≤
      ∑ 𝔡 ∈ idealsLE Y, (chi 𝔡 : ℝ) * #{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c} := by
  set C : Ideal (ℤ√2) → ℝ := fun 𝔡 => #{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c}
  have hsplit : ∑ 𝔡 ∈ idealsLE Y, (chi 𝔡 : ℝ) * C 𝔡 =
      B.card * ∑ 𝔡 ∈ idealsLE Y, (chi 𝔡 : ℝ) * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2 +
        ∑ 𝔡 ∈ idealsLE Y, (chi 𝔡 : ℝ) *
          (C 𝔡 - B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hmain := mul_le_mul_of_nonneg_left (sum_idealsLE_chi_mul_conicCard_ge hc hY)
    (Nat.cast_nonneg (α := ℝ) B.card)
  have herr : -∑ 𝔡 ∈ idealsLE Y with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P ≤
      ∑ 𝔡 ∈ idealsLE Y, (chi 𝔡 : ℝ) *
        (C 𝔡 - B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2) := by
    rw [← sum_filter_add_sum_filter_not (idealsLE Y) (fun 𝔡 => absNorm 𝔡 % 2 = 1)]
    have heven : ∑ 𝔡 ∈ idealsLE Y with ¬absNorm 𝔡 % 2 = 1, (chi 𝔡 : ℝ) *
        (C 𝔡 - B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2) = 0 := by
      refine sum_eq_zero fun 𝔡 h𝔡 => ?_
      have : chi 𝔡 = 0 := by rw [chi_eq, ite_eq_left (by have := (mem_filter.1 h𝔡).2; omega)]
      simp [this]
    rw [heven, add_zero, ← sum_neg_distrib]
    refine sum_le_sum fun 𝔡 h𝔡 => ?_
    obtain ⟨h𝔡Y, hodd⟩ := mem_filter.1 h𝔡
    have h0 := (mem_idealsLE.1 h𝔡Y).1
    have hb := abs_card_filter_conic_sub_le h0 hodd (hc 𝔡 h0 hodd) B P
    have hb' : |C 𝔡 - B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2| ≤
        conicCountError 𝔡 c B P := hb
    have := abs_mul (chi 𝔡 : ℝ) (C 𝔡 - B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2)
    have h1 : |(chi 𝔡 : ℝ) * (C 𝔡 - B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2)| ≤
        conicCountError 𝔡 c B P := by
      rw [this]
      calc |(chi 𝔡 : ℝ)| * |C 𝔡 - B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2|
          ≤ 1 * conicCountError 𝔡 c B P := mul_le_mul (abs_chi_le 𝔡) hb' (abs_nonneg _)
            zero_le_one
        _ = _ := one_mul _
    exact neg_le_of_abs_le h1
  change _ ≤ ∑ 𝔡 ∈ idealsLE Y, (chi 𝔡 : ℝ) * C 𝔡
  rw [hsplit]
  linarith

open Classical in
/-- **The short window.** `∑_{Y₋ ≤ N𝔡 ≤ X odd} #{y : P y on the conic mod 𝔡}` is at most
`|B| T² (X + 1 - Y₋)/Y₋` plus the total error. -/
theorem sum_card_filter_window_le {X Ylo : ℕ} (hX : 1 ≤ X) (hlo : 1 ≤ Ylo) {T : ℝ}
    (hT : ∀ n ∈ Icc 1 X, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ T)
    (hc : ∀ 𝔡 : Ideal (ℤ√2), 𝔡 ≠ ⊥ → absNorm 𝔡 % 2 = 1 → 𝔡 ⊔ span {c} = ⊤) :
    ∑ 𝔡 ∈ idealsLE X with Ylo ≤ absNorm 𝔡 ∧ absNorm 𝔡 % 2 = 1,
        (#{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c} : ℝ) ≤
      B.card * T ^ 2 * (X + 1 - Ylo : ℕ) / Ylo +
        ∑ 𝔡 ∈ idealsLE X with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P := by
  have hT1 := one_le_of_hT hX hT
  have hlo' : (0 : ℝ) < Ylo := by exact_mod_cast hlo
  set W := (idealsLE X).filter fun 𝔡 => Ylo ≤ absNorm 𝔡 ∧ absNorm 𝔡 % 2 = 1
  have hpt : ∀ 𝔡 ∈ W, (#{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c} : ℝ) ≤
      B.card * T / Ylo + conicCountError 𝔡 c B P := by
    intro 𝔡 h𝔡
    obtain ⟨h𝔡X, hlo𝔡, hodd⟩ := mem_filter.1 h𝔡
    have h0 := (mem_idealsLE.1 h𝔡X).1
    have hb := abs_card_filter_conic_sub_le h0 hodd (hc 𝔡 h0 hodd) B P
    have hb' : (#{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c} : ℝ) ≤
        B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2 + conicCountError 𝔡 c B P := by
      have := le_abs_self ((#{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c} : ℝ) -
        B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2)
      have hb'' : |(#{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c} : ℝ) -
          B.card * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2| ≤ conicCountError 𝔡 c B P := hb
      linarith
    refine hb'.trans (add_le_add_left ?_ _)
    have hN : (Ylo : ℝ) ≤ absNorm 𝔡 := by exact_mod_cast hlo𝔡
    have hNpos : (0 : ℝ) < absNorm 𝔡 := lt_of_lt_of_le hlo' hN
    have hρ : (conicCard 𝔡 c : ℝ) ≤ T * absNorm 𝔡 :=
      (conicCard_le h0 hodd (hc 𝔡 h0 hodd)).trans (mul_le_mul_of_nonneg_right
        (card_divisors_ideal_le_of_hT hT h𝔡X) (Nat.cast_nonneg _))
    calc (B.card : ℝ) * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2
        ≤ B.card * (T * absNorm 𝔡) / (absNorm 𝔡 : ℝ) ^ 2 := by gcongr
      _ = B.card * T / absNorm 𝔡 := by field_simp
      _ ≤ B.card * T / Ylo := by gcongr
  have hcount : (W.card : ℝ) ≤ T * (X + 1 - Ylo : ℕ) := by
    have hsub : W ⊆ (idealsLE X).filter fun 𝔡 => Ylo ≤ absNorm 𝔡 :=
      fun 𝔡 h => mem_filter.2 ⟨(mem_filter.1 h).1, (mem_filter.1 h).2.1⟩
    have h1 := sum_idealsLE_comp_absNorm X (fun n => if Ylo ≤ n then (1 : ℝ) else 0)
    rw [sum_boole] at h1
    have hfil : (Icc 1 X).filter (fun n => Ylo ≤ n) = Icc Ylo X := by
      ext n
      simp only [mem_filter, mem_Icc]
      omega
    calc (W.card : ℝ) ≤ (((idealsLE X).filter fun 𝔡 => Ylo ≤ absNorm 𝔡).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ = ∑ n ∈ Icc 1 X, (idealCount n : ℝ) * (if Ylo ≤ n then 1 else 0) := h1
      _ ≤ ∑ n ∈ Icc 1 X, T * (if Ylo ≤ n then 1 else 0) := by
          refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (idealCount n : ℝ) ≤ n.divisors.card := by exact_mod_cast idealCount_le n
          exact this.trans (card_divisors_le_of_hT hT hn)
      _ = T * (X + 1 - Ylo : ℕ) := by
          rw [← mul_sum, sum_boole, hfil, Nat.card_Icc]
  have herr : ∑ 𝔡 ∈ W, conicCountError 𝔡 c B P ≤
      ∑ 𝔡 ∈ idealsLE X with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P :=
    sum_le_sum_of_subset_of_nonneg (fun 𝔡 h => mem_filter.2 ⟨(mem_filter.1 h).1,
      (mem_filter.1 h).2.2⟩) fun _ _ _ => conicCountError_nonneg B P
  calc ∑ 𝔡 ∈ W, (#{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c} : ℝ)
      ≤ ∑ 𝔡 ∈ W, (B.card * T / Ylo + conicCountError 𝔡 c B P) := sum_le_sum hpt
    _ = W.card * (B.card * T / Ylo) + ∑ 𝔡 ∈ W, conicCountError 𝔡 c B P := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ T * (X + 1 - Ylo : ℕ) * (B.card * T / Ylo) +
          ∑ 𝔡 ∈ idealsLE X with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P := by
        gcongr
    _ = _ := by ring

/-- **The counting inequality.** If every `m(y) = c - N(P y)` has `χ(m(y)) = 1` and
`Y Y₋ ≤ N m(y) ≤ Y Y₊`, then `∑_{y ∈ B} I(m(y))` is at least
`|B| (7/16 - 40 (1 + log Y)²/√Y - T² (Y₊ + 1 - Y₋)/Y₋) - 3 T⁵ Λ (1 + log Y₊)⁴`. -/
theorem sum_divisorSum_ge {Y Ylo Yhi : ℕ} (hlo1 : 1 ≤ Ylo) (hlo : Ylo ≤ Y) (hhi : Y ≤ Yhi)
    {T Λ : ℝ} (hT : ∀ n ∈ Icc 1 Yhi, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ T)
    (hΛ : ∀ 𝔣 ∈ idealsLE Yhi, absNorm 𝔣 % 2 = 1 →
      (absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ) * boxCharSum 𝔣 B P ≤ Λ * absNorm 𝔣)
    (hc : ∀ 𝔡 : Ideal (ℤ√2), 𝔡 ≠ ⊥ → absNorm 𝔡 % 2 = 1 → 𝔡 ⊔ span {c} = ⊤)
    (hm : ∀ y ∈ B, chi (span {c - pnorm sqrtd (P y)}) = 1 ∧
      Y * Ylo ≤ absNorm (span {c - pnorm sqrtd (P y)}) ∧
      absNorm (span {c - pnorm sqrtd (P y)}) ≤ Y * Yhi) :
    (B.card : ℝ) * (7 / 16 - 40 * (1 + Real.log Y) ^ 2 / Real.sqrt Y -
        T ^ 2 * (Yhi + 1 - Ylo : ℕ) / Ylo) - 3 * (T ^ 5 * Λ * (1 + Real.log Yhi) ^ 4) ≤
      ∑ y ∈ B, (divisorSum (span {c - pnorm sqrtd (P y)}) : ℝ) := by
  classical
  have hY : 1 ≤ Y := hlo1.trans hlo
  have hYhi : 1 ≤ Yhi := hY.trans hhi
  set 𝔫 : α → Ideal (ℤ√2) := fun y => span {c - pnorm sqrtd (P y)}
  have hne : ∀ y ∈ B, 𝔫 y ≠ ⊥ := fun y hy => ne_bot_of_chi_eq_one (hm y hy).1
  have hodd𝔫 : ∀ y ∈ B, absNorm (𝔫 y) % 2 = 1 := fun y hy => odd_of_chi_eq_one (hm y hy).1
  have hmem : ∀ y ∈ B, ∀ 𝔡, 𝔡 ∈ divisors (𝔫 y) ↔ planeMk 𝔡 (P y) ∈ conicSet 𝔡 c := by
    intro y hy 𝔡
    rw [mem_divisors_of_ne_bot (hne y hy)]
    exact dvd_span_sub_pnorm_iff (P y)
  have hne𝔡 : ∀ y ∈ B, ∀ 𝔡 ∈ divisors (𝔫 y), 𝔡 ≠ ⊥ := by
    intro y hy 𝔡 h𝔡 h0
    rw [mem_divisors_of_ne_bot (hne y hy), h0] at h𝔡
    exact hne y hy (zero_dvd_iff.1 h𝔡)
  -- the pointwise hyperbola bound
  have hpt : ∀ y ∈ B, 2 * (∑ 𝔡 ∈ divisors (𝔫 y) with absNorm 𝔡 ≤ Y, (chi 𝔡 : ℝ)) -
      (#{𝔡 ∈ divisors (𝔫 y) | Ylo ≤ absNorm 𝔡 ∧ absNorm 𝔡 ≤ Yhi} : ℝ) ≤
        (divisorSum (𝔫 y) : ℝ) := by
    intro y hy
    obtain ⟨hχ, h1, h2⟩ := hm y hy
    have := sub_card_filter_le_divisorSum hχ (by omega) hlo hhi h1 h2
    exact_mod_cast this
  -- exchanging the sums
  have hswap1 : ∑ y ∈ B, ∑ 𝔡 ∈ divisors (𝔫 y) with absNorm 𝔡 ≤ Y, (chi 𝔡 : ℝ) =
      ∑ 𝔡 ∈ idealsLE Y, (chi 𝔡 : ℝ) * #{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c} := by
    simp_rw [mul_comm (chi _ : ℝ), card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul,
      one_mul]
    refine sum_comm' fun y 𝔡 => ?_
    rw [mem_filter, mem_filter, mem_idealsLE]
    constructor
    · rintro ⟨hy, h𝔡, hY𝔡⟩
      exact ⟨⟨hy, (hmem y hy 𝔡).1 h𝔡⟩, hne𝔡 y hy 𝔡 h𝔡, hY𝔡⟩
    · rintro ⟨⟨hy, h𝔡⟩, -, hY𝔡⟩
      exact ⟨hy, (hmem y hy 𝔡).2 h𝔡, hY𝔡⟩
  have hswap2 : ∑ y ∈ B, (#{𝔡 ∈ divisors (𝔫 y) | Ylo ≤ absNorm 𝔡 ∧ absNorm 𝔡 ≤ Yhi} : ℝ) =
      ∑ 𝔡 ∈ idealsLE Yhi with Ylo ≤ absNorm 𝔡 ∧ absNorm 𝔡 % 2 = 1,
        (#{y ∈ B | planeMk 𝔡 (P y) ∈ conicSet 𝔡 c} : ℝ) := by
    simp_rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_comm' fun y 𝔡 => ?_
    rw [mem_filter, mem_filter, mem_filter, mem_idealsLE]
    constructor
    · rintro ⟨hy, h𝔡, hlo𝔡, hhi𝔡⟩
      refine ⟨⟨hy, (hmem y hy 𝔡).1 h𝔡⟩, ⟨hne𝔡 y hy 𝔡 h𝔡, hhi𝔡⟩, hlo𝔡, ?_⟩
      exact odd_of_mem_divisors (hodd𝔫 y hy) h𝔡
    · rintro ⟨⟨hy, h𝔡⟩, ⟨-, hhi𝔡⟩, hlo𝔡, -⟩
      exact ⟨hy, (hmem y hy 𝔡).2 h𝔡, hlo𝔡, hhi𝔡⟩
  have hA := sum_chi_mul_card_filter_ge (B := B) (P := P) hY hc
  have hW := sum_card_filter_window_le (B := B) (P := P) hYhi hlo1 hT hc
  have hE := sum_conicCountError_le (B := B) (P := P) hYhi hT hΛ hc
  have hEY : ∑ 𝔡 ∈ idealsLE Y with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P ≤
      ∑ 𝔡 ∈ idealsLE Yhi with absNorm 𝔡 % 2 = 1, conicCountError 𝔡 c B P := by
    refine sum_le_sum_of_subset_of_nonneg (fun 𝔡 h => ?_) fun _ _ _ =>
      conicCountError_nonneg B P
    rw [mem_filter, mem_idealsLE] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.trans hhi⟩, h.2⟩
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, ← mul_sum, hswap1, hswap2] at hsum
  have : (B.card : ℝ) * (7 / 16 - 40 * (1 + Real.log Y) ^ 2 / Real.sqrt Y -
      T ^ 2 * (Yhi + 1 - Ylo : ℕ) / Ylo) = 2 * ((B.card : ℝ) *
        (7 / 32 - 20 * (1 + Real.log Y) ^ 2 / Real.sqrt Y)) -
          B.card * T ^ 2 * (Yhi + 1 - Ylo : ℕ) / Ylo := by ring
  rw [this]
  linarith

end CliffordTExact.NormSum
