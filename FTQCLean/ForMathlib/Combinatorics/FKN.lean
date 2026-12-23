/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ArrowKalai
import FTQCLean.ForMathlib.Combinatorics.Sensitivity

/-!
# The Friedgut–Kalai–Naor theorem

**Theorem** (`FKN.fkn`; Friedgut–Kalai–Naor 2002). Let `f : {0,1}ⁿ → {±1}` have Fourier
weight `∑ᵢ f̂({i})² ≥ 1 - δ` on level one, with `δ ≤ 1/324`. Then some coefficient has
`f̂({i})² ≥ 1 - 19 δ`. So `f` agrees with a dictator or an anti-dictator `±χ_{{i}}` outside a
`10 δ` fraction of the cube (`FKN.fkn_close`).

A Boolean function that is almost linear is therefore almost a dictator. This is the stability
version of the fact that the only linear Boolean functions are `±xᵢ`.

**Proof.** Let `ℓ = f^{=1} = ∑ᵢ aᵢ χ_{{i}}`, `s = ∑ aᵢ²`, and `q = ℓ² - 1`, a polynomial of
degree at most `2`.

1. `𝔼[(f - ℓ)²] = 1 - s ≤ δ`.
2. Where `(f - ℓ)² ≤ 1`, `q² ≤ 9 (f - ℓ)²`, because `|ℓ| ≤ 2` there. Elsewhere,
   Cauchy–Schwarz, Bonami's lemma `𝔼[q⁴] ≤ 81 𝔼[q²]²` and Markov give
   `𝔼[q² 1_{bad}]² ≤ 𝔼[q⁴] Pr[bad] ≤ 81 δ 𝔼[q²]²`. Together,
   `𝔼[q²] ≤ 18 δ`.
3. Flipping `xᵢ` changes `ℓ` by `2 aᵢ χ_{{i}}`, so `Lᵢ q = 2 aᵢ (χ_{{i}} ℓ - aᵢ)` and
   `Infᵢ(q) = 4 aᵢ² (s - aᵢ²)`. Since `deg q ≤ 2`, the total influence is at most
   `2 𝔼[q²]`, so `4 (s² - ∑ aᵢ⁴) ≤ 36 δ`.
4. `∑ aᵢ⁴ ≤ (max aᵢ²) s`, so `max aᵢ² ≥ s - 9δ/s ≥ 1 - 19 δ`.

This route avoids computing the fourth moment of a linear form: it uses the influence identity
of step 3 instead.

## References

* E. Friedgut, G. Kalai and A. Naor, *Boolean functions whose Fourier transform is concentrated
  on the first two levels*, Adv. in Appl. Math. 29 (2002).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §9.6.
-/

open Finset Real Bonami KKL

namespace FKN

variable {n : ℕ}

theorem wt_single (i : Fin n) : wt (single i) = 1 := by
  simp only [wt, single]
  rw [card_eq_one]
  exact ⟨i, by ext j; simp⟩

theorem wt_xor_le (y z : Fin n → Bool) : wt (fun i => xor (y i) (z i)) ≤ wt y + wt z := by
  simp only [wt]
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  cases hy : y i <;> cases hz : z i <;> simp_all

theorem wt_zero : wt (zero : Fin n → Bool) = 0 := by
  simp [wt, zero]

/-- A function whose Fourier coefficients vanish above degree `d` has degree `d`. -/
theorem isDeg_of_fhat {d : ℕ} {f : (Fin n → Bool) → ℝ}
    (h : ∀ y, d < wt y → fhat f y = 0) : IsDeg d f :=
  ⟨fhat f, h, fun x => (inversion f x).symm⟩

theorem χ_single_flip (i : Fin n) (x : Fin n → Bool) :
    χ (single i) (KKL.flip i x) = -χ (single i) x := by
  rw [χ_flip]
  simp [single]

section

variable (f : (Fin n → Bool) → ℝ)

/-- The level-one coefficients, as a function on sets. -/
noncomputable def c (y : Fin n → Bool) : ℝ := if wt y = 1 then fhat f y else 0

/-- The level-one part `ℓ = f^{=1}`. -/
noncomputable def ℓ (x : Fin n → Bool) : ℝ := ∑ y, c f y * χ y x

/-- `q = ℓ² - 1`. -/
noncomputable def q (x : Fin n → Bool) : ℝ := ℓ f x ^ 2 - 1

/-- The coefficient `aᵢ = f̂({i})`. -/
noncomputable def a (i : Fin n) : ℝ := fhat f (single i)

/-- The level-one weight `s = ∑ᵢ aᵢ²`. -/
noncomputable def s : ℝ := ∑ i, a f i ^ 2

theorem fhat_ℓ (y : Fin n → Bool) : fhat (ℓ f) y = c f y := fhat_expand _ y

theorem c_single (i : Fin n) : c f (single i) = a f i := by
  simp [c, a, wt_single]

theorem sum_c_sq : ∑ y, c f y ^ 2 = s f := by
  classical
  have hset : univ.filter (fun y : Fin n → Bool => wt y = 1) =
      univ.map ⟨single, single_injective⟩ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := Arrow.eq_single_of_wt h
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact wt_single i
  have : ∀ y, c f y ^ 2 = if wt y = 1 then fhat f y ^ 2 else 0 := fun y => by
    simp only [c]; split_ifs <;> simp
  simp only [this]
  rw [← sum_filter, hset, sum_map]
  rfl

theorem sum_ℓ_sq : ∑ x, ℓ f x ^ 2 = 2 ^ n * s f := by
  rw [sum_sq_eq]
  simp only [fhat_ℓ, sum_c_sq]

theorem sum_ℓ_χ (i : Fin n) : ∑ x, ℓ f x * χ (single i) x = 2 ^ n * a f i := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have := fhat_ℓ f (single i)
  rw [fhat, c_single] at this
  rw [← this, mul_div_cancel₀ _ h2]

/-- Flipping `xᵢ` changes `ℓ` by `2 aᵢ χ_{{i}}`. -/
theorem ℓ_flip (i : Fin n) (x : Fin n → Bool) :
    ℓ f (KKL.flip i x) = ℓ f x - 2 * a f i * χ (single i) x := by
  have h : ℓ f (KKL.flip i x) - ℓ f x = ∑ y, if y i then -2 * c f y * χ y x else 0 := by
    simp only [ℓ, χ_flip, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [sum_eq_single (single i)] at h
  · simp only [single, decide_true, ↓reduceIte, c_single] at h
    linarith
  · intro y _ hy
    split_ifs with hyi
    · by_cases hw : wt y = 1
      · obtain ⟨j, rfl⟩ := Arrow.eq_single_of_wt hw
        have : i = j := by simpa [single] using hyi
        exact absurd (by rw [this]) hy
      · simp [c, hw]
    · rfl
  · simp

theorem lap_q (i : Fin n) (x : Fin n → Bool) :
    lap i (q f) x = 2 * a f i * (χ (single i) x * ℓ f x - a f i) := by
  have hχ := Huang.χ_sq (single i) x
  simp only [lap, q, ℓ_flip]
  linear_combination (-2 * a f i ^ 2) * hχ

theorem sum_lap_q_sq (i : Fin n) :
    ∑ x, lap i (q f) x ^ 2 = 4 * a f i ^ 2 * (2 ^ n * (s f - a f i ^ 2)) := by
  have hχ := fun x => Huang.χ_sq (single i) x
  have : ∀ x, lap i (q f) x ^ 2 = 4 * a f i ^ 2 *
      (ℓ f x ^ 2 - 2 * a f i * (ℓ f x * χ (single i) x) + a f i ^ 2) := fun x => by
    rw [lap_q]
    linear_combination (4 * a f i ^ 2 * ℓ f x ^ 2) * hχ x
  simp only [this, sum_add_distrib, sum_sub_distrib, sum_ℓ_sq, ← mul_sum (s := univ),
    sum_ℓ_χ, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- `q = ℓ² - 1` has no Fourier weight above degree `2`. -/
theorem fhat_q (w : Fin n → Bool) (hw : 2 < wt w) : fhat (q f) w = 0 := by
  have hw0 : w ≠ zero := fun h => by rw [h, wt_zero] at hw; omega
  have hnum : ∑ x, q f x * χ w x = 0 := by
    have hexp : ∀ x, q f x * χ w x =
        ∑ y, ∑ z, c f y * c f z * (χ (fun i => xor (y i) (z i)) x * χ w x) - χ w x := by
      intro x
      have hsq : ℓ f x ^ 2 = ∑ y, ∑ z, c f y * c f z * χ (fun i => xor (y i) (z i)) x := by
        rw [sq, ℓ, sum_mul_sum]
        exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [← χ_mul]; ring
      rw [q, hsq, sub_mul, one_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun z _ => by ring
    simp only [hexp]
    rw [sum_sub_distrib, sum_χ]
    simp only [hw0, ↓reduceIte, sub_zero]
    refine sum_comm.trans (sum_eq_zero fun y _ => sum_comm.trans (sum_eq_zero fun z _ => ?_))
    rw [← mul_sum, sum_χ_mul]
    split_ifs with h
    · by_cases hy : wt y = 1
      · by_cases hz : wt z = 1
        · have := wt_xor_le y z
          rw [h, hy, hz] at this
          omega
        · simp [c, hz]
      · simp [c, hy]
    · rw [mul_zero]
  rw [fhat, hnum, zero_div]

theorem isDeg_q : IsDeg 2 (q f) := isDeg_of_fhat (fhat_q f)

end

section main

variable {f : (Fin n → Bool) → ℝ}

theorem sum_sub_sq (hf : IsBool f) : ∑ x, (f x - ℓ f x) ^ 2 = 2 ^ n * (1 - s f) := by
  rw [sum_sq_eq (fun x => f x - ℓ f x)]
  congr 1
  have : ∀ y, fhat (fun x => f x - ℓ f x) y ^ 2 = fhat f y ^ 2 - c f y ^ 2 := fun y => by
    rw [show fhat (fun x => f x - ℓ f x) y = fhat f y - fhat (ℓ f) y by
      simp only [fhat, sub_mul, sum_sub_distrib, sub_div], fhat_ℓ, c]
    split_ifs <;> ring
  simp only [this, sum_sub_distrib, sum_fhat_sq hf, sum_c_sq]

theorem s_le_one (hf : IsBool f) : s f ≤ 1 := by
  have h := sum_sub_sq hf
  have h0 : 0 ≤ ∑ x, (f x - ℓ f x) ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

/-- Pointwise: `q² ≤ 9 (f - ℓ)²` unless `(f - ℓ)² > 1`. -/
theorem sq_q_le (hf : IsBool f) (x : Fin n → Bool) :
    q f x ^ 2 ≤ 9 * (f x - ℓ f x) ^ 2 +
      q f x ^ 2 * (if 1 < (f x - ℓ f x) ^ 2 then 1 else 0) := by
  split_ifs with h
  · nlinarith [sq_nonneg (f x - ℓ f x)]
  · have h' := not_lt.mp h
    simp only [q, mul_zero, add_zero]
    rcases hf x with hx | hx <;> rw [hx] at h' ⊢
    · have h1 : 0 ≤ ℓ f x := by nlinarith
      have h2 : ℓ f x ≤ 2 := by nlinarith
      have : (ℓ f x + 1) ^ 2 ≤ 9 := by nlinarith
      calc (ℓ f x ^ 2 - 1) ^ 2 = (ℓ f x + 1) ^ 2 * (1 - ℓ f x) ^ 2 := by ring
        _ ≤ 9 * (1 - ℓ f x) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · have h1 : ℓ f x ≤ 0 := by nlinarith
      have h2 : -2 ≤ ℓ f x := by nlinarith
      have : (ℓ f x - 1) ^ 2 ≤ 9 := by nlinarith
      calc (ℓ f x ^ 2 - 1) ^ 2 = (ℓ f x - 1) ^ 2 * (-1 - ℓ f x) ^ 2 := by ring
        _ ≤ 9 * (-1 - ℓ f x) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- **Step 2**: `𝔼[q²] ≤ 18 δ`, via Bonami's lemma for the quadratic `q`. -/
theorem sum_q_sq_le (hf : IsBool f) (hδ : 1 - s f ≤ 1 / 324) :
    ∑ x, q f x ^ 2 ≤ 18 * (2 ^ n * (1 - s f)) := by
  set N : ℝ := 2 ^ n with hNdef
  have hN : 0 < N := by positivity
  set δ' := 1 - s f with hδ'
  have hδ0 : 0 ≤ δ' := by have := s_le_one hf; linarith
  set D : (Fin n → Bool) → ℝ := fun x => (f x - ℓ f x) ^ 2 with hD
  set b : (Fin n → Bool) → ℝ := fun x => if 1 < D x then 1 else 0 with hb
  set Q := ∑ x, q f x ^ 2 with hQdef
  set B := ∑ x, q f x ^ 2 * b x with hBdef
  have hsD : ∑ x, D x = N * δ' := sum_sub_sq hf
  have hQ : Q ≤ 9 * (N * δ') + B := by
    rw [← hsD, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => sq_q_le hf x
  have hb2 : ∑ x, b x ^ 2 ≤ N * δ' := by
    rw [← hsD]
    refine sum_le_sum fun x _ => ?_
    simp only [hb]
    split_ifs with h
    · linarith
    · have : 0 ≤ D x := sq_nonneg _
      simpa using this
  have hCS : B ^ 2 ≤ (∑ x, q f x ^ 4) * (N * δ') := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => q f x ^ 2) b
    simp only [← pow_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_left hb2 (sum_nonneg fun x _ =>
      Even.pow_nonneg (by decide) _))
  have hbon := bonami_sum (isDeg_q f)
  change N * ∑ x, q f x ^ 4 ≤ 9 ^ 2 * Q ^ 2 at hbon
  have hQ0 : 0 ≤ Q := sum_nonneg fun x _ => sq_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (by
    simp only [hb]; split_ifs <;> norm_num)
  have hB2 : B ^ 2 ≤ (Q / 2) ^ 2 := by
    have h1 : N * B ^ 2 ≤ N * (81 * δ' * Q ^ 2) := by
      calc N * B ^ 2 ≤ N * ((∑ x, q f x ^ 4) * (N * δ')) := mul_le_mul_of_nonneg_left hCS hN.le
        _ = (N * ∑ x, q f x ^ 4) * (N * δ') := by ring
        _ ≤ (9 ^ 2 * Q ^ 2) * (N * δ') := mul_le_mul_of_nonneg_right hbon (by positivity)
        _ = N * (81 * δ' * Q ^ 2) := by ring
    have h2 := le_of_mul_le_mul_left h1 hN
    nlinarith [sq_nonneg Q]
  have hBQ : B ≤ Q / 2 := (pow_le_pow_iff_left₀ hB0 (by positivity) two_ne_zero).mp hB2
  linarith

omit f in
/-- **Step 3**: the total influence of `q` is `4 (s² - ∑ aᵢ⁴)`, at most `2 𝔼[q²]`. -/
theorem infl_bound (f : (Fin n → Bool) → ℝ) :
    4 * (s f ^ 2 - ∑ i, a f i ^ 4) * 2 ^ n ≤ 2 * ∑ x, q f x ^ 2 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have htot : totalInf (q f) = 4 * (s f ^ 2 - ∑ i, a f i ^ 4) := by
    simp only [KKL.totalInf, KKL.inf, sum_lap_q_sq]
    have : ∀ i, 4 * a f i ^ 2 * (2 ^ n * (s f - a f i ^ 2)) / 2 ^ n =
        4 * (a f i ^ 2 * s f - a f i ^ 4) := fun i => by
      field_simp
    simp only [this, ← mul_sum, sum_sub_distrib, ← sum_mul]
    rw [show ∑ i, a f i ^ 2 = s f from rfl]
    ring
  have hle : totalInf (q f) ≤ 2 * ∑ y, fhat (q f) y ^ 2 := by
    rw [totalInf_eq, mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : wt y ≤ 2
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hy) (sq_nonneg _)
    · rw [fhat_q f y (not_le.mp hy)]
      simp
  rw [htot] at hle
  have hsq := sum_sq_eq (q f)
  rw [hsq]
  nlinarith

/-- **The FKN theorem**: if `∑ᵢ f̂({i})² ≥ 1 - δ` with `δ ≤ 1/324`, then some
`f̂({i})² ≥ 1 - 19 δ`. -/
theorem fkn (hf : IsBool f) {δ : ℝ} (hδ : δ ≤ 1 / 324) (hs : 1 - δ ≤ s f) :
    ∃ i, 1 - 19 * δ ≤ a f i ^ 2 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hs1 := s_le_one hf
  set δ' := 1 - s f with hδ'
  have hδ'0 : 0 ≤ δ' := by linarith
  have hδ'δ : δ' ≤ δ := by linarith
  have hQ := sum_q_sq_le hf (by linarith)
  have hI := infl_bound f
  have h9 : s f ^ 2 - ∑ i, a f i ^ 4 ≤ 9 * δ' := by
    have : 4 * (s f ^ 2 - ∑ i, a f i ^ 4) * 2 ^ n ≤ 36 * δ' * 2 ^ n := by linarith
    have := le_of_mul_le_mul_right this hN
    linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [s] at hs
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hmax⟩ := exists_max_image univ (fun i => a f i ^ 2) univ_nonempty
  refine ⟨i, ?_⟩
  set M := a f i ^ 2
  have h4 : ∑ j, a f j ^ 4 ≤ M * s f := by
    rw [s, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := hmax j (mem_univ _)
    calc a f j ^ 4 = a f j ^ 2 * a f j ^ 2 := by ring
      _ ≤ M * a f j ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hspos : 0 < s f := by linarith
  have key : (1 - 19 * δ') * s f ≤ M * s f := by nlinarith
  have := le_of_mul_le_mul_right key hspos
  linarith

/-- **FKN, closeness form**: `f` agrees with `±χ_{{i}}` outside a `10 δ` fraction of the cube. -/
theorem fkn_close (hf : IsBool f) {δ : ℝ} (hδ : δ ≤ 1 / 324) (hs : 1 - δ ≤ s f) :
    ∃ i, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (#{x | f x ≠ σ * χ (single i) x} : ℝ) ≤ 10 * δ * 2 ^ n := by
  classical
  obtain ⟨i, hi⟩ := fkn hf hδ hs
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  set A := a f i with hA
  have hA1 : |A| ≤ 1 := by
    have h1 : A ^ 2 ≤ s f := single_le_sum (f := fun j => a f j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    have h2 := s_le_one hf
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  set σ : ℝ := if 0 ≤ A then 1 else -1 with hσ
  have hσA : σ * A = |A| := by
    simp only [hσ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hσ1 : σ = 1 ∨ σ = -1 := by simp only [hσ]; split_ifs <;> simp
  refine ⟨i, σ, hσ1, ?_⟩
  set g : (Fin n → Bool) → ℝ := fun x => f x * (σ * χ (single i) x) with hg
  have hsumfχ : ∑ x, f x * χ (single i) x = 2 ^ n * A := by
    rw [hA, a, fhat, mul_div_cancel₀ _ hN.ne']
  have hsumg : ∑ x, g x = 2 ^ n * |A| := by
    rw [← hσA]
    simp only [hg]
    rw [show ∑ x, f x * (σ * χ (single i) x) = σ * ∑ x, f x * χ (single i) x by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring, hsumfχ]
    ring
  have hgval : ∀ x, g x = if f x ≠ σ * χ (single i) x then -1 else 1 := by
    intro x
    have hχ := Huang.χ_sq (single i) x
    have hσsq : σ * σ = 1 := by rcases hσ1 with h | h <;> rw [h] <;> norm_num
    rcases hf x with hx | hx <;> rcases hσ1 with h | h <;>
      rcases mul_self_eq_one_iff.mp hχ with hc | hc <;> simp [hg, hx, h, hc] <;> norm_num
  have hcard : (#{x | f x ≠ σ * χ (single i) x} : ℝ) + #{x | ¬f x ≠ σ * χ (single i) x} =
      2 ^ n := by
    have := card_filter_add_card_filter_not (s := univ) (fun x => f x ≠ σ * χ (single i) x)
    rw [card_univ] at this
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hsum2 : ∑ x, g x = -(#{x | f x ≠ σ * χ (single i) x} : ℝ) +
      #{x | ¬f x ≠ σ * χ (single i) x} := by
    rw [sum_congr rfl fun x _ => hgval x, sum_ite, sum_const, sum_const]
    simp
  have habs : 1 - |A| ≤ 1 - A ^ 2 := by
    have : A ^ 2 = |A| * |A| := by rw [abs_mul_abs_self, sq]
    nlinarith [abs_nonneg A]
  nlinarith

end main

end FKN
