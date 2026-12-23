/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KKL

/-!
# Friedgut's junta theorem

A Boolean function with small total influence is close to a function of few coordinates.

**Theorem** (`KKL.friedgut`; Friedgut 1998). Let `f : {0,1}ⁿ → {±1}` have total influence
`I[f] ≤ K` and let `ε > 0`. Then there is a set `J` of at most `4 K³ 9^d / ε²` coordinates, where
`d = ⌈2K/ε⌉`, and a `±1`-valued function `g` depending only on the coordinates in `J`, such
that `f ≠ g` on at most an `ε` fraction of the cube. So `|J| = exp(O(K/ε))`, independently of
`n`.

**Proof.** Let `J` be the coordinates of influence at least `τ = (ε / (2 K 3^d))²`. There are at
most `K/τ` of them. Let `h = ∑_{S ⊆ J} f̂(S) χ_S` and `g = sgn h`; then `g` depends only on `J`.
Wherever `f ≠ g` we have `|f - h| ≥ 1`, so the disagreement is at most
`𝔼(f - h)² = ∑_{S ⊄ J} f̂(S)²`. The sets of size above `d` contribute at most
`I[f]/(d+1) ≤ ε/2`. A set `S ⊄ J` with `|S| ≤ d` contains some `i ∉ J`, so these sets
contribute at most `∑_{i ∉ J} ∑_{S ∋ i, |S| ≤ d} f̂(S)² ≤ ∑_{i ∉ J} 3^d √τ Infᵢ ≤ ε/2`, by the
low-degree influence bound behind KKL (`KKL.lowInf_le`).

## References

* E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*,
  Combinatorica 18 (1998).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §9.6.
-/

open Finset Real Bonami

namespace KKL

variable {n : ℕ}

theorem fhat_sub (f g : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    fhat (fun x => f x - g x) y = fhat f y - fhat g y := by
  simp only [fhat, sub_mul, sum_sub_distrib, sub_div]

/-- `g` depends only on the coordinates in `J`. -/
def DependsOn (J : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x x', (∀ j ∈ J, x j = x' j) → g x = g x'

/-- `y ⊆ J`, viewing `y` as the indicator of a set. -/
def Sub (J : Finset (Fin n)) (y : Fin n → Bool) : Prop := ∀ i, y i = true → i ∈ J

instance (J : Finset (Fin n)) (y : Fin n → Bool) : Decidable (Sub J y) := by
  unfold Sub; infer_instance

theorem χ_dependsOn {J : Finset (Fin n)} {y : Fin n → Bool} (hy : Sub J y) :
    DependsOn J (χ y) := fun x x' h => by
  simp only [χ]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : y i = true
  · rw [h i (hy i hi)]
  · simp [Bool.eq_false_iff.2 hi]

/-- **Friedgut's junta theorem**: a `±1`-valued function with total influence at most `K` is
`ε`-close to a `±1`-valued function of at most `4 K³ 9^d / ε²` coordinates, `d = ⌈2K/ε⌉`. -/
theorem friedgut {f : (Fin n → Bool) → ℝ} (hf : IsBool f) {K ε : ℝ} (hK : 0 < K)
    (hfK : totalInf f ≤ K) (hε : 0 < ε) :
    ∃ J : Finset (Fin n), ∃ g : (Fin n → Bool) → ℝ,
      (J.card : ℝ) ≤ 4 * K ^ 3 * 9 ^ ⌈2 * K / ε⌉₊ / ε ^ 2 ∧ IsBool g ∧ DependsOn J g ∧
      ((univ.filter fun x => f x ≠ g x).card : ℝ) ≤ ε * 2 ^ n := by
  classical
  set d := ⌈2 * K / ε⌉₊
  have h3d : (0 : ℝ) < 3 ^ d := by positivity
  set τ : ℝ := (ε / (2 * K * 3 ^ d)) ^ 2
  have hτ : 0 < τ := by positivity
  have hsqτ : √τ = ε / (2 * K * 3 ^ d) := sqrt_sq (by positivity)
  set J := univ.filter fun i => τ ≤ inf i f
  set h : (Fin n → Bool) → ℝ := fun x => ∑ y, (if Sub J y then fhat f y else 0) * χ y x
  set g : (Fin n → Bool) → ℝ := fun x => if 0 ≤ h x then 1 else -1
  refine ⟨J, g, ?_, fun x => by by_cases hx : 0 ≤ h x <;> simp [g, hx], ?_, ?_⟩
  · -- few influential coordinates
    have hJ : τ * J.card ≤ K := by
      calc τ * J.card = ∑ _i ∈ J, τ := by simp [mul_comm]
        _ ≤ ∑ i ∈ J, inf i f := sum_le_sum fun i hi => (mem_filter.1 hi).2
        _ ≤ ∑ i, inf i f := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun i _ _ => inf_nonneg i f
        _ ≤ K := hfK
    have : (J.card : ℝ) ≤ K / τ := by rw [le_div_iff₀ hτ]; linarith
    refine this.trans (le_of_eq ?_)
    simp only [τ]
    have h9 : (9 : ℝ) ^ d = (3 ^ d) ^ 2 := by rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
    rw [h9]
    field_simp
    ring
  · -- `g = sgn h` depends only on `J`
    intro x x' hxx'
    have : h x = h x' := sum_congr rfl fun y _ => by
      by_cases hy : Sub J y
      · rw [χ_dependsOn hy x x' hxx']
      · simp [hy]
    simp only [g, this]
  · -- the disagreement is at most `𝔼(f - h)²`
    have hfh : ∀ y, fhat (fun x => f x - h x) y = if Sub J y then 0 else fhat f y := fun y => by
      rw [fhat_sub, show fhat h y = if Sub J y then fhat f y else 0 from fhat_expand _ y]
      split_ifs <;> ring
    have hdis : ((univ.filter fun x => f x ≠ g x).card : ℝ) ≤ ∑ x, (f x - h x) ^ 2 := by
      rw [card_filter, Nat.cast_sum]
      refine sum_le_sum fun x _ => ?_
      split_ifs with hne
      · push_cast
        simp only [g] at hne
        rcases hf x with hx | hx <;> rw [hx] at hne ⊢ <;> split_ifs at hne with hh <;>
          first | exact absurd rfl hne | nlinarith
      · push_cast; positivity
    rw [sum_sq_eq] at hdis
    simp only [hfh] at hdis
    -- the Fourier tail outside `J`
    have hd1 : (0 : ℝ) < d + 1 := by positivity
    have hterm : ∀ y : Fin n → Bool, (if Sub J y then 0 else fhat f y) ^ 2 ≤
        ∑ i ∈ univ.filter (fun i => i ∉ J), (if y i = true ∧ wt y ≤ d then fhat f y ^ 2 else 0) +
          (wt y : ℝ) * fhat f y ^ 2 / (d + 1) := fun y => by
      have hf2 := sq_nonneg (fhat f y)
      have hw0 : (0 : ℝ) ≤ wt y := Nat.cast_nonneg _
      have hS0 : 0 ≤ ∑ i ∈ univ.filter (fun i => i ∉ J),
          (if y i = true ∧ wt y ≤ d then fhat f y ^ 2 else 0) :=
        sum_nonneg fun i _ => by split_ifs <;> simp [sq_nonneg]
      by_cases hy : Sub J y
      · simp only [hy, ↓reduceIte]; rw [sq, zero_mul]; positivity
      simp only [hy, ↓reduceIte]
      by_cases hwd : wt y ≤ d
      · obtain ⟨i, hi, hiJ⟩ : ∃ i, y i = true ∧ i ∉ J := by
          by_contra hne; push Not at hne; exact hy hne
        have : fhat f y ^ 2 ≤ ∑ i ∈ univ.filter (fun i => i ∉ J),
            (if y i = true ∧ wt y ≤ d then fhat f y ^ 2 else 0) := by
          have hmem : i ∈ univ.filter (fun i => i ∉ J) := mem_filter.2 ⟨mem_univ i, hiJ⟩
          have := single_le_sum (f := fun i => if y i = true ∧ wt y ≤ d then fhat f y ^ 2 else 0)
            (fun i _ => by split_ifs <;> simp [sq_nonneg]) hmem
          simpa [hi, hwd] using this
        have : 0 ≤ (wt y : ℝ) * fhat f y ^ 2 / (d + 1) := by positivity
        linarith
      · have : (d : ℝ) + 1 ≤ wt y := by exact_mod_cast not_le.1 hwd
        have : fhat f y ^ 2 ≤ (wt y : ℝ) * fhat f y ^ 2 / (d + 1) := by
          rw [le_div_iff₀ hd1]; nlinarith
        linarith
    have hlow : ∑ y, ∑ i ∈ univ.filter (fun i => i ∉ J),
        (if y i = true ∧ wt y ≤ d then fhat f y ^ 2 else 0) ≤ ε / 2 := by
      rw [sum_comm]
      calc ∑ i ∈ univ.filter (fun i => i ∉ J), ∑ y,
            (if y i = true ∧ wt y ≤ d then fhat f y ^ 2 else 0)
          = ∑ i ∈ univ.filter (fun i => i ∉ J), lowInf i d f := rfl
        _ ≤ ∑ i ∈ univ.filter (fun i => i ∉ J), 3 ^ d * √τ * inf i f :=
            sum_le_sum fun i hi => lowInf_le hf i d (by
              have : i ∉ J := (mem_filter.1 hi).2
              simp only [J, mem_filter, mem_univ, true_and, not_le] at this
              exact this.le)
        _ ≤ ∑ i, 3 ^ d * √τ * inf i f := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun i _ _ => by have := inf_nonneg i f; positivity
        _ = 3 ^ d * √τ * totalInf f := by rw [← mul_sum]; rfl
        _ ≤ 3 ^ d * √τ * K := mul_le_mul_of_nonneg_left hfK (by positivity)
        _ = ε / 2 := by rw [hsqτ]; field_simp
    have hhigh : ∑ y, (wt y : ℝ) * fhat f y ^ 2 / (d + 1) ≤ ε / 2 := by
      rw [← sum_div, ← totalInf_eq, div_le_iff₀ hd1]
      have : 2 * K / ε ≤ d := Nat.le_ceil _
      rw [div_le_iff₀ hε] at this
      nlinarith
    have htail : ∑ y, (if Sub J y then 0 else fhat f y) ^ 2 ≤ ε := by
      calc ∑ y, (if Sub J y then 0 else fhat f y) ^ 2
          ≤ ∑ y, (∑ i ∈ univ.filter (fun i => i ∉ J),
              (if y i = true ∧ wt y ≤ d then fhat f y ^ 2 else 0) +
              (wt y : ℝ) * fhat f y ^ 2 / (d + 1)) := sum_le_sum fun y _ => hterm y
        _ ≤ ε / 2 + ε / 2 := by rw [sum_add_distrib]; linarith
        _ = ε := by ring
    calc ((univ.filter fun x => f x ≠ g x).card : ℝ)
        ≤ 2 ^ n * ∑ y, (if Sub J y then 0 else fhat f y) ^ 2 := hdis
      _ ≤ 2 ^ n * ε := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = ε * 2 ^ n := mul_comm _ _

end KKL
