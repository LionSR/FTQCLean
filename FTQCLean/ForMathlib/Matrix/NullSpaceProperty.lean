/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The null space property and `ℓ₁` recovery of sparse vectors

Let `A : Matrix m n ℝ`. For `S : Finset n` write `‖v_S‖₁ = ∑_{i ∈ S} |v i|`.
`A` has the **null space property of order `s`** if every nonzero `v` with `A v = 0` and every
`S` with `#S ≤ s` satisfy `‖v_S‖₁ < ‖v_{Sᶜ}‖₁`.

* `NullSpaceProperty.l1_recovery`: under the null space property, every `s`-sparse `x` is the
  unique minimiser of `‖z‖₁` subject to `A z = A x` (basis pursuit recovers `x` exactly).
* `NullSpaceProperty.of_l1_recovery`: conversely, if basis pursuit recovers every `s`-sparse
  vector, `A` has the null space property of order `s`.
* `NullSpaceProperty.stable`: under the **stable** null space property with constant `ρ < 1`,
  every `z` with `A z = A x` satisfies
  `(1 - ρ) ‖z - x‖₁ ≤ (1 + ρ) (‖z‖₁ - ‖x‖₁ + 2 ‖x_{Sᶜ}‖₁)` for every `#S ≤ s`; in particular an
  `ℓ₁` minimiser is within `2 (1 + ρ) / (1 - ρ) σ_s(x)₁` of `x`.

## References

* A. Cohen, W. Dahmen, R. DeVore, *Compressed sensing and best k-term approximation*,
  J. AMS 22 (2009).
* S. Foucart, H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, §4.1–4.2.
-/

open Finset Matrix

namespace NullSpaceProperty

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- The `ℓ₁` mass of `v` on `S`. -/
def l1 (S : Finset n) (v : n → ℝ) : ℝ := ∑ i ∈ S, |v i|

/-- The `ℓ₁` norm. -/
def norm1 (v : n → ℝ) : ℝ := l1 univ v

/-- `x` is `s`-sparse. -/
def Sparse (s : ℕ) (x : n → ℝ) : Prop := (univ.filter fun i => x i ≠ 0).card ≤ s

/-- The null space property of order `s`. -/
def NSP (A : Matrix m n ℝ) (s : ℕ) : Prop :=
  ∀ v : n → ℝ, A *ᵥ v = 0 → v ≠ 0 → ∀ S : Finset n, S.card ≤ s → l1 S v < l1 Sᶜ v

/-- The stable null space property of order `s` with constant `ρ`. -/
def StableNSP (A : Matrix m n ℝ) (s : ℕ) (ρ : ℝ) : Prop :=
  ∀ v : n → ℝ, A *ᵥ v = 0 → ∀ S : Finset n, S.card ≤ s → l1 S v ≤ ρ * l1 Sᶜ v

omit [Fintype n] [DecidableEq n] in
lemma l1_nonneg (S : Finset n) (v : n → ℝ) : 0 ≤ l1 S v :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma norm1_split (S : Finset n) (v : n → ℝ) : norm1 v = l1 S v + l1 Sᶜ v := by
  unfold norm1 l1
  rw [← sum_add_sum_compl S]

omit [Fintype n] [DecidableEq n] in
lemma l1_sub_le (S : Finset n) (u v : n → ℝ) : l1 S (u - v) ≤ l1 S u + l1 S v := by
  unfold l1
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_sub (u i) (v i)

/-- **Exact recovery.** Under the null space property of order `s`, every `s`-sparse `x` is the
unique `ℓ₁` minimiser in its fibre `{z | A z = A x}`. -/
theorem l1_recovery {A : Matrix m n ℝ} {s : ℕ} (hA : NSP A s) {x z : n → ℝ}
    (hx : Sparse s x) (hz : A *ᵥ z = A *ᵥ x) (hne : z ≠ x) : norm1 x < norm1 z := by
  set S := univ.filter fun i => x i ≠ 0 with hS
  have hv : A *ᵥ (x - z) = 0 := by rw [mulVec_sub, hz, sub_self]
  have hv0 : x - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h := hA _ hv hv0 S hx
  have hxc : l1 Sᶜ x = 0 := by
    unfold l1
    refine sum_eq_zero fun i hi => ?_
    have : ¬ x i ≠ 0 := by simpa [hS] using hi
    rw [not_not.mp this, abs_zero]
  have hzc : l1 Sᶜ z = l1 Sᶜ (x - z) := by
    unfold l1
    refine sum_congr rfl fun i hi => ?_
    have : x i = 0 := not_not.mp (by simpa [hS] using hi)
    rw [Pi.sub_apply, this, zero_sub, abs_neg]
  have hxs : l1 S x ≤ l1 S z + l1 S (x - z) := by
    unfold l1
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := abs_add_le (z i) (x i - z i)
    rwa [add_sub_cancel] at this
  rw [norm1_split S x, norm1_split S z, hxc, hzc]
  linarith

/-- **Converse.** If `ℓ₁` minimisation recovers every `s`-sparse vector uniquely, then `A` has the
null space property of order `s`. -/
theorem of_l1_recovery {A : Matrix m n ℝ} {s : ℕ}
    (h : ∀ x z : n → ℝ, Sparse s x → A *ᵥ z = A *ᵥ x → z ≠ x → norm1 x < norm1 z) :
    NSP A s := by
  intro v hv hv0 S hS
  set x : n → ℝ := fun i => if i ∈ S then v i else 0 with hx
  set z : n → ℝ := fun i => if i ∈ S then 0 else -v i with hz
  have hxz : x - z = v := by
    funext i
    simp only [hx, hz, Pi.sub_apply]
    split_ifs <;> ring
  have hsp : Sparse s x := by
    refine le_trans (card_le_card fun i hi => ?_) hS
    by_contra hiS
    simp [hx, hiS] at hi
  have hAz : A *ᵥ z = A *ᵥ x := by
    rw [← sub_eq_zero, ← mulVec_sub, ← neg_sub, mulVec_neg, hxz, hv, neg_zero]
  have hne : z ≠ x := by
    intro he
    rw [he, sub_self] at hxz
    exact hv0 hxz.symm
  have key := h x z hsp hAz hne
  have h1 : norm1 x = l1 S v := by
    rw [norm1_split S x]
    have a : l1 S x = l1 S v := sum_congr rfl fun i hi => by simp [hx, hi]
    have b : l1 Sᶜ x = 0 := sum_eq_zero fun i hi => by
      simp [hx, (mem_compl.mp hi)]
    rw [a, b, add_zero]
  have h2 : norm1 z = l1 Sᶜ v := by
    rw [norm1_split S z]
    have a : l1 S z = 0 := sum_eq_zero fun i hi => by simp [hz, hi]
    have b : l1 Sᶜ z = l1 Sᶜ v := sum_congr rfl fun i hi => by
      simp [hz, (mem_compl.mp hi)]
    rw [a, b, zero_add]
  rw [h1, h2] at key
  exact key

/-- **Stability.** Under the stable null space property with constant `0 ≤ ρ < 1`, any `z` in the
fibre of `x` satisfies `(1 - ρ) ‖z - x‖₁ ≤ (1 + ρ) (‖z‖₁ - ‖x‖₁ + 2 ‖x_{Sᶜ}‖₁)`. -/
theorem stable {A : Matrix m n ℝ} {s : ℕ} {ρ : ℝ} (hA : StableNSP A s ρ) (hρ : 0 ≤ ρ)
    {x z : n → ℝ} (hz : A *ᵥ z = A *ᵥ x) {S : Finset n} (hS : S.card ≤ s) :
    (1 - ρ) * norm1 (z - x) ≤ (1 + ρ) * (norm1 z - norm1 x + 2 * l1 Sᶜ x) := by
  have hv : A *ᵥ (z - x) = 0 := by rw [mulVec_sub, hz, sub_self]
  have h := hA _ hv S hS
  have hb := l1_sub_le Sᶜ z x
  have hxs : l1 S x ≤ l1 S z + l1 S (z - x) := by
    unfold l1
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := abs_sub (z i) (z i - x i)
    rwa [sub_sub_cancel] at this
  rw [norm1_split S (z - x), norm1_split S z, norm1_split S x]
  have hba : l1 Sᶜ (z - x) - l1 S (z - x) ≤
      l1 S z + l1 Sᶜ z - (l1 S x + l1 Sᶜ x) + 2 * l1 Sᶜ x := by linarith
  have := mul_le_mul_of_nonneg_left hba (by linarith : (0:ℝ) ≤ 1 + ρ)
  nlinarith [l1_nonneg Sᶜ (z - x)]

/-- **Best `s`-term approximation bound.** An `ℓ₁` minimiser `z` (`‖z‖₁ ≤ ‖x‖₁`) in the fibre of
`x` satisfies `(1 - ρ) ‖z - x‖₁ ≤ 2 (1 + ρ) ‖x_{Sᶜ}‖₁` for every `#S ≤ s`. -/
theorem stable_minimiser {A : Matrix m n ℝ} {s : ℕ} {ρ : ℝ} (hA : StableNSP A s ρ)
    (hρ : 0 ≤ ρ) {x z : n → ℝ} (hz : A *ᵥ z = A *ᵥ x) (hmin : norm1 z ≤ norm1 x)
    {S : Finset n} (hS : S.card ≤ s) :
    (1 - ρ) * norm1 (z - x) ≤ 2 * (1 + ρ) * l1 Sᶜ x := by
  have := stable hA hρ hz hS
  nlinarith

/-- The stable null space property with `ρ < 1` implies the null space property. -/
theorem nsp_of_stable {A : Matrix m n ℝ} {s : ℕ} {ρ : ℝ} (hA : StableNSP A s ρ) (hρ : ρ < 1) :
    NSP A s := by
  intro v hv hv0 S hS
  have h := hA v hv S hS
  have hpos : 0 < norm1 v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    unfold norm1 l1
    exact lt_of_lt_of_le (abs_pos.mpr hi)
      (single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ i))
  rw [norm1_split S v] at hpos
  have ha := l1_nonneg S v
  have hb := l1_nonneg Sᶜ v
  rcases hb.eq_or_lt with h0 | h0
  · rw [← h0] at h hpos
    linarith
  · nlinarith

end NullSpaceProperty
