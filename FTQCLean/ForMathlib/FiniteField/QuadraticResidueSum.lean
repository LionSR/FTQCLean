/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Counting and summing quadratic residues

For an odd prime `p`, let `R ⊆ (ℤ/p)ˣ` be the set of nonzero squares.

* `two_mul_card_residues`: `2 |R| = p - 1`;
* `two_mul_sum_residues`: `2 ∑_{r ∈ R} r = p |R|` when `p ≡ 1 (mod 4)` (pair `r ↔ p - r`, using
  that `-1` is a square);
* `four_mul_sum_residues`: hence `∑_{r ∈ R} r = p (p - 1) / 4` for `p ≡ 1 (mod 4)`, the residues
  being taken in `[1, p - 1]`.
-/

open Finset

namespace QuadraticResidueSum

variable {p : ℕ} [hp : Fact p.Prime]

open Classical in
/-- The nonzero squares mod `p`. -/
noncomputable def R (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun a => a ≠ 0 ∧ IsSquare a

open Classical in
/-- The nonsquares mod `p`. -/
noncomputable def N (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun a => a ≠ 0 ∧ ¬IsSquare a

theorem card_R_add_card_N : #(R p) + #(N p) + 1 = p := by
  classical
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod p))) (· = 0)
  have h2 := card_filter_add_card_filter_not
    (s := univ.filter fun a : ZMod p => ¬a = 0) IsSquare
  rw [filter_filter, filter_filter] at h2
  have e0 : (univ.filter fun a : ZMod p => a = 0) = {0} := by ext; simp
  rw [e0, card_singleton, card_univ, ZMod.card] at h1
  have eR : (univ.filter fun a : ZMod p => ¬a = 0 ∧ IsSquare a) = R p := by
    ext a; simp [R]
  have eN : (univ.filter fun a : ZMod p => ¬a = 0 ∧ ¬IsSquare a) = N p := by
    ext a; simp [N]
  rw [eR, eN] at h2
  omega

theorem two_mul_card_residues (hp2 : p ≠ 2) : 2 * #(R p) = p - 1 := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hsum := quadraticChar_sum_zero hF
  have hval : ∀ a : ZMod p, quadraticChar (ZMod p) a =
      (if a ∈ R p then 1 else 0) - (if a ∈ N p then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · simp [R, N, ha]
    · by_cases hs : IsSquare a
      · simp [R, N, ha, hs, (quadraticChar_one_iff_isSquare ha).mpr hs]
      · simp [R, N, ha, hs, (quadraticChar_neg_one_iff_not_isSquare).mpr hs]
  simp only [hval, sum_sub_distrib, sum_boole] at hsum
  have hc := card_R_add_card_N (p := p)
  have : #(univ.filter fun a => a ∈ R p) = #(R p) := by congr 1; ext; simp
  have h' : #(univ.filter fun a => a ∈ N p) = #(N p) := by congr 1; ext; simp
  rw [this, h', sub_eq_zero] at hsum
  have : #(R p) = #(N p) := by exact_mod_cast hsum
  omega

/-- For `p ≡ 1 (mod 4)`, pairing `r ↔ p - r` gives `2 ∑_{r ∈ R} r = p |R|`. -/
theorem two_mul_sum_residues (hp4 : p % 4 = 1) :
    2 * ∑ a ∈ R p, a.val = p * #(R p) := by
  have hneg1 : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; omega
  have hmem : ∀ a ∈ R p, -a ∈ R p := by
    intro a ha
    simp only [R, mem_filter, mem_univ, true_and] at ha ⊢
    refine ⟨neg_ne_zero.mpr ha.1, ?_⟩
    rw [neg_eq_neg_one_mul]
    exact hneg1.mul ha.2
  have hrefl : ∑ a ∈ R p, a.val = ∑ a ∈ R p, (-a).val := by
    refine sum_nbij' (fun a => -a) (fun a => -a) hmem hmem (fun a _ => neg_neg a)
      (fun a _ => neg_neg a) (fun a _ => by rw [neg_neg])
  have hpair : ∀ a ∈ R p, a.val + (-a).val = p := by
    intro a ha
    have ha0 : a ≠ 0 := (mem_filter.mp ha).2.1
    rw [ZMod.neg_val]
    simp only [ha0, ↓reduceIte]
    have := ZMod.val_lt a
    omega
  calc 2 * ∑ a ∈ R p, a.val = ∑ a ∈ R p, (a.val + (-a).val) := by
        rw [sum_add_distrib, ← hrefl]; ring
    _ = ∑ _a ∈ R p, p := sum_congr rfl hpair
    _ = p * #(R p) := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Sum of quadratic residues**: for `p ≡ 1 (mod 4)`, the quadratic residues in `[1, p - 1]`
sum to `p (p - 1) / 4`. -/
theorem four_mul_sum_residues (hp4 : p % 4 = 1) : 4 * ∑ a ∈ R p, a.val = p * (p - 1) := by
  have h2 : p ≠ 2 := by omega
  have hc := two_mul_card_residues h2
  have hs := two_mul_sum_residues hp4
  calc 4 * ∑ a ∈ R p, a.val = 2 * (2 * ∑ a ∈ R p, a.val) := by ring
    _ = p * (2 * #(R p)) := by rw [hs]; ring
    _ = p * (p - 1) := by rw [hc]

end QuadraticResidueSum
