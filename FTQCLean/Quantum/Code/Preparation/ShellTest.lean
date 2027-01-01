/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.HammingFilter

/-!
# Testing an entire shell with one protected qubit

Fix the pattern on any `r` active sites where a measured word differs from
the center. On the remaining sites the center is a *single* exception.
The logical rank argument therefore still works when the original shell
contains far more words than the code dimension. Summing over pinned
sets gives one binomial factor per outcome. A polynomial controlling
that factor yields a bound on the whole shell.
-/

open Finset Matrix

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {L : Set (Matrix (ι → X) (ι → X) ℂ)}
    {K s t b r ℓ : ℕ} {U : Matrix (ι → X) (ι → X) ℂ} {A : Finset ι}

omit [Fintype ι] [Fintype X] [DecidableEq ι] in
theorem hammingOn_eq_card_filter (A : Finset ι) (x y : ι → X) :
    hammingOn A x y = #{i ∈ A | x i ≠ y i} := by
  unfold hammingOn hammingDist
  rw [univ_eq_attach, filter_attach (fun i => x i ≠ y i), card_map, card_attach]

/-- The binomially weighted distribution of the remaining distance obeys
the ordinary signed test with `r` fewer degrees. Each choice of pinned
sites may carry an exceptional ball smaller than the protected dimension. -/
theorem LogicalDimensionGE.sum_choose_hamming_nonpos (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn A)
    (ha : ∀ B ∈ L, (Uᴴ * B * U).IsSupportedOn A)
    (hvol : hammingBallCard (Fintype.card X) (A.card - r) b < K)
    (p : Polynomial ℝ)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * (r + p.natDegree) → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hp : ∀ j : ℕ, b < j → j ≤ A.card - r → p.eval (j : ℝ) ≤ 0)
    (x : ι → X) (v : (ι → X) → ℂ) (hv : v ∈ Q) :
    ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * ((hammingOn A x y).choose r *
      p.eval (↑(hammingOn A x y - r) : ℝ)) ≤ 0 := by
  let D (y : ι → X) := A.filter fun i => x i ≠ y i
  let g (y : ι → X) := ‖(Uᴴ *ᵥ v) y‖ ^ 2 * p.eval (↑((D y).card - r) : ℝ)
  have htest (S : Finset ι) (hs : S ∈ A.powersetCard r) :
      ∑ y with S ⊆ D y, g y ≤ 0 := by
    obtain ⟨hsA, hsr⟩ := mem_powersetCard.mp hs
    have he := Finset.sdiff_sdiff_eq_self hsA
    have hc : (A \ S).card = A.card - r := by rw [card_sdiff_of_subset hsA, hsr]
    have hf (y : ι → X) : (∀ i ∈ S, x i ≠ y i) ↔ S ⊆ D y :=
      ⟨fun hy i hi => mem_filter.mpr ⟨hsA hi, hy i hi⟩,
        fun hy i hi => (mem_filter.mp (hy hi)).2⟩
    have ht := hL.sum_hamming_nonpos_on (A := A \ S) h hq ha
      (by rwa [hc] : hammingBallCard (Fintype.card X) (A \ S).card b < K) p
      (by rwa [he, hsr]) (by rwa [hc]) x v hv
    simp only [he, hf] at ht
    refine le_trans (le_of_eq (sum_congr rfl fun y hy => ?_)) ht
    have hdy := (mem_filter.mp hy).2
    have hu : (A \ S).filter (fun i => x i ≠ y i) = D y \ S := by
      ext i
      simp [D, and_assoc, and_comm]
    rw [hammingOn_eq_card_filter, hu, card_sdiff_of_subset hdy, hsr]
  have hh (y : ι → X) :
      (A.powersetCard r).filter (fun S => S ⊆ D y) = (D y).powersetCard r := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
  have ht := sum_nonpos htest
  simp only [sum_filter] at ht
  rw [sum_comm] at ht
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) ht
  rw [← sum_filter, hh, sum_const, nsmul_eq_mul, card_powersetCard, hammingOn_eq_card_filter]
  exact mul_left_comm _ _ _

/-- **Shell test with a nonnegative envelope.** The only dimension
requirement is protection of a single qubit. At positive remaining
distance the polynomial must absorb the binomial factor. -/
theorem LogicalDimensionGE.mul_shell_le_moment (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn A)
    (ha : ∀ B ∈ L, (Uᴴ * B * U).IsSupportedOn A) (hk : 2 ≤ K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    {p : Polynomial ℝ} (hdeg : r + p.natDegree ≤ ℓ)
    {a : ℝ} {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (h₀ : a - w r ≤ p.eval 0)
    (hp : ∀ j : ℕ, 0 < j → j ≤ A.card - r → p.eval (j : ℝ) ≤ 0)
    (hb : ∀ j : ℕ, 0 < j → j ≤ A.card - r →
      -w (j + r) ≤ ((j + r).choose r : ℝ) * p.eval (j : ℝ))
    (x : ι → X) {v : (ι → X) → ℂ} (hv : v ∈ Q) :
    a * (∑ y with hammingOn A x y = r, ‖(Uᴴ *ᵥ v) y‖ ^ 2) ≤
      ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * w (hammingOn A x y) := by
  have ht := hL.sum_choose_hamming_nonpos h hq ha
    (r := r) (b := 0) (by rw [hammingBallCard_zero]; exact hk) p
    (fun E he => hd E (he.trans (Nat.mul_le_mul_left _ hdeg))) hp x _ hv
  have hi (j : ℕ) (hj : j ≤ A.card) :
      (if j = r then a else 0) ≤ (j.choose r : ℝ) * p.eval (↑(j - r) : ℝ) + w j := by
    rcases lt_trichotomy j r with hlt | he | hgt
    · simpa only [ite_eq_right hlt.ne, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
        zero_mul, zero_add] using hw j
    · simp only [he, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, Nat.cast_zero]
      exact sub_le_iff_le_add.mp h₀
    · have hr := hb (j - r) (by omega) (Nat.sub_le_sub_right hj r)
      rw [Nat.sub_add_cancel hgt.le] at hr
      rw [ite_eq_right hgt.ne']
      exact neg_le_iff_add_nonneg.mp hr
  refine le_trans ?_ (add_le_of_nonpos_left ht)
  rw [sum_filter, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_add, mul_comm a]
  simpa only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero] using
    mul_le_mul_of_nonneg_left (hi _ (hammingOn_le A x y)) (sq_nonneg ‖(Uᴴ *ᵥ v) y‖)

end QCode
