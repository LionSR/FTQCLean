/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGPSmallSetFlipLTZ

/-!
# Robustness of the hypergraph product with equal degrees

This file proves Lemma 8 (ii) and Corollary 9 (robustness) of Leverrier–Tillich–Zémor
(*Quantum expander codes*, arXiv:1504.00822) when the two degrees are equal, `Δ_A = Δ_B`, with the
paper's constant `δ < 1/6`. For unequal degrees the paper's argument for Lemma 8 (ii) has a gap
(`docs/paper-gaps/ltz15_lemma8_unequal_degrees.tex`), and that case is not treated here.

* `ltz_local_arith_eq`: the case analysis of Lemma 8 with equal degrees. Besides the drop of
  Lemma 8 (i), the chosen flip satisfies `|χ| ≤ |x|` whenever it is `x̄` or `x ∪ χ`. The case
  `|χ| > |x|` does not need it: then `x` itself is a good flip.
* `exists_good_flip_of_reduced23_eq`: Lemma 8, both parts, for a reduced error `x`. Some flip `F`
  inside one generator lowers the syndrome weight by at least `|F|/3`, and `x + F` has a
  representative modulo the stabilizers of weight at most `|x|`.
* `robust_of_uniq23`, `robust_of_expansion`: Corollary 9. If `x` has a representative of weight
  less than `W`, it has one of weight at most `3 |σ_X(x)|`.
-/

open Finset Matrix

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### The arithmetic with equal degrees -/

/-- **The case analysis of LTZ, Lemma 8, with equal degrees `Δ_A = Δ_B = n`.** In the notation of
`ltz_local_arith`, one of three flips has drop at least a third of its weight: `x`; or `x̄` or
`x ∪ χ`, with `Z + T ≤ X + Y`, so that `x ∪ χ`, which has the syndrome of `x̄`, does not increase
the weight of the error. -/
theorem ltz_local_arith_eq {n X Y Z T Xb Yb : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hT : 0 ≤ T) (hXb : 0 ≤ Xb) (hYb : 0 ≤ Yb) (hnB : X + Z + Xb = n) (hnA : Y + T + Yb = n)
    (hZ3 : 3 * Z + 1 ≤ n) (hT3 : 3 * T + 1 ≤ n) (hred : 2 * (X + Y) ≤ n + n) :
    X + Y ≤ 3 * (X * Yb + Xb * Y - X * T - Y * Z) ∨
      (Z + T ≤ X + Y ∧ 1 ≤ Xb + Yb ∧ Xb + Yb ≤ 3 * (X * Yb + Xb * Y - Xb * T - Yb * Z)) ∨
      (Z + T ≤ X + Y ∧ n + n - Xb - Yb ≤ 3 * (X * Yb + Xb * Y - Xb * T - Yb * Z)) := by
  by_cases hZT : Z + T ≤ X + Y
  · rcases ltz_local_arith hX hY hZ hT hXb hYb hnB hnA hZ3 hT3 hred with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hZT, h⟩)
    · exact Or.inr (Or.inr ⟨hZT, h⟩)
  · -- `x` is small: `3 (X + Y) ≤ 2 n`, and then `x` is a good flip
    left
    push Not at hZT
    have hS : 3 * (X + Y) ≤ 2 * n := by linarith
    have hXb' : Xb = n - X - Z := by linarith
    have hYb' : Yb = n - Y - T := by linarith
    subst hXb' hYb'
    have h1 : 0 ≤ 2 * n - 3 * (X + Y) := by linarith
    have h2 : 0 ≤ n - 1 - 3 * T := by linarith
    have h3 : 0 ≤ n - 1 - 3 * Z := by linarith
    nlinarith [mul_nonneg (add_nonneg hX hY) h1, sq_nonneg (X - Y), mul_nonneg hX h2,
      mul_nonneg hY h3]

/-! ### Lemma 8, both parts -/

/-- Adding the generator `(a, b)` to the flip of `(P, Q)` gives the flip of the complement. -/
theorem flipVec_add_hgpHZ {a : ι} {b : κ} {P : Finset ι} {Q : Finset κ} (hP : P ⊆ rn H b)
    (hQ : Q ⊆ cn H a) :
    flipVec a b P Q + hgpHZ H H (a, b) = flipVec a b (rn H b \ P) (cn H a \ Q) := by
  rw [hgpHZ_eq_flipVec]
  funext q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · have hPj : j₂ ∈ P → j₂ ∈ rn H b := fun h => hP h
    simp only [flipVec, Pi.add_apply, Sum.elim_inl, mem_sdiff]
    by_cases h1 : j₁ = a <;> by_cases h2 : j₂ ∈ P <;> by_cases h3 : j₂ ∈ rn H b <;>
      simp_all [F2.add_self]
  · have hQi : i₁ ∈ Q → i₁ ∈ cn H a := fun h => hQ h
    simp only [flipVec, Pi.add_apply, Sum.elim_inr, mem_sdiff]
    by_cases h1 : i₂ = b <;> by_cases h2 : i₁ ∈ Q <;> by_cases h3 : i₁ ∈ cn H a <;>
      simp_all [F2.add_self]

/-- A flip inside the support of `x` lowers its weight. -/
theorem hammingNorm_add_flipVec_le (x : Qb κ ι → F2) (a : ι) (b : κ) {P : Finset ι}
    {Q : Finset κ} (hxP : ∀ j ∈ P, x (Sum.inl (a, j)) ≠ 0)
    (hxQ : ∀ i ∈ Q, x (Sum.inr (i, b)) ≠ 0) :
    hammingNorm (x + flipVec a b P Q) ≤ hammingNorm x := by
  have h := weight_add_flipVec_ge x a b subset_rfl subset_rfl hxP hxQ
  have : ((hammingNorm (x + flipVec a b P Q) : ℕ) : ℤ) ≤ hammingNorm x := by
    have h0 : (0 : ℤ) ≤ ((#P + #Q : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith
  exact_mod_cast this

/-- **Good flips on the critical generator, with the weight** (LTZ, Lemma 8, local form, equal
degrees). Under the hypotheses of `exists_flip_local23`, let `(P₀, Q₀)` lie in the support of `x`
and the generator have `|Γ(a)| = |Γ(b)|`. Then the flip also leaves `x` with a representative,
modulo the stabilizers, of weight at most `|x|`. -/
theorem exists_flip_local23_eq (x : Qb κ ι → F2) (σ : κ × ι → F2) {a : ι} {b : κ}
    {UA : Finset κ} {UB : Finset ι} (hUA : UA ⊆ cn H a) (hUB : UB ⊆ rn H b)
    (huA : 2 * #(cn H a) + 1 ≤ 3 * #UA) (huB : 2 * #(rn H b) + 1 ≤ 3 * #UB)
    (hdeg : #(cn H a) = #(rn H b))
    {P₀ : Finset ι} {Q₀ : Finset κ} (hP₀ : P₀ ⊆ UB) (hQ₀ : Q₀ ⊆ UA)
    (hxP : ∀ j ∈ P₀, x (Sum.inl (a, j)) ≠ 0) (hxQ : ∀ i ∈ Q₀, x (Sum.inr (i, b)) ≠ 0)
    (hσ : ∀ i ∈ UA, ∀ j ∈ UB,
      σ (i, j) = (if j ∈ P₀ then 1 else 0) + (if i ∈ Q₀ then 1 else 0))
    (hne : 0 < #P₀ + #Q₀) (hred : 2 * (#P₀ + #Q₀) ≤ #(cn H a) + #(rn H b)) :
    ∃ P Q, P ⊆ rn H b ∧ Q ⊆ cn H a ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤
        3 * ((hammingNorm σ : ℤ) - hammingNorm (σ + hgpHX H H *ᵥ flipVec a b P Q)) ∧
      ∃ z ∈ LinearCode.ofGenerator (hgpHZ H H),
        hammingNorm (x + flipVec a b P Q + z) ≤ hammingNorm x := by
  have hp := card_le_card hP₀
  have hq := card_le_card hQ₀
  have hcA := card_le_card hUA
  have hcB := card_le_card hUB
  have hPc : UB \ P₀ ⊆ UB := sdiff_subset
  have hQc : UA \ Q₀ ⊆ UA := sdiff_subset
  have hPcard : #(UB \ P₀) = #UB - #P₀ := card_sdiff_of_subset hP₀
  have hQcard : #(UA \ Q₀) = #UA - #Q₀ := card_sdiff_of_subset hQ₀
  -- the flip `x ∪ χ` and its weight
  have hP₁ : rn H b \ (UB \ P₀) ⊆ rn H b := sdiff_subset
  have hQ₁ : cn H a \ (UA \ Q₀) ⊆ cn H a := sdiff_subset
  have hP₀₁ : P₀ ⊆ rn H b \ (UB \ P₀) := fun j hj =>
    mem_sdiff.2 ⟨hUB (hP₀ hj), fun h => (mem_sdiff.1 h).2 hj⟩
  have hQ₀₁ : Q₀ ⊆ cn H a \ (UA \ Q₀) := fun i hi =>
    mem_sdiff.2 ⟨hUA (hQ₀ hi), fun h => (mem_sdiff.1 h).2 hi⟩
  have hcardP₁ : #(rn H b \ (UB \ P₀)) = #(rn H b) - (#UB - #P₀) := by
    rw [card_sdiff_of_subset (hPc.trans hUB), hPcard]
  have hcardQ₁ : #(cn H a \ (UA \ Q₀)) = #(cn H a) - (#UA - #Q₀) := by
    rw [card_sdiff_of_subset (hQc.trans hUA), hQcard]
  have hw₁ : (#(rn H b) : ℤ) - #UB + (#(cn H a) - #UA) ≤ #P₀ + #Q₀ →
      hammingNorm (x + flipVec a b (rn H b \ (UB \ P₀)) (cn H a \ (UA \ Q₀))) ≤
        hammingNorm x := by
    intro hZT
    have h := weight_add_flipVec_ge x a b hP₀₁ hQ₀₁ hxP hxQ
    rw [hcardP₁, hcardQ₁] at h
    have : ((hammingNorm (x + flipVec a b (rn H b \ (UB \ P₀)) (cn H a \ (UA \ Q₀))) : ℕ) :
        ℤ) ≤ hammingNorm x := by
      push_cast [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_sub hcA, Nat.cast_sub hcB,
        Nat.cast_sub (Nat.sub_le_of_le_add (by omega : #UB ≤ #(rn H b) + #P₀)),
        Nat.cast_sub (Nat.sub_le_of_le_add (by omega : #UA ≤ #(cn H a) + #Q₀)),
        Nat.cast_sub (show #P₀ + #Q₀ ≤ #(rn H b) - (#UB - #P₀) + (#(cn H a) - (#UA - #Q₀)) by
          omega)] at h
      linarith
    exact_mod_cast this
  -- the drop of `x`
  have hd1 := drop_flipVec_ge σ hUA hUB hP₀ hQ₀
  rw [sum_sgn_eq_of_eq σ _ hP₀ hQ₀ hσ fun i hi j hj => by
    rw [hgpHX_mulVec_flipVec_of_mem hUA hUB _ _ hi hj, hσ i hi j hj]] at hd1
  -- the drop of `x̄`
  have hd2 := drop_flipVec_ge σ hUA hUB hPc hQc
  rw [sum_sgn_eq_of_eq σ _ hP₀ hQ₀ hσ fun i hi j hj => by
    rw [hgpHX_mulVec_flipVec_of_mem hUA hUB _ _ hi hj, hσ i hi j hj]
    by_cases hjP : j ∈ P₀ <;> by_cases hiQ : i ∈ Q₀ <;>
      simp [hjP, hiQ, hi, hj, F2.add_self]] at hd2
  rw [hPcard, hQcard] at hd2
  have key := ltz_local_arith_eq (n := #(rn H b)) (X := #P₀) (Y := #Q₀)
    (Z := #(rn H b) - #UB) (T := #(cn H a) - #UA) (Xb := #UB - #P₀) (Yb := #UA - #Q₀)
    (by positivity) (by positivity) (by omega) (by omega) (by omega) (by omega) (by ring)
    (by rw [hdeg]; ring) (by omega) (by omega) (by rw [← hdeg] at hred ⊢; exact_mod_cast hred)
  have hdz : ((#(cn H a) : ℕ) : ℤ) = #(rn H b) := by exact_mod_cast hdeg
  rcases key with h | ⟨hZT, h0, h⟩ | ⟨hZT, h⟩
  · refine ⟨P₀, Q₀, hP₀.trans hUB, hQ₀.trans hUA, hne, ?_, 0, zero_mem _, ?_⟩
    · push_cast; linarith
    · rw [add_zero]
      exact hammingNorm_add_flipVec_le x a b (fun j hj => hxP j hj) (fun i hi => hxQ i hi)
  · refine ⟨UB \ P₀, UA \ Q₀, hPc.trans hUB, hQc.trans hUA, by omega, ?_,
      hgpHZ H H (a, b), LinearCode.row_mem_ofGenerator _ _, ?_⟩
    · rw [hPcard, hQcard]
      push_cast [Nat.cast_sub hp, Nat.cast_sub hq] at hd2 ⊢
      linarith
    · rw [add_assoc, flipVec_add_hgpHZ (hPc.trans hUB) (hQc.trans hUA)]
      refine hw₁ ?_
      linarith
  · refine ⟨rn H b \ (UB \ P₀), cn H a \ (UA \ Q₀), hP₁, hQ₁, ?_, ?_, 0, zero_mem _, ?_⟩
    · rw [hcardP₁, hcardQ₁]
      omega
    · rw [hgpHX_mulVec_flipVec_compl (hPc.trans hUB) (hQc.trans hUA), hcardP₁, hcardQ₁]
      push_cast [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_sub hcA, Nat.cast_sub hcB,
        Nat.cast_sub (Nat.sub_le_of_le_add (by omega : #UB ≤ #(rn H b) + #P₀)),
        Nat.cast_sub (Nat.sub_le_of_le_add (by omega : #UA ≤ #(cn H a) + #Q₀))] at hd2 h ⊢
      linarith
    · rw [add_zero]
      refine hw₁ ?_
      linarith

/-- **LTZ, Lemma 8, both parts, for a locally reduced error with equal degrees.** Under the
hypotheses of `exists_good_flip_of_reduced23`, if every bit and every check of `H` have the same
degree, `|Γ(a)| = |Γ(b)|`, the good flip `F` can be chosen so that `x + F` has a representative,
modulo the stabilizers, of weight at most `|x|`. -/
theorem exists_good_flip_of_reduced23_eq {W : ℕ} (hA : UniqA23 H W) (hB : UniqB23 H W)
    (hdeg : ∀ a b, #(cn H a) = #(rn H b))
    (x : Qb κ ι → F2) (hx : hgpHX H H *ᵥ x ≠ 0) (hW : hammingNorm x < W)
    (hred : ∀ g, hammingNorm x ≤ hammingNorm (x + hgpHZ H H g)) :
    ∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ cn H a ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤ 3 * ((hammingNorm (hgpHX H H *ᵥ x) : ℤ) -
        hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ flipVec a b P Q)) ∧
      ∃ z ∈ LinearCode.ofGenerator (hgpHZ H H),
        hammingNorm (x + flipVec a b P Q + z) ≤ hammingNorm x := by
  set σ := hgpHX H H *ᵥ x with hσdef
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (by simp [σ])
  have hW1 : 1 < W := by have := hammingNorm_pos_iff.2 hx0; omega
  by_cases hMA : ∃ p : ι × ι, x (Sum.inl p) ≠ 0
  · -- the first part is nonzero
    set SA := (univ.filter fun p : ι × ι => x (Sum.inl p) ≠ 0).image Prod.fst
    have hSA : ∀ j₁ j, x (Sum.inl (j₁, j)) ≠ 0 → j₁ ∈ SA := fun j₁ j h =>
      mem_image.2 ⟨(j₁, j), by simpa using h, rfl⟩
    obtain ⟨p, hp⟩ := hMA
    have hSAne : SA.Nonempty := ⟨p.1, hSA p.1 p.2 hp⟩
    have hSAc : #SA < W := (card_image_le.trans (card_inl_le x)).trans_lt hW
    obtain ⟨a, haS, huA⟩ := hA SA hSAne hSAc
    set UA := uA H SA a
    have hrowA : ∀ i ∈ UA, ∀ j, ∑ j₁, H i j₁ * x (Sum.inl (j₁, j)) = x (Sum.inl (a, j)) :=
      fun i hi j => sum_row_eq x (hSA · j) hi
    obtain ⟨j, hj⟩ : ∃ j, x (Sum.inl (a, j)) ≠ 0 := by
      obtain ⟨⟨a', j⟩, hq, rfl⟩ := mem_image.1 haS
      exact ⟨j, by simpa using hq⟩
    set E := ((univ.filter fun p : κ × κ => x (Sum.inr p) ≠ 0).filter (·.1 ∈ UA)).image Prod.snd
    have hE : ∀ i ∈ UA, ∀ i₂, x (Sum.inr (i, i₂)) ≠ 0 → i₂ ∈ E := fun i hi i₂ h =>
      mem_image.2 ⟨(i, i₂), by simpa [hi] using h, rfl⟩
    rcases E.eq_empty_or_nonempty with hE0 | hEne
    · -- no second-part error next to `U_A`: flip `(a, j)`
      obtain ⟨b, hb⟩ := hA.exists_check hW1 j
      refine ⟨a, b, {j}, ∅, singleton_subset_iff.2 (by simpa [rn] using hb), empty_subset _,
        by simp, single_A23 σ (uA_subset SA a) huA hb fun i hi => ?_, 0, zero_mem _, ?_⟩
      · rw [hσdef, hgpHX_mulVec_apply, hrowA i hi j, Finset.sum_eq_zero, add_zero]
        · exact hj
        · intro i₂ _
          by_cases h : x (Sum.inr (i, i₂)) = 0
          · rw [h, mul_zero]
          · have := hE i hi i₂ h; rw [hE0] at this; exact absurd this (notMem_empty _)
      · rw [add_zero]
        exact hammingNorm_add_flipVec_le x a b (fun j' hj' => by rwa [mem_singleton.1 hj'])
          (fun i hi => absurd hi (notMem_empty i))
    · have hEc : #E < W := (card_image_le.trans ((card_filter_le _ _).trans
        (card_inr_le x))).trans_lt hW
      obtain ⟨b, hbE, huB⟩ := hB E hEne hEc
      set UB := uB H E b
      have hcolB : ∀ i ∈ UA, ∀ j ∈ UB, ∑ i₂, H i₂ j * x (Sum.inr (i, i₂)) = x (Sum.inr (i, b)) :=
        fun i hi j hj => sum_col_eq x (hE i hi) hj
      set P₀ := UB.filter fun j => x (Sum.inl (a, j)) ≠ 0
      set Q₀ := UA.filter fun i => x (Sum.inr (i, b)) ≠ 0
      have hσ : ∀ i ∈ UA, ∀ j ∈ UB,
          σ (i, j) = (if j ∈ P₀ then 1 else 0) + (if i ∈ Q₀ then 1 else 0) := by
        intro i hi j hj
        rw [hσdef, hgpHX_mulVec_apply, hrowA i hi j, hcolB i hi j hj]
        simp only [P₀, Q₀, mem_filter, hi, hj, true_and]
        rcases F2.eq_zero_or_eq_one (x (Sum.inl (a, j))) with h1 | h1 <;>
          rcases F2.eq_zero_or_eq_one (x (Sum.inr (i, b))) with h2 | h2 <;> simp [h1, h2]
      have hne : 0 < #P₀ + #Q₀ := by
        obtain ⟨⟨i, b'⟩, hq, rfl⟩ := mem_image.1 hbE
        simp only [mem_filter, mem_univ, true_and] at hq
        have : i ∈ Q₀ := mem_filter.2 ⟨hq.2, hq.1⟩
        have := card_pos.2 ⟨i, this⟩
        omega
      -- `x` is reduced: it fills at most half of the generator `(a, b)`
      have hhalf : 2 * (#P₀ + #Q₀) ≤ #(cn H a) + #(rn H b) := by
        have hw := weight_add_flipVec_ge x a b (P := rn H b) (Q := cn H a)
          ((filter_subset _ _).trans (uB_subset E b)) ((filter_subset _ _).trans
            (uA_subset SA a)) (fun j hj => (mem_filter.1 hj).2) (fun i hi => (mem_filter.1 hi).2)
        have hr := hred (a, b)
        rw [hgpHZ_eq_flipVec] at hr
        have hr' : (hammingNorm x : ℤ) ≤ hammingNorm (x + flipVec a b (rn H b) (cn H a)) := by
          exact_mod_cast hr
        have h1 : #P₀ ≤ #(rn H b) := card_le_card ((filter_subset _ _).trans (uB_subset E b))
        have h2 : #Q₀ ≤ #(cn H a) := card_le_card ((filter_subset _ _).trans (uA_subset SA a))
        have : ((#P₀ + #Q₀ : ℕ) : ℤ) - ((#(rn H b) + #(cn H a) : ℕ) - (#P₀ + #Q₀ : ℕ)) ≤ 0 := by
          linarith
        push_cast [Nat.cast_sub (show #P₀ + #Q₀ ≤ #(rn H b) + #(cn H a) by omega)] at this
        omega
      obtain ⟨P, Q, hP, hQ, hpos, hd, hz⟩ := exists_flip_local23_eq x σ (uA_subset SA a)
        (uB_subset E b) huA huB (hdeg a b) (filter_subset _ _) (filter_subset _ _)
        (fun j hj => (mem_filter.1 hj).2) (fun i hi => (mem_filter.1 hi).2) hσ hne hhalf
      exact ⟨a, b, P, Q, hP, hQ, hpos, hd, hz⟩
  · -- the first part vanishes
    push Not at hMA
    obtain ⟨p, hp⟩ : ∃ p : κ × κ, x (Sum.inr p) ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (funext fun q => by rcases q with q | q <;> simp [hMA, h])
    set TB := (univ.filter fun p : κ × κ => x (Sum.inr p) ≠ 0).image Prod.snd
    have hTB : ∀ i i₂, x (Sum.inr (i, i₂)) ≠ 0 → i₂ ∈ TB := fun i i₂ h =>
      mem_image.2 ⟨(i, i₂), by simpa using h, rfl⟩
    have hTBc : #TB < W := (card_image_le.trans (card_inr_le x)).trans_lt hW
    obtain ⟨b, hbT, huB⟩ := hB TB ⟨p.2, hTB p.1 p.2 hp⟩ hTBc
    obtain ⟨i, hi⟩ : ∃ i, x (Sum.inr (i, b)) ≠ 0 := by
      obtain ⟨⟨i, b'⟩, hq, rfl⟩ := mem_image.1 hbT
      exact ⟨i, by simpa using hq⟩
    obtain ⟨a, ha⟩ := hB.exists_bit hW1 i
    refine ⟨a, b, ∅, {i}, empty_subset _, singleton_subset_iff.2 (by simpa [cn] using ha),
      by simp, single_B23 σ (uB_subset TB b) huB ha fun j hj => ?_, 0, zero_mem _, ?_⟩
    · rw [hσdef, hgpHX_mulVec_apply, sum_col_eq x (hTB i) hj, Finset.sum_eq_zero, zero_add]
      · exact hi
      · intro j₁ _; rw [hMA, mul_zero]
    · rw [add_zero]
      exact hammingNorm_add_flipVec_le x a b (fun j hj => absurd hj (notMem_empty j))
        (fun i' hi' => by rwa [mem_singleton.1 hi'])

theorem hgpHX_mulVec_of_mem_ofGenerator {z : Qb κ ι → F2}
    (hz : z ∈ LinearCode.ofGenerator (hgpHZ H H)) : hgpHX H H *ᵥ z = 0 := by
  have hle : LinearCode.ofGenerator (hgpHZ H H) ≤ LinearMap.ker (hgpHX H H).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    exact hgpHX_mulVec_hgpHZ H g
  exact hle hz

/-- **Robustness of the hypergraph product** (Leverrier–Tillich–Zémor, Corollary 9, for equal
degrees). Let the bits and the checks of `H` have unique-neighbour expansion with ratio `2/3` below
`W`, and let every bit and every check have the same degree. If `x` has a representative modulo
the stabilizers of weight less than `W`, it has one of weight at most `3 |σ_X(x)|`; that is,
`w_R(x) < W` implies `|σ_X(x)| ≥ w_R(x) / 3`. -/
theorem robust_of_uniq23 {W : ℕ} (hA : UniqA23 H W) (hB : UniqB23 H W)
    (hdeg : ∀ a b, #(cn H a) = #(rn H b)) (x : Qb κ ι → F2)
    (hx : ∃ z ∈ LinearCode.ofGenerator (hgpHZ H H), hammingNorm (x + z) < W) :
    ∃ z ∈ LinearCode.ofGenerator (hgpHZ H H),
      hammingNorm (x + z) ≤ 3 * hammingNorm (hgpHX H H *ᵥ x) := by
  classical
  have hdist := zDistGE_of_uniq hA.exists_uniq hB.exists_uniq
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  set S := LinearCode.ofGenerator (hgpHZ H H)
  induction hn : hammingNorm (hgpHX H H *ᵥ x) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨z₀, hz₀, hW⟩ := hx
    -- a representative of least weight
    obtain ⟨z₁, hz₁, hmin⟩ := (Set.toFinite (S : Set (Qb κ ι → F2))).toFinset.exists_min_image
      (fun z => hammingNorm (x + z)) ⟨z₀, by simpa using hz₀⟩
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe] at hz₁ hmin
    set y := x + z₁ with hy
    have hyW : hammingNorm y < W := (hmin z₀ hz₀).trans_lt hW
    have hσy : hgpHX H H *ᵥ y = hgpHX H H *ᵥ x := by
      rw [hy, mulVec_add, hgpHX_mulVec_of_mem_ofGenerator hz₁, add_zero]
    have hred : ∀ g, hammingNorm y ≤ hammingNorm (y + hgpHZ H H g) := fun g => by
      have := hmin (z₁ + hgpHZ H H g) (S.add_mem hz₁ (LinearCode.row_mem_ofGenerator _ g))
      rwa [← add_assoc] at this
    by_cases hσ0 : hgpHX H H *ᵥ x = 0
    · -- zero syndrome: `y` is a stabilizer
      have hyS : y ∈ S := hdist y (by rw [hσy, hσ0]) hyW
      refine ⟨z₁ + y, S.add_mem hz₁ hyS, ?_⟩
      rw [← add_assoc, ← hy]
      have : y + y = 0 := funext fun q => F2.add_self _
      rw [this]
      simp
    · obtain ⟨a, b, P, Q, -, -, hpos, hd, z₂, hz₂, hw⟩ :=
        exists_good_flip_of_reduced23_eq hA hB hdeg y (by rwa [hσy]) hyW hred
      set F := flipVec a b P Q
      set u := y + F + z₂ with hu
      have hσu : hgpHX H H *ᵥ u = hgpHX H H *ᵥ x + hgpHX H H *ᵥ F := by
        rw [hu, mulVec_add, mulVec_add, hgpHX_mulVec_of_mem_ofGenerator hz₂, add_zero, hσy]
      rw [hσy] at hd
      have hlt : hammingNorm (hgpHX H H *ᵥ u) < n := by
        rw [hσu, ← hn]
        have : (0 : ℤ) < #P + #Q := by exact_mod_cast hpos
        have : ((hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ F) : ℕ) : ℤ) <
            hammingNorm (hgpHX H H *ᵥ x) := by push_cast at hd; linarith
        exact_mod_cast this
      obtain ⟨z₃, hz₃, hu3⟩ := ih _ hlt u ⟨0, S.zero_mem, by rw [add_zero]; omega⟩ rfl
      refine ⟨z₁ + z₂ + z₃, S.add_mem (S.add_mem hz₁ hz₂) hz₃, ?_⟩
      have he : x + (z₁ + z₂ + z₃) = u + z₃ + F := by
        rw [hu, hy]
        have h2 : F + F = 0 := funext fun q => F2.add_self _
        calc x + (z₁ + z₂ + z₃) = x + z₁ + z₂ + z₃ + (F + F) := by rw [h2]; abel
          _ = x + z₁ + F + z₂ + z₃ + F := by abel
      rw [he]
      have hF : hammingNorm F = #P + #Q := hammingNorm_flipVec a b P Q
      have htri := hammingNorm_add_le (u + z₃) F
      rw [hσu] at hu3
      have : ((hammingNorm (u + z₃ + F) : ℕ) : ℤ) ≤ 3 * hammingNorm (hgpHX H H *ᵥ x) := by
        have h1 : ((hammingNorm (u + z₃ + F) : ℕ) : ℤ) ≤ hammingNorm (u + z₃) + (#P + #Q) := by
          rw [hF] at htri; exact_mod_cast htri
        have h2 : ((hammingNorm (u + z₃) : ℕ) : ℤ) ≤
            3 * hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ F) := by exact_mod_cast hu3
        push_cast at hd
        linarith
      rw [← hn]
      exact_mod_cast this

/-- **Robustness from expansion** (Leverrier–Tillich–Zémor, Corollary 9, for equal degrees). Let
every bit and every check of `H` have degree `c > 0`, and let the bits and the checks be
`(γ, δ)`-expanding below `W` with `δ < 1/6`. Then every `x` of reduced weight `w_R(x) < W` has
`|σ_X(x)| ≥ w_R(x) / 3`. -/
theorem robust_of_expansion {W c : ℕ} {δ : ℝ} (hdegA : ∀ a, #(cn H a) = c)
    (hdegB : ∀ b, #(rn H b) = c) (hc : 0 < c) (hδ : δ < 1 / 6)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * c * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * c * #T ≤ #(FlipDecoder.nbhd Hᵀ T)) (x : Qb κ ι → F2)
    (hx : ∃ z ∈ LinearCode.ofGenerator (hgpHZ H H), hammingNorm (x + z) < W) :
    ∃ z ∈ LinearCode.ofGenerator (hgpHZ H H),
      hammingNorm (x + z) ≤ 3 * hammingNorm (hgpHX H H *ᵥ x) :=
  robust_of_uniq23 (uniqA23_of_expansion hdegA hc hδ hexpA)
    (uniqB23_of_uniqA23_transpose (uniqA23_of_expansion (H := Hᵀ) hdegB hc hδ hexpB))
    (fun a b => by rw [hdegA a, hdegB b]) x hx

end HGPSSF
