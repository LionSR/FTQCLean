/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.SingleShotFGL

/-!
# Robustness of the hypergraph product

This file proves Corollary 9 (robustness) of Leverrier–Tillich–Zémor (*Quantum expander codes*,
arXiv:1504.00822) for any degrees, with the paper's constant `δ < 1/6`, by replacing the reduced
Hamming weight in Lemma 8 (ii) with a weighted one. The paper's argument for Lemma 8 (ii) with the
Hamming weight has a gap when the two degrees differ
(`docs/paper-gaps/ltz15_lemma8_unequal_degrees.tex`); that statement is not proved here.

Let every bit of `H` have degree `d_A` and every check degree `d_B`. The weighted weight is
`N(e) = |e ∩ A²| / d_B + |e ∩ B²| / d_A` (FGL's `‖·‖`; here `FGL.nw d_A d_B e = d_A d_B N(e)`):
every generator has weight `2`.

* `ltz_local_arith_w`: the case analysis of Lemma 8 for an `N`-reduced error. In the notation of
  `ltz_local_arith`, `N`-reducedness gives `x + y ≤ 1` for the normalized sizes `x = X / d_B`,
  `y = Y / d_A`, in place of `2 (X + Y) ≤ d_A + d_B`. Then `x` is a good flip, or `x̄` or `x ∪ χ`
  is a good flip with `z + t ≤ x + y`, so that it does not increase `N`. If `x + y ≤ 2/3`, `x` is
  always good; if `x + y > 2/3`, then `z + t < 2/3 < x + y`, and the cases of the paper go
  through.
* `exists_good_flip_of_nred`: Lemma 8 with `N`. An `N`-reduced error `x ≠ 0` whose parts on `A²`
  and `B²` are below the expansion radii of the bits and of the checks has a flip `F` inside one
  generator that lowers the syndrome weight by at least `|F|/3` and leaves `x + F` with a
  representative modulo the stabilizers of weight `N` at most `N(x)`.
* `robust_of_uniq23_w`, `robust_of_uniq23_ham`, `robust_of_expansion_w`: Corollary 9. If `x` has
  a representative of Hamming weight less than `m`, with `max(d_A, d_B) m ≤ d_A W_A` and
  `max(d_A, d_B) m ≤ d_B W_B` for the expansion radii `W_A` of the bits and `W_B` of the checks,
  it has one of weight at most `3 |σ_X(x)|`. For a biregular `H` with `n_A` bits and `n_B` checks,
  `n_A d_A = n_B d_B`, and `W_A = γ n_A`, `W_B = γ n_B` (up to rounding), this is the radius
  `m = γ min(n_A, n_B)` of the paper. For radii `γ_A n_A` and `γ_B n_B` with `n_B ≤ n_A`, the
  conditions give `m = min(γ_A, γ_B) n_B`: the paper's `min(γ_A n_A, γ_B n_B)` when
  `γ_B ≤ γ_A`, and less, `γ_A n_B`, when `γ_A < γ_B`.
* `robust_of_uniq23`, `robust_of_expansion`: the case of equal degrees and one radius `W`.
-/

open Finset Matrix

namespace HGPSSF

open FGL

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### The arithmetic of Lemma 8 for the weighted weight -/

/-- **The case analysis of LTZ, Lemma 8, for the weighted weight.** In the notation of
`ltz_local_arith`, with `nA = Δ_A` and `nB = Δ_B`, let `x` be reduced for the weighted weight,
`X Δ_A + Y Δ_B ≤ Δ_A Δ_B`. Then `x` is a good flip, or `x̄` or `x ∪ χ` is a good flip with
`Z Δ_A + T Δ_B ≤ X Δ_A + Y Δ_B`. -/
theorem ltz_local_arith_w {nA nB X Y Z T Xb Yb : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hT : 0 ≤ T) (hXb : 0 ≤ Xb) (hYb : 0 ≤ Yb) (hnB : X + Z + Xb = nB) (hnA : Y + T + Yb = nA)
    (hZ3 : 3 * Z + 1 ≤ nB) (hT3 : 3 * T + 1 ≤ nA) (hne : 1 ≤ X + Y)
    (hred : X * nA + Y * nB ≤ nA * nB) :
    X + Y ≤ 3 * (X * Yb + Xb * Y - X * T - Y * Z) ∨
      (Z * nA + T * nB ≤ X * nA + Y * nB ∧ 1 ≤ Xb + Yb ∧
        Xb + Yb ≤ 3 * (X * Yb + Xb * Y - Xb * T - Yb * Z)) ∨
      (Z * nA + T * nB ≤ X * nA + Y * nB ∧
        nA + nB - Xb - Yb ≤ 3 * (X * Yb + Xb * Y - Xb * T - Yb * Z)) := by
  have hnA0 : 0 ≤ nA := by linarith
  have hnB0 : 0 ≤ nB := by linarith
  have hZA := mul_le_mul_of_nonneg_right hZ3 hnA0
  have hTB := mul_le_mul_of_nonneg_right hT3 hnB0
  by_cases hS : 3 * (X * nA + Y * nB) ≤ 2 * (nA * nB)
  · -- `x + y ≤ 2/3`: `x` is a good flip, since `6 x y ≤ 3 (x + y)² / 2 ≤ x + y`
    left
    have hS0 : 0 ≤ X * nA + Y * nB := by positivity
    have h6 : 6 * (X * Y) * (nA * nB) ≤ (X * nA + Y * nB) * (nA * nB) := by
      nlinarith [sq_nonneg (X * nA - Y * nB), mul_le_mul_of_nonneg_left hS hS0]
    have hpos : 0 < nA * nB := by
      have : 0 < nA := by linarith
      have : 0 < nB := by linarith
      positivity
    have h6' : 6 * (X * Y) ≤ X * nA + Y * nB := le_of_mul_le_mul_right h6 hpos
    have h1 : 0 ≤ 2 * nA - 2 - 6 * T := by linarith
    have h2 : 0 ≤ 2 * nB - 2 - 6 * Z := by linarith
    have hXb' : Xb = nB - X - Z := by linarith
    have hYb' : Yb = nA - Y - T := by linarith
    subst hXb' hYb'
    nlinarith [mul_nonneg hX h1, mul_nonneg hY h2]
  push Not at hS
  -- `x + y > 2/3 > z + t`
  have hw : Z * nA + T * nB ≤ X * nA + Y * nB := by nlinarith
  by_cases hA : X ≤ Xb ∧ Y ≤ Yb
  · -- the error is the minority on both sides: flip it
    left
    have h1 : 1 ≤ 2 * (Yb - T) := by linarith [hA.2]
    have h2 : 1 ≤ 2 * (Xb - Z) := by linarith [hA.1]
    nlinarith [mul_le_mul_of_nonneg_left h1 hX, mul_le_mul_of_nonneg_left h2 hY]
  by_cases hB : Xb < X ∧ Yb < Y
  · -- the error is the majority on both sides: flip the complement
    right; left
    have h1 : 1 ≤ X - Z := by linarith [hB.1]
    have h2 : 1 ≤ Y - T := by linarith [hB.2]
    refine ⟨hw, ?_, ?_⟩
    · by_contra h
      have h0 : Xb = 0 := by linarith
      have h0' : Yb = 0 := by linarith
      subst h0 h0'
      have hX' : X = nB - Z := by linarith
      have hY' : Y = nA - T := by linarith
      subst hX' hY'
      nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h1 hYb, mul_le_mul_of_nonneg_left h2 hXb]
  -- the mixed case: the two drops add up to more than `(Δ_A + Δ_B) / 3`
  have hmix : (X + Xb) * (Y + Yb) ≤ 2 * (X * Yb + Xb * Y) := by
    rcases not_and_or.1 hA with h | h <;> rcases not_and_or.1 hB with h' | h' <;>
      · push Not at h h'; nlinarith
  have hsum : nA + nB + 1 ≤
      3 * ((X * Yb + Xb * Y - X * T - Y * Z) + (X * Yb + Xb * Y - Xb * T - Yb * Z)) := by
    have hp : 1 ≤ nA - 3 * T := by linarith
    have hq : 1 ≤ nB - 3 * Z := by linarith
    nlinarith [mul_le_mul hp hq zero_le_one (by linarith), mul_le_mul_of_nonneg_left hp hnB0,
      mul_le_mul_of_nonneg_left hq hnA0]
  have hXb1 : 1 ≤ Xb + Yb := by
    by_contra h
    have : Xb = 0 := by linarith
    have : Yb = 0 := by linarith
    rcases not_and_or.1 hA with h1 | h1 <;> rcases not_and_or.1 hB with h2 | h2 <;>
      push Not at h1 h2 <;> nlinarith
  by_cases hd : X * Yb + Xb * Y - Xb * T - Yb * Z ≤ X * Yb + Xb * Y - X * T - Y * Z
  · by_cases h1 : X + Y ≤ 3 * (X * Yb + Xb * Y - X * T - Y * Z)
    · exact Or.inl h1
    · -- the drop of `x̄` exceeds `Δ_A + Δ_B - |x| ≥ |x̄|`
      right; left
      push Not at h1
      exact ⟨hw, hXb1, by linarith⟩
  · right
    by_cases hh : 2 * (Xb + Yb) ≤ nA + nB
    · left; exact ⟨hw, hXb1, by linarith⟩
    · right; exact ⟨hw, by linarith⟩

/-! ### Flips and the weighted weight -/

/-- Adding the generator `(a, b)` to the flip of `(P, Q)` gives the flip of the complement. -/
theorem flipVec_add_hgpHZ {a : ι} {b : κ} {P : Finset ι} {Q : Finset κ} (hP : P ⊆ rn H b)
    (hQ : Q ⊆ FlipDecoder.nbr H a) :
    flipVec a b P Q + hgpHZ H H (a, b) = flipVec a b (rn H b \ P) (FlipDecoder.nbr H a \ Q) := by
  rw [hgpHZ_eq_flipVec]
  funext q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · have hPj : j₂ ∈ P → j₂ ∈ rn H b := fun h => hP h
    simp only [flipVec, Pi.add_apply, Sum.elim_inl, mem_sdiff]
    by_cases h1 : j₁ = a <;> by_cases h2 : j₂ ∈ P <;> by_cases h3 : j₂ ∈ rn H b <;>
      simp_all [F2.add_self]
  · have hQi : i₁ ∈ Q → i₁ ∈ FlipDecoder.nbr H a := fun h => hQ h
    simp only [flipVec, Pi.add_apply, Sum.elim_inr, mem_sdiff]
    by_cases h1 : i₂ = b <;> by_cases h2 : i₁ ∈ Q <;> by_cases h3 : i₁ ∈ FlipDecoder.nbr H a <;>
      simp_all [F2.add_self]

/-- Flipping `(P, Q)` changes the weighted weight by at most `d_A |P| + d_B |Q|`, less twice the
weight of the part `(P', Q')` on which `x` is nonzero. -/
theorem nw_add_flipVec_le (cA cB : ℕ) (x : Qb κ ι → F2) (a : ι) (b : κ) {P P' : Finset ι}
    {Q Q' : Finset κ} (hP : P' ⊆ P) (hQ : Q' ⊆ Q) (hxP : ∀ j ∈ P', x (Sum.inl (a, j)) ≠ 0)
    (hxQ : ∀ i ∈ Q', x (Sum.inr (i, b)) ≠ 0) :
    nw cA cB (x + flipVec a b P Q) + 2 * (cA * #P' + cB * #Q') ≤
      nw cA cB x + (cA * #P + cB * #Q) := by
  set xl : Qb κ ι → F2 := Sum.elim (x ∘ Sum.inl) 0
  set xr : Qb κ ι → F2 := Sum.elim 0 (x ∘ Sum.inr)
  have hl := weight_add_flipVec_ge xl a b hP (empty_subset (∅ : Finset κ))
    (fun j hj => by simpa [xl] using hxP j hj) (fun i hi => absurd hi (notMem_empty i))
  have hr := weight_add_flipVec_ge xr a b (empty_subset (∅ : Finset ι)) hQ
    (fun j hj => absurd hj (notMem_empty j)) (fun i hi => by simpa [xr] using hxQ i hi)
  have e1 : hammingNorm xl = hammingNorm (x ∘ Sum.inl) := by
    rw [hammingNorm_eq_parts]
    have : xl ∘ Sum.inr = 0 := rfl
    rw [this, hammingNorm_zero, add_zero]; rfl
  have e2 : hammingNorm (xl + flipVec a b P ∅) =
      hammingNorm ((x + flipVec a b P Q) ∘ Sum.inl) := by
    rw [hammingNorm_eq_parts]
    have h1 : (xl + flipVec a b P ∅) ∘ Sum.inr = 0 := by funext p; simp [xl, flipVec]
    have h2 : (xl + flipVec a b P ∅) ∘ Sum.inl = (x + flipVec a b P Q) ∘ Sum.inl := by
      funext p; simp [xl, flipVec]
    rw [h1, h2, hammingNorm_zero, add_zero]
  have e3 : hammingNorm xr = hammingNorm (x ∘ Sum.inr) := by
    rw [hammingNorm_eq_parts]
    have : xr ∘ Sum.inl = 0 := rfl
    rw [this, hammingNorm_zero, zero_add]; rfl
  have e4 : hammingNorm (xr + flipVec a b ∅ Q) =
      hammingNorm ((x + flipVec a b P Q) ∘ Sum.inr) := by
    rw [hammingNorm_eq_parts]
    have h1 : (xr + flipVec a b ∅ Q) ∘ Sum.inl = 0 := by funext p; simp [xr, flipVec]
    have h2 : (xr + flipVec a b ∅ Q) ∘ Sum.inr = (x + flipVec a b P Q) ∘ Sum.inr := by
      funext p; simp [xr, flipVec]
    rw [h1, h2, hammingNorm_zero, zero_add]
  rw [e1, e2] at hl
  rw [e3, e4] at hr
  simp only [card_empty, add_zero, zero_add] at hl hr
  have hP' := card_le_card hP
  have hQ' := card_le_card hQ
  have hl' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg cA : (0 : ℤ) ≤ cA)
  have hr' := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg cB : (0 : ℤ) ≤ cB)
  simp only [nw]
  zify
  linarith

/-- **Good flips on the critical generator, with the weighted weight** (LTZ, Lemma 8, local form).
Under the hypotheses of `exists_flip_local23`, with `(P₀, Q₀)` in the support of `x`, `cA` the
degree of `a` and `cB` the degree of `b`, and `x` reduced for the weighted weight on the
generator, `cA |P₀| + cB |Q₀| ≤ cA cB`, the flip also leaves `x` with a representative, modulo the
stabilizers, of weighted weight at most `nw x`. -/
theorem exists_flip_local23_w (x : Qb κ ι → F2) (σ : κ × ι → F2) {a : ι} {b : κ} {cA cB : ℕ}
    (hdA : #(FlipDecoder.nbr H a) = cA) (hdB : #(rn H b) = cB)
    {UA : Finset κ} {UB : Finset ι} (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b)
    (huA : 2 * #(FlipDecoder.nbr H a) + 1 ≤ 3 * #UA) (huB : 2 * #(rn H b) + 1 ≤ 3 * #UB)
    {P₀ : Finset ι} {Q₀ : Finset κ} (hP₀ : P₀ ⊆ UB) (hQ₀ : Q₀ ⊆ UA)
    (hxP : ∀ j ∈ P₀, x (Sum.inl (a, j)) ≠ 0) (hxQ : ∀ i ∈ Q₀, x (Sum.inr (i, b)) ≠ 0)
    (hσ : ∀ i ∈ UA, ∀ j ∈ UB,
      σ (i, j) = (if j ∈ P₀ then 1 else 0) + (if i ∈ Q₀ then 1 else 0))
    (hne : 0 < #P₀ + #Q₀) (hred : cA * #P₀ + cB * #Q₀ ≤ cA * cB) :
    ∃ P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤
        3 * ((hammingNorm σ : ℤ) - hammingNorm (σ + hgpHX H H *ᵥ flipVec a b P Q)) ∧
      ∃ z ∈ stab H, nw cA cB (x + flipVec a b P Q + z) ≤ nw cA cB x := by
  subst hdA hdB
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
  have hQ₁ : FlipDecoder.nbr H a \ (UA \ Q₀) ⊆ FlipDecoder.nbr H a := sdiff_subset
  have hP₀₁ : P₀ ⊆ rn H b \ (UB \ P₀) := fun j hj =>
    mem_sdiff.2 ⟨hUB (hP₀ hj), fun h => (mem_sdiff.1 h).2 hj⟩
  have hQ₀₁ : Q₀ ⊆ FlipDecoder.nbr H a \ (UA \ Q₀) := fun i hi =>
    mem_sdiff.2 ⟨hUA (hQ₀ hi), fun h => (mem_sdiff.1 h).2 hi⟩
  have hcardP₁ : #(rn H b \ (UB \ P₀)) = #(rn H b) - (#UB - #P₀) := by
    rw [card_sdiff_of_subset (hPc.trans hUB), hPcard]
  have hcardQ₁ : #(FlipDecoder.nbr H a \ (UA \ Q₀)) = #(FlipDecoder.nbr H a) - (#UA - #Q₀) := by
    rw [card_sdiff_of_subset (hQc.trans hUA), hQcard]
  have hw₁ : ((#(rn H b) : ℤ) - #UB) * #(FlipDecoder.nbr H a) + ((#(FlipDecoder.nbr H a) : ℤ) - #UA)
      * #(rn H b) ≤
      #P₀ * #(FlipDecoder.nbr H a) + #Q₀ * #(rn H b) →
      nw #(FlipDecoder.nbr H a) #(rn H b) (x + flipVec a b (rn H b \ (UB \ P₀)) (FlipDecoder.nbr H a
          \ (UA \ Q₀))) ≤
        nw #(FlipDecoder.nbr H a) #(rn H b) x := by
    intro hZT
    have h := nw_add_flipVec_le #(FlipDecoder.nbr H a) #(rn H b) x a b hP₀₁ hQ₀₁ hxP hxQ
    rw [hcardP₁, hcardQ₁] at h
    have h' : ((nw #(FlipDecoder.nbr H a) #(rn H b)
          (x + flipVec a b (rn H b \ (UB \ P₀)) (FlipDecoder.nbr H a \ (UA \ Q₀))) : ℕ) : ℤ) +
        2 * (#(FlipDecoder.nbr H a) * #P₀ + #(rn H b) * #Q₀) ≤
        nw #(FlipDecoder.nbr H a) #(rn H b) x + (#(FlipDecoder.nbr H a) * (#(rn H b) - (#UB - #P₀))
            +
          #(rn H b) * (#(FlipDecoder.nbr H a) - (#UA - #Q₀))) := by
      have := h
      zify [hp, hq, Nat.sub_le_of_le_add (by omega : #UB ≤ #(rn H b) + #P₀),
        Nat.sub_le_of_le_add (by omega : #UA ≤ #(FlipDecoder.nbr H a) + #Q₀)] at this
      linarith
    have : ((nw #(FlipDecoder.nbr H a) #(rn H b)
        (x + flipVec a b (rn H b \ (UB \ P₀)) (FlipDecoder.nbr H a \ (UA \ Q₀))) : ℕ) : ℤ) ≤
        nw #(FlipDecoder.nbr H a) #(rn H b) x := by nlinarith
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
  have hred' : ((#P₀ : ℕ) : ℤ) * #(FlipDecoder.nbr H a) + (#Q₀ : ℤ) * #(rn H b) ≤
      (#(FlipDecoder.nbr H a) : ℤ) * #(rn H b) := by
    have : ((#(FlipDecoder.nbr H a) * #P₀ + #(rn H b) * #Q₀ : ℕ) : ℤ)
        ≤ ((#(FlipDecoder.nbr H a) * #(rn H b) : ℕ) : ℤ) := by
      exact_mod_cast hred
    push_cast at this; linarith
  have key := ltz_local_arith_w (nA := #(FlipDecoder.nbr H a)) (nB := #(rn H b)) (X := #P₀) (Y :=
      #Q₀)
    (Z := #(rn H b) - #UB) (T := #(FlipDecoder.nbr H a) - #UA) (Xb := #UB - #P₀) (Yb := #UA - #Q₀)
    (by positivity) (by positivity) (by omega) (by omega) (by omega) (by omega) (by ring)
    (by ring) (by omega) (by omega) (by exact_mod_cast hne) hred'
  rcases key with h | ⟨hZT, h0, h⟩ | ⟨hZT, h⟩
  · refine ⟨P₀, Q₀, hP₀.trans hUB, hQ₀.trans hUA, hne, ?_, 0, zero_mem _, ?_⟩
    · push_cast; linarith
    · rw [add_zero]
      have := nw_add_flipVec_le #(FlipDecoder.nbr H a) #(rn H b) x a b subset_rfl subset_rfl hxP hxQ
      omega
  · refine ⟨UB \ P₀, UA \ Q₀, hPc.trans hUB, hQc.trans hUA, by omega, ?_,
      hgpHZ H H (a, b), hgpHZ_mem_stab (H := H) (a, b), ?_⟩
    · rw [hPcard, hQcard]
      push_cast [Nat.cast_sub hp, Nat.cast_sub hq] at hd2 ⊢
      linarith
    · rw [add_assoc, flipVec_add_hgpHZ (hPc.trans hUB) (hQc.trans hUA)]
      exact hw₁ (by linarith)
  · refine ⟨rn H b \ (UB \ P₀), FlipDecoder.nbr H a \ (UA \ Q₀), hP₁, hQ₁, ?_, ?_, 0, zero_mem _,
        ?_⟩
    · rw [hcardP₁, hcardQ₁]
      omega
    · rw [hgpHX_mulVec_flipVec_compl (hPc.trans hUB) (hQc.trans hUA), hcardP₁, hcardQ₁]
      push_cast [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_sub hcA, Nat.cast_sub hcB,
        Nat.cast_sub (Nat.sub_le_of_le_add (by omega : #UB ≤ #(rn H b) + #P₀)),
        Nat.cast_sub (Nat.sub_le_of_le_add (by omega : #UA ≤ #(FlipDecoder.nbr H a) + #Q₀))]
        at hd2 h ⊢
      linarith
    · rw [add_zero]
      exact hw₁ (by linarith)

/-! ### Lemma 8 with the weighted weight -/

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem card_filter_inl_eq (x : Qb κ ι → F2) :
    #(univ.filter fun p : ι × ι => x (Sum.inl p) ≠ 0) = hammingNorm (x ∘ Sum.inl) := rfl

omit [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem card_filter_inr_eq (x : Qb κ ι → F2) :
    #(univ.filter fun p : κ × κ => x (Sum.inr p) ≠ 0) = hammingNorm (x ∘ Sum.inr) := rfl

/-- **LTZ, Lemma 8, with the weighted weight.** Let every bit of `H` have degree `cA` and every
check degree `cB`, and let the bits have unique-neighbour expansion with ratio `2/3` below `WA`
and the checks below `WB`. Let `x ≠ 0` be reduced for the weighted weight, with fewer than `WA`
errors on `A²` and fewer than `WB` on `B²`. Then some flip `F` inside one generator lowers the
syndrome weight by at least `|F|/3` (part (i)), and `x + F` has a representative, modulo the
stabilizers, of weighted weight at most `nw x` (part (ii) for the weighted weight). In particular
the syndrome of `x` is nonzero. -/
theorem exists_good_flip_of_nred {WA WB cA cB : ℕ} (hA : UniqA23 H WA) (hB : UniqB23 H WB)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (x : Qb κ ι → F2) (hx0 : x ≠ 0) (hWA : hammingNorm (x ∘ Sum.inl) < WA)
    (hWB : hammingNorm (x ∘ Sum.inr) < WB) (hred : NRed H cA cB x) :
    ∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤ 3 * ((hammingNorm (hgpHX H H *ᵥ x) : ℤ) -
        hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ flipVec a b P Q)) ∧
      ∃ z ∈ stab H, nw cA cB (x + flipVec a b P Q + z) ≤ nw cA cB x := by
  set σ := hgpHX H H *ᵥ x with hσdef
  by_cases hMA : ∃ p : ι × ι, x (Sum.inl p) ≠ 0
  · -- the first part is nonzero
    set SA := (univ.filter fun p : ι × ι => x (Sum.inl p) ≠ 0).image Prod.fst
    have hSA : ∀ j₁ j, x (Sum.inl (j₁, j)) ≠ 0 → j₁ ∈ SA := fun j₁ j h =>
      mem_image.2 ⟨(j₁, j), by simpa using h, rfl⟩
    obtain ⟨p, hp⟩ := hMA
    have hSAne : SA.Nonempty := ⟨p.1, hSA p.1 p.2 hp⟩
    have hSAc : #SA < WA :=
      (card_image_le.trans (card_filter_inl_eq x).le).trans_lt hWA
    have hW1 : 1 < WA := by have := card_pos.2 hSAne; omega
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
        have := nw_add_flipVec_le cA cB x a b (P' := {j}) (Q' := ∅) subset_rfl subset_rfl
          (fun j' hj' => by rwa [mem_singleton.1 hj']) (fun i hi => absurd hi (notMem_empty i))
        simp only [card_singleton, card_empty, mul_zero, add_zero] at this
        omega
    · have hEc : #E < WB := (card_image_le.trans ((card_filter_le _ _).trans
        (card_filter_inr_eq x).le)).trans_lt hWB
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
      have hxP : ∀ j ∈ P₀, x (Sum.inl (a, j)) ≠ 0 := fun j hj => (mem_filter.1 hj).2
      have hxQ : ∀ i ∈ Q₀, x (Sum.inr (i, b)) ≠ 0 := fun i hi => (mem_filter.1 hi).2
      -- `x` is reduced for the weighted weight: `x + y ≤ 1` on the generator `(a, b)`
      have hhalf : cA * #P₀ + cB * #Q₀ ≤ cA * cB := by
        have hw := nw_add_flipVec_le cA cB x a b (P := rn H b) (Q := FlipDecoder.nbr H a)
          ((filter_subset _ _).trans (uB_subset E b)) ((filter_subset _ _).trans
            (uA_subset SA a)) hxP hxQ
        have hr := hred _ (hgpHZ_mem_stab (H := H) (a, b))
        rw [hgpHZ_eq_flipVec] at hr
        rw [hdegA a, hdegB b] at hw
        nlinarith
      obtain ⟨P, Q, hP, hQ, hpos, hd, hz⟩ := exists_flip_local23_w x σ (hdegA a) (hdegB b)
        (uA_subset SA a) (uB_subset E b) huA huB (filter_subset _ _) (filter_subset _ _)
        hxP hxQ hσ hne hhalf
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
    have hTBne : TB.Nonempty := ⟨p.2, hTB p.1 p.2 hp⟩
    have hTBc : #TB < WB := (card_image_le.trans (card_filter_inr_eq x).le).trans_lt hWB
    have hW1 : 1 < WB := by have := card_pos.2 hTBne; omega
    obtain ⟨b, hbT, huB⟩ := hB TB hTBne hTBc
    obtain ⟨i, hi⟩ : ∃ i, x (Sum.inr (i, b)) ≠ 0 := by
      obtain ⟨⟨i, b'⟩, hq, rfl⟩ := mem_image.1 hbT
      exact ⟨i, by simpa using hq⟩
    obtain ⟨a, ha⟩ := hB.exists_bit hW1 i
    refine ⟨a, b, ∅, {i}, empty_subset _, singleton_subset_iff.2 (by simpa [FlipDecoder.nbr] using
        ha),
      by simp, single_B23 σ (uB_subset TB b) huB ha fun j hj => ?_, 0, zero_mem _, ?_⟩
    · rw [hσdef, hgpHX_mulVec_apply, sum_col_eq x (hTB i) hj, Finset.sum_eq_zero, zero_add]
      · exact hi
      · intro j₁ _; rw [hMA, mul_zero]
    · rw [add_zero]
      have := nw_add_flipVec_le cA cB x a b (P' := ∅) (Q' := {i}) subset_rfl subset_rfl
        (fun j hj => absurd hj (notMem_empty j)) (fun i' hi' => by rwa [mem_singleton.1 hi'])
      simp only [card_singleton, card_empty, mul_zero, zero_add] at this
      omega

/-! ### Corollary 9 -/

/-- **Robustness of the hypergraph product, weighted form** (Leverrier–Tillich–Zémor,
Corollary 9, with Lemma 8 (ii) for the weighted weight). Under the hypotheses of
`exists_good_flip_of_nred`, if `x` has a representative modulo the stabilizers of weighted weight
below `cA WA` and below `cB WB`, it has one of Hamming weight at most `3 |σ_X(x)|`. -/
theorem robust_of_uniq23_w {WA WB cA cB : ℕ} (hA : UniqA23 H WA) (hB : UniqB23 H WB)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB) (x : Qb κ ι → F2)
    (hx : ∃ z ∈ stab H, nw cA cB (x + z) < cA * WA ∧ nw cA cB (x + z) < cB * WB) :
    ∃ z ∈ stab H, hammingNorm (x + z) ≤ 3 * hammingNorm (hgpHX H H *ᵥ x) := by
  induction hn : hammingNorm (hgpHX H H *ᵥ x) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨z₀, hz₀, hWA, hWB⟩ := hx
    -- a representative of least weighted weight
    obtain ⟨z₁, hz₁, hred, hle⟩ := exists_nred (H := H) cA cB (x + z₀)
    set y := x + z₀ + z₁ with hy
    have hz01 : z₀ + z₁ ∈ stab H := (stab H).add_mem hz₀ hz₁
    have hσy : hgpHX H H *ᵥ y = hgpHX H H *ᵥ x := by
      rw [hy, add_assoc, mulVec_add, hgpHX_mulVec_of_mem_stab hz01, add_zero]
    by_cases hy0 : y = 0
    · refine ⟨z₀ + z₁, hz01, ?_⟩
      rw [← add_assoc, ← hy, hy0]
      simp
    have hyA : hammingNorm (y ∘ Sum.inl) < WA := by
      have : cA * hammingNorm (y ∘ Sum.inl) ≤ nw cA cB y := by
        simp only [nw]; exact Nat.le_add_right _ _
      exact Nat.lt_of_mul_lt_mul_left ((this.trans hle).trans_lt hWA)
    have hyB : hammingNorm (y ∘ Sum.inr) < WB := by
      have : cB * hammingNorm (y ∘ Sum.inr) ≤ nw cA cB y := by
        simp only [nw]; exact Nat.le_add_left _ _
      exact Nat.lt_of_mul_lt_mul_left ((this.trans hle).trans_lt hWB)
    obtain ⟨a, b, P, Q, -, -, hpos, hd, z₂, hz₂, hw⟩ :=
      exists_good_flip_of_nred hA hB hdegA hdegB y hy0 hyA hyB hred
    set F := flipVec a b P Q
    set u := y + F + z₂ with hu
    have hσu : hgpHX H H *ᵥ u = hgpHX H H *ᵥ x + hgpHX H H *ᵥ F := by
      rw [hu, mulVec_add, mulVec_add, hgpHX_mulVec_of_mem_stab hz₂, add_zero, hσy]
    rw [hσy] at hd
    have hlt : hammingNorm (hgpHX H H *ᵥ u) < n := by
      rw [hσu, ← hn]
      have : (0 : ℤ) < #P + #Q := by exact_mod_cast hpos
      have : ((hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ F) : ℕ) : ℤ) <
          hammingNorm (hgpHX H H *ᵥ x) := by push_cast at hd; linarith
      exact_mod_cast this
    obtain ⟨z₃, hz₃, hu3⟩ := ih _ hlt u
      ⟨0, (stab H).zero_mem, by rw [add_zero]; exact (hw.trans hle).trans_lt hWA,
        by rw [add_zero]; exact (hw.trans hle).trans_lt hWB⟩ rfl
    refine ⟨z₀ + z₁ + z₂ + z₃, (stab H).add_mem ((stab H).add_mem hz01 hz₂) hz₃, ?_⟩
    have he : x + (z₀ + z₁ + z₂ + z₃) = u + z₃ + F := by
      rw [hu, hy]
      have h2 : F + F = 0 := funext fun q => F2.add_self _
      calc x + (z₀ + z₁ + z₂ + z₃) = x + z₀ + z₁ + z₂ + z₃ + (F + F) := by rw [h2]; abel
        _ = x + z₀ + z₁ + F + z₂ + z₃ + F := by abel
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

/-- **Robustness of the hypergraph product** (Leverrier–Tillich–Zémor, Corollary 9, with Lemma 8
(ii) for the weighted weight). Let every bit of `H` have degree `cA > 0` and every check degree
`cB`, and let the bits have unique-neighbour expansion with ratio `2/3` below `WA` and the
checks below `WB`. If `max(cA, cB) m ≤ cA WA` and `max(cA, cB) m ≤ cB WB`, every `x` with a
representative modulo the stabilizers of weight less than `m` has one of weight at most
`3 |σ_X(x)|`: `w_R(x) < m` implies `|σ_X(x)| ≥ w_R(x) / 3`. -/
theorem robust_of_uniq23_ham {WA WB cA cB m : ℕ} (hA : UniqA23 H WA) (hB : UniqB23 H WB)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA)
    (hmA : max cA cB * m ≤ cA * WA) (hmB : max cA cB * m ≤ cB * WB) (x : Qb κ ι → F2)
    (hx : ∃ z ∈ stab H, hammingNorm (x + z) < m) :
    ∃ z ∈ stab H, hammingNorm (x + z) ≤ 3 * hammingNorm (hgpHX H H *ᵥ x) := by
  obtain ⟨z, hz, hm⟩ := hx
  have hle : nw cA cB (x + z) ≤ max cA cB * hammingNorm (x + z) := by
    rw [hammingNorm_eq_parts (x + z), mul_add, nw]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hlt : nw cA cB (x + z) < max cA cB * m :=
    hle.trans_lt (Nat.mul_lt_mul_of_pos_left hm (lt_max_of_lt_left hcA))
  exact robust_of_uniq23_w hA hB hdegA hdegB x ⟨z, hz, hlt.trans_le hmA, hlt.trans_le hmB⟩

/-- **Robustness from expansion** (Leverrier–Tillich–Zémor, Corollary 9). Let every bit of `H`
have degree `cA > 0` and every check degree `cB > 0`, let the bits be `(γ, δ)`-expanding below
`WA` and the checks below `WB` with `δ < 1/6`, and let `max(cA, cB) m ≤ cA WA` and
`max(cA, cB) m ≤ cB WB`. Then every `x` of reduced weight `w_R(x) < m` has
`|σ_X(x)| ≥ w_R(x) / 3`. For a biregular `H` with `n_A` bits and `n_B` checks,
`n_A cA = n_B cB`, and `WA = γ n_A`, `WB = γ n_B` (up to rounding), the radius
`m = γ min(n_A, n_B)` satisfies both conditions: this is the radius of the paper. With
`WA = γ_A n_A`, `WB = γ_B n_B` and `n_B ≤ n_A`, the conditions allow `m = min(γ_A, γ_B) n_B`,
the paper's radius when `γ_B ≤ γ_A` and `γ_A n_B` when `γ_A < γ_B`. -/
theorem robust_of_expansion_w {WA WB cA cB m : ℕ} {δA δB : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a)
    = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcB : 0 < cB) (hδA : δA < 1 / 6)
    (hδB : δB < 1 / 6)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < WA →
      (1 - δA) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < WB →
      (1 - δB) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    (hmA : max cA cB * m ≤ cA * WA) (hmB : max cA cB * m ≤ cB * WB) (x : Qb κ ι → F2)
    (hx : ∃ z ∈ stab H, hammingNorm (x + z) < m) :
    ∃ z ∈ stab H, hammingNorm (x + z) ≤ 3 * hammingNorm (hgpHX H H *ᵥ x) :=
  robust_of_uniq23_ham (uniqA23_of_expansion hdegA hcA hδA hexpA)
    (uniqB23_of_uniqA23_transpose (uniqA23_of_expansion (H := Hᵀ) hdegB hcB hδB hexpB))
    hdegA hdegB hcA hmA hmB x hx

/-- **Robustness with equal degrees** (Leverrier–Tillich–Zémor, Corollary 9, `Δ_A = Δ_B`). If
every bit and every check of `H` have degree `c > 0` and both have unique-neighbour expansion with
ratio `2/3` below `W`, then `w_R(x) < W` implies `|σ_X(x)| ≥ w_R(x) / 3`. -/
theorem robust_of_uniq23 {W c : ℕ} (hA : UniqA23 H W) (hB : UniqB23 H W)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = c) (hdegB : ∀ b, #(rn H b) = c) (hc : 0 < c) (x : Qb κ ι
        → F2)
    (hx : ∃ z ∈ stab H, hammingNorm (x + z) < W) :
    ∃ z ∈ stab H, hammingNorm (x + z) ≤ 3 * hammingNorm (hgpHX H H *ᵥ x) :=
  robust_of_uniq23_ham hA hB hdegA hdegB hc (by rw [max_self]) (by rw [max_self]) x hx

/-- **Robustness from expansion with equal degrees** (Leverrier–Tillich–Zémor, Corollary 9,
`Δ_A = Δ_B`). Let every bit and every check of `H` have degree `c > 0`, and let the bits and the
checks be `(γ, δ)`-expanding below `W` with `δ < 1/6`. Then every `x` of reduced weight
`w_R(x) < W` has `|σ_X(x)| ≥ w_R(x) / 3`. -/
theorem robust_of_expansion {W c : ℕ} {δ : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = c)
    (hdegB : ∀ b, #(rn H b) = c) (hc : 0 < c) (hδ : δ < 1 / 6)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * c * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * c * #T ≤ #(FlipDecoder.nbhd Hᵀ T)) (x : Qb κ ι → F2)
    (hx : ∃ z ∈ stab H, hammingNorm (x + z) < W) :
    ∃ z ∈ stab H, hammingNorm (x + z) ≤ 3 * hammingNorm (hgpHX H H *ᵥ x) :=
  robust_of_expansion_w hdegA hdegB hc hc hδ hδ hexpA hexpB (by rw [max_self])
    (by rw [max_self]) x hx

end HGPSSF
