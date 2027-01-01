/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.GallagerSSF

/-!
# Small-set-flip decoding of the hypergraph product with the constant `δ < 1/6`

This file proves Theorem 2 of Leverrier–Tillich–Zémor (*Quantum expander codes*,
arXiv:1504.00822) for `X`-errors with the paper's expansion constant `δ < 1/6` and the paper's
flip ratio `1/3`. `HGPSmallSetFlip` proves the same decoding statement with ratio `1` under the
stronger hypothesis that more than three quarters of the checks of some bit are unique neighbours.

The argument follows the paper.
* `UniqA23`, `UniqB23`: some bit (check) of every small set has more than two thirds of its
  neighbours unique. They follow from `(γ, δ)`-expansion with `δ < 1/6` (`uniqA23_of_expansion`,
  LTZ, Lemma 7).
* `ltz_local_arith`: the case analysis of the proof of LTZ, Lemma 8 (i), as an inequality between
  integers. Of the flips `x`, `x̄` and `x ∪ χ` inside the critical generator, one lowers the
  syndrome weight by at least a third of its weight.
* `exists_good_flip23`: LTZ, Lemma 8 (i). Part (ii) of Lemma 8, `w_R(e + e₁) ≤ w_R(e)`, is not
  proved; the paper's argument for it has a gap when the two degrees differ
  (`docs/paper-gaps/ltz15_lemma8_unequal_degrees.tex`), and the decoding theorem does not use it.
  `FTQCLean.Stabilizer.ProductCodes.HGP.SmallSetFlipRobust` proves it for a weighted reduced weight,
  and with it Corollary 9.
* `decodes_of_expansion`: LTZ, Theorem 2, for `X`-errors.
* `decodesZ_of_expansion`: LTZ, Theorem 2, for `Z`-errors (by the `hgpSwapEquiv` symmetry).

## Not formalized

* The running time of the decoder.
* Lemma 8 (ii) with the Hamming weight, for unequal degrees.
-/

open Finset Matrix

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### The arithmetic of LTZ, Lemma 8 -/

/-- **The case analysis of LTZ, Lemma 8 (i).** On the critical generator `(a, b)`, the qubits in
`Γ(b)` split into `x_a`, `χ_a`, `x̄_a` of sizes `X, Z, X̄` and those in `Γ(a)` into `x_b`, `χ_b`,
`x̄_b` of sizes `Y, T, Ȳ`, with `3 Z < Δ_B` and `3 T < Δ_A`. The worst-case drops of the flips
`x = x_a ∪ x_b` and `x̄ = x̄_a ∪ x̄_b` are `∂ = X Ȳ + X̄ Y - X T - Y Z` and
`∂̄ = X Ȳ + X̄ Y - X̄ T - Ȳ Z`; the flip `x ∪ χ` has the drop of `x̄`. If `x` is reduced,
`2 (X + Y) ≤ Δ_A + Δ_B`, then one of the three flips has drop at least a third of its weight. -/
theorem ltz_local_arith {nA nB X Y Z T Xb Yb : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hT : 0 ≤ T) (hXb : 0 ≤ Xb) (hYb : 0 ≤ Yb) (hnB : X + Z + Xb = nB) (hnA : Y + T + Yb = nA)
    (hZ3 : 3 * Z + 1 ≤ nB) (hT3 : 3 * T + 1 ≤ nA) (hred : 2 * (X + Y) ≤ nA + nB) :
    X + Y ≤ 3 * (X * Yb + Xb * Y - X * T - Y * Z) ∨
      (1 ≤ Xb + Yb ∧ Xb + Yb ≤ 3 * (X * Yb + Xb * Y - Xb * T - Yb * Z)) ∨
      nA + nB - Xb - Yb ≤ 3 * (X * Yb + Xb * Y - Xb * T - Yb * Z) := by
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
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h1 hYb, mul_le_mul_of_nonneg_left h2 hXb]
  -- the mixed case: the two drops add up to more than `(Δ_A + Δ_B) / 3`
  have hmix : (X + Xb) * (Y + Yb) ≤ 2 * (X * Yb + Xb * Y) := by
    rcases not_and_or.1 hA with h | h <;> rcases not_and_or.1 hB with h' | h' <;>
      · push Not at h h'; nlinarith
  have hsum : nA + nB + 1 ≤
      3 * ((X * Yb + Xb * Y - X * T - Y * Z) + (X * Yb + Xb * Y - Xb * T - Yb * Z)) := by
    have hp : 1 ≤ nA - 3 * T := by linarith
    have hq : 1 ≤ nB - 3 * Z := by linarith
    have hnA0 : 0 ≤ nA := by linarith
    have hnB0 : 0 ≤ nB := by linarith
    nlinarith [mul_le_mul hp hq zero_le_one (by linarith), mul_le_mul_of_nonneg_left hp hnB0,
      mul_le_mul_of_nonneg_left hq hnA0]
  have hXb1 : 1 ≤ Xb + Yb := by
    by_contra h
    have : Xb = 0 := by linarith
    have : Yb = 0 := by linarith
    rcases not_and_or.1 hA with h1 | h1 <;> push Not at h1 <;> linarith
  by_cases hd : X * Yb + Xb * Y - Xb * T - Yb * Z ≤ X * Yb + Xb * Y - X * T - Y * Z
  · left; linarith
  · right
    by_cases hh : 2 * (Xb + Yb) ≤ nA + nB
    · left; exact ⟨hXb1, by linarith⟩
    · right; linarith

/-- **Local correction to LTZ, Lemma 8 (misprint 1)**: the printed bounds `3 Z ≤ 3 Δ_B - 1` and
`3 T ≤ 3 Δ_A - 1` (Leverrier–Tillich–Zémor, arXiv:1504.00822, proof of Lemma 8) do not imply the
local drop inequality of `ltz_local_arith` (`3 Z ≤ Δ_B - 1` and `3 T ≤ Δ_A - 1` are needed).
Counterexample: `nA = nB = 3` and `X = Y = Z = T = Xb = Yb = 1`, where every flip has drop `0`. -/
theorem ltz_lemma8_printed_bound_insufficient :
    ∃ nA nB X Y Z T Xb Yb : ℤ,
      0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ T ∧ 0 ≤ Xb ∧ 0 ≤ Yb ∧
      X + Z + Xb = nB ∧ Y + T + Yb = nA ∧
      3 * Z ≤ 3 * nB - 1 ∧ 3 * T ≤ 3 * nA - 1 ∧ 2 * (X + Y) ≤ nA + nB ∧
      ¬ (X + Y ≤ 3 * (X * Yb + Xb * Y - X * T - Y * Z) ∨
        (1 ≤ Xb + Yb ∧ Xb + Yb ≤ 3 * (X * Yb + Xb * Y - Xb * T - Yb * Z)) ∨
        nA + nB - Xb - Yb ≤ 3 * (X * Yb + Xb * Y - Xb * T - Yb * Z)) :=
  ⟨3, 3, 1, 1, 1, 1, 1, 1, by omega⟩

/-- **Local counterexample to the printed reduced-weight argument of LTZ Lemma 8 (ii) when
`Δ_A ≠ Δ_B`** (Leverrier–Tillich–Zémor, arXiv:1504.00822, Appendix B, case 4;
`docs/paper-gaps/ltz15_lemma8_unequal_degrees.tex`).

With `Δ_A = 7`, `Δ_B = 73`, `X = 20`, `Z = 24`, `X̄ = 29`, `Y = 5`, `T = 2`, `Ȳ = 0`, all local
hypotheses of LTZ Lemma 8 hold (`X + Z + X̄ = Δ_B`, `Y + T + Ȳ = Δ_A`, `3 Z < Δ_B`, `3 T < Δ_A`,
reducedness `2 (X + Y) ≤ Δ_A + Δ_B`), yet none of the three candidate flips of Appendix B
simultaneously certifies both (i) syndrome drop `≥ |e₁| / 3` and (ii) worst-case reduced-weight
non-increase `w_R(e + e₁) ≤ |e|`:
* flipping `x = x_a ∪ x_b` has worst-case drop `∂ = -15 < (X + Y) / 3` (fails (i));
* flipping `x̄ = x̄_a ∪ x̄_b` or `x ∪ χ` has both worst-case representative weight changes strictly
  positive (`X̄ + Ȳ = 29 > 0` and `-(X + Y) + (Z + T) = 1 > 0`, failing (ii)). -/
theorem ltz_lemma8_unequal_degrees_counterexample :
    ∃ nA nB X Y Z T Xb Yb : ℤ,
      0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ T ∧ 0 ≤ Xb ∧ 0 ≤ Yb ∧
      X + Z + Xb = nB ∧ Y + T + Yb = nA ∧
      3 * Z + 1 ≤ nB ∧ 3 * T + 1 ≤ nA ∧
      2 * (X + Y) ≤ nA + nB ∧
      3 * (X * Yb + Xb * Y - X * T - Y * Z) < X + Y ∧
      0 < Xb + Yb ∧
      0 < -(X + Y) + (Z + T) :=
  ⟨7, 73, 20, 5, 24, 2, 29, 0, by omega⟩

/-- **Local correction to LTZ, Lemma 8 (misprint 2, corrected identity)**: the formal equality in
case 4 of the proof of Lemma 8 of Leverrier–Tillich–Zémor (arXiv:1504.00822) is
`(1 - z)(1 - t) - t(1 - z) - z(1 - t) = 3(2/3 - z)(2/3 - t) - 1/3`. -/
theorem ltz_lemma8_case4_identity (z t : ℝ) :
    (1 - z) * (1 - t) - t * (1 - z) - z * (1 - t) = 3 * (2 / 3 - z) * (2 / 3 - t) - 1 / 3 := by
  ring

/-- **Local correction to LTZ, Lemma 8 (misprint 2, refutation of printed form)**: the printed
left-hand side with `t(1 - t)` and `z(1 - z)` does not equal `3(2/3 - z)(2/3 - t) - 1/3`
(counterexample at `z = 1/3`, `t = 0`). -/
theorem ltz_lemma8_case4_printed_false :
    ¬ ∀ z t : ℝ,
      (1 - z) * (1 - t) - t * (1 - t) - z * (1 - z) =
        3 * (2 / 3 - z) * (2 / 3 - t) - 1 / 3 := by
  intro h
  have h1 := h (1 / 3) 0
  norm_num at h1

/-! ### Two thirds of unique neighbours -/

variable (H) in
/-- **Unique-neighbour expansion of the bits with ratio `2/3`** below `W`: every nonempty set `S`
of fewer than `W` bits has a bit `a` more than two thirds of whose checks see no other bit of
`S`. -/
def UniqA23 (W : ℕ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, 2 * #(FlipDecoder.nbr H a) + 1 ≤ 3 * #(uA H S a)

variable (H) in
/-- **Unique-neighbour expansion of the checks with ratio `2/3`** below `W`: every nonempty set
`T` of fewer than `W` checks has a check `b` more than two thirds of whose bits see no other check
of `T`. -/
def UniqB23 (W : ℕ) : Prop :=
  ∀ T : Finset κ, T.Nonempty → #T < W → ∃ b ∈ T, 2 * #(rn H b) + 1 ≤ 3 * #(uB H T b)

omit [Fintype ι] in
theorem UniqA.uniqA23 {W : ℕ} (hA : UniqA H W) : UniqA23 H W := fun S hS hW => by
  obtain ⟨a, ha, h⟩ := hA S hS hW
  exact ⟨a, ha, by omega⟩

omit [Fintype κ] in
theorem UniqB.uniqB23 {W : ℕ} (hB : UniqB H W) : UniqB23 H W := fun T hT hW => by
  obtain ⟨b, hb, h⟩ := hB T hT hW
  exact ⟨b, hb, by omega⟩

omit [Fintype κ] in
theorem uniqB23_of_uniqA23_transpose {W : ℕ} (h : UniqA23 Hᵀ W) : UniqB23 H W := h

omit [Fintype ι] in
theorem UniqA23.exists_check {W : ℕ} (hA : UniqA23 H W) (hW : 1 < W) (j : ι) :
    ∃ b, H b j ≠ 0 := by
  obtain ⟨a, ha, hc⟩ := hA {j} (singleton_nonempty j) (by simpa using hW)
  rw [mem_singleton] at ha; subst ha
  have := card_le_card (uA_subset (H := H) {a} a)
  obtain ⟨b, hb⟩ : (FlipDecoder.nbr H a).Nonempty := by rw [← card_pos]; omega
  exact ⟨b, by simpa [FlipDecoder.nbr] using hb⟩

omit [Fintype κ] in
theorem UniqB23.exists_bit {W : ℕ} (hB : UniqB23 H W) (hW : 1 < W) (i : κ) :
    ∃ a, H i a ≠ 0 := by
  obtain ⟨b, hb, hc⟩ := hB {i} (singleton_nonempty i) (by simpa using hW)
  rw [mem_singleton] at hb; subst hb
  have := card_le_card (uB_subset (H := H) {b} b)
  obtain ⟨a, ha⟩ : (rn H b).Nonempty := by rw [← card_pos]; omega
  exact ⟨a, by simpa [rn] using ha⟩

omit [Fintype ι] in
theorem UniqA23.exists_uniq {W : ℕ} (hA : UniqA23 H W) :
    ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, (uA H S a).Nonempty := by
  intro S hS hW
  obtain ⟨a, ha, hc⟩ := hA S hS hW
  exact ⟨a, ha, by rw [← card_pos]; omega⟩

omit [Fintype κ] in
theorem UniqB23.exists_uniq {W : ℕ} (hB : UniqB23 H W) :
    ∀ T : Finset κ, T.Nonempty → #T < W → ∃ b ∈ T, (uB H T b).Nonempty := by
  intro T hT hW
  obtain ⟨b, hb, hc⟩ := hB T hT hW
  exact ⟨b, hb, by rw [← card_pos]; omega⟩

omit [Fintype ι] in
/-- **A critical bit from expansion** (Leverrier–Tillich–Zémor, Lemma 7, one side). If every bit
has degree `c > 0`, `δ < 1/6`, and every nonempty set `S` of fewer than `W` bits has at least
`(1 - δ) c |S|` checks, then some bit of every such `S` has more than `2c/3` unique neighbours:
at most `2 δ c < c/3` of its checks see another bit of `S`. -/
theorem uniqA23_of_expansion {c W : ℕ} {δ : ℝ} (hdeg : ∀ a, #(FlipDecoder.nbr H a) = c) (hc : 0 < c)
    (hδ : δ < 1 / 6)
    (hexp : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * c * #S ≤ #(FlipDecoder.nbhd H S)) :
    UniqA23 H W := by
  intro S hS hW
  by_contra h
  push Not at h
  have hle : ∀ a ∈ S, 3 * #(uA H S a) ≤ 2 * c := by
    intro a ha
    have := h a ha
    rw [hdeg a] at this
    omega
  have h3 : ∑ a ∈ S, 3 * #(uA H S a) ≤ ∑ _a ∈ S, 2 * c := sum_le_sum hle
  rw [← mul_sum, sum_const, smul_eq_mul] at h3
  have hU : 3 * #(FlipDecoder.uniq H S) ≤ #S * (2 * c) :=
    (Nat.mul_le_mul_left 3 ((card_le_card (uniq_subset_biUnion S)).trans
      card_biUnion_le)).trans h3
  have h2 := FlipDecoder.two_mul_card_nbhd_le (H := H) S
  have hsum : ∑ q ∈ S, #(FlipDecoder.nbr H q) = #S * c := by
    rw [sum_congr rfl fun q _ => hdeg q, sum_const, smul_eq_mul]
  rw [hsum] at h2
  have he := hexp S hS hW
  have hU' : (3 : ℝ) * #(FlipDecoder.uniq H S) ≤ #S * (2 * c) := by exact_mod_cast hU
  have h2' : (2 : ℝ) * #(FlipDecoder.nbhd H S) ≤ #(FlipDecoder.uniq H S) + #S * c := by
    exact_mod_cast h2
  have hpos : (0 : ℝ) < c * #S := by
    have : 0 < #S := card_pos.2 hS
    positivity
  nlinarith [mul_pos (sub_pos.2 hδ) hpos]

/-! ### Good flips with ratio `1/3` -/

/-- Flipping the complement of `(P, Q)` in the generator `(a, b)` changes the syndrome as
flipping `(P, Q)`: the two differ by the generator. -/
theorem hgpHX_mulVec_flipVec_compl {a : ι} {b : κ} {P : Finset ι} {Q : Finset κ}
    (hP : P ⊆ rn H b) (hQ : Q ⊆ FlipDecoder.nbr H a) :
    hgpHX H H *ᵥ flipVec a b (rn H b \ P) (FlipDecoder.nbr H a \ Q) = hgpHX H H *ᵥ flipVec a b P Q
        := by
  funext ⟨i, j⟩
  rw [hgpHX_mulVec_flipVec, hgpHX_mulVec_flipVec]
  have hP' : j ∈ P → H b j ≠ 0 := fun h => by simpa [rn] using hP h
  have hQ' : i ∈ Q → H i a ≠ 0 := fun h => by simpa [FlipDecoder.nbr] using hQ h
  by_cases h1 : H i a = 0 <;> by_cases h2 : H b j = 0 <;> by_cases h3 : j ∈ P <;>
    by_cases h4 : i ∈ Q <;> simp_all [rn, FlipDecoder.nbr, F2.add_self]

omit [Fintype κ] [Fintype ι] in
/-- The part on the grid `U_A × U_B` of a flip that changes the syndrome there by the syndrome
itself, when the syndrome is `[j ∈ P₀] + [i ∈ Q₀]`. -/
theorem sum_sgn_eq_of_eq (σ d : κ × ι → F2) {UA : Finset κ} {UB : Finset ι} {P₀ : Finset ι}
    {Q₀ : Finset κ} (hP₀ : P₀ ⊆ UB) (hQ₀ : Q₀ ⊆ UA)
    (hσ : ∀ i ∈ UA, ∀ j ∈ UB,
      σ (i, j) = (if j ∈ P₀ then 1 else 0) + (if i ∈ Q₀ then 1 else 0))
    (hd : ∀ i ∈ UA, ∀ j ∈ UB, d (i, j) = σ (i, j)) :
    ∑ k ∈ UA ×ˢ UB, sgn σ d k = (#Q₀ : ℤ) * (#UB - #P₀) + ((#UA : ℤ) - #Q₀) * #P₀ := by
  rw [Finset.sum_product]
  have hrow : ∀ i ∈ UA, ∑ j ∈ UB, sgn σ d (i, j) =
      if i ∈ Q₀ then ((#UB : ℤ) - #P₀) else (#P₀ : ℤ) := by
    intro i hi
    have e : ∀ j ∈ UB, sgn σ d (i, j) =
        if i ∈ Q₀ then (if j ∈ P₀ then (0 : ℤ) else 1) else (if j ∈ P₀ then 1 else 0) := by
      intro j hj
      rw [sgn, hd i hi j hj, hσ i hi j hj]
      by_cases hjP : j ∈ P₀ <;> by_cases hiQ : i ∈ Q₀ <;> simp [hjP, hiQ, F2.add_self]
    rw [sum_congr rfl e]
    split_ifs with hiQ
    · rw [sum_ite_mem_eq UB P₀ hP₀]; ring
    · rw [sum_ite_mem_eq UB P₀ hP₀]; ring
  rw [sum_congr rfl hrow, sum_ite_mem_eq UA Q₀ hQ₀]; ring

/-- **Good flips on the critical generator** (LTZ, Lemma 8 (i), local form). Let the grid
`U_A × U_B ⊆ Γ(a) × Γ(b)` of unique neighbours fill more than two thirds of each side, and let
the syndrome on it be `[j ∈ P₀] + [i ∈ Q₀]` with `(P₀, Q₀)` nonempty and at most half of the
generator. Then a flip inside the generator lowers the syndrome weight by at least a third of its
weight: `x = P₀ ∪ Q₀`, its complement `x̄` in the grid, or `x ∪ χ`, the complement of `x̄` in the
generator. -/
theorem exists_flip_local23 (σ : κ × ι → F2) {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b)
    (huA : 2 * #(FlipDecoder.nbr H a) + 1 ≤ 3 * #UA) (huB : 2 * #(rn H b) + 1 ≤ 3 * #UB)
    {P₀ : Finset ι} {Q₀ : Finset κ} (hP₀ : P₀ ⊆ UB) (hQ₀ : Q₀ ⊆ UA)
    (hσ : ∀ i ∈ UA, ∀ j ∈ UB,
      σ (i, j) = (if j ∈ P₀ then 1 else 0) + (if i ∈ Q₀ then 1 else 0))
    (hne : 0 < #P₀ + #Q₀) (hred : 2 * (#P₀ + #Q₀) ≤ #(FlipDecoder.nbr H a) + #(rn H b)) :
    ∃ P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤
        3 * ((hammingNorm σ : ℤ) - hammingNorm (σ + hgpHX H H *ᵥ flipVec a b P Q)) := by
  have hp := card_le_card hP₀
  have hq := card_le_card hQ₀
  have hcA := card_le_card hUA
  have hcB := card_le_card hUB
  have hPc : UB \ P₀ ⊆ UB := sdiff_subset
  have hQc : UA \ Q₀ ⊆ UA := sdiff_subset
  have hPcard : #(UB \ P₀) = #UB - #P₀ := card_sdiff_of_subset hP₀
  have hQcard : #(UA \ Q₀) = #UA - #Q₀ := card_sdiff_of_subset hQ₀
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
  have key := ltz_local_arith (nA := #(FlipDecoder.nbr H a)) (nB := #(rn H b)) (X := #P₀) (Y := #Q₀)
    (Z := #(rn H b) - #UB) (T := #(FlipDecoder.nbr H a) - #UA) (Xb := #UB - #P₀) (Yb := #UA - #Q₀)
    (by positivity) (by positivity) (by omega) (by omega) (by omega) (by omega) (by ring)
    (by ring) (by omega) (by omega) (by exact_mod_cast hred)
  rcases key with h | ⟨h0, h⟩ | h
  · refine ⟨P₀, Q₀, hP₀.trans hUB, hQ₀.trans hUA, hne, ?_⟩
    push_cast; linarith
  · refine ⟨UB \ P₀, UA \ Q₀, hPc.trans hUB, hQc.trans hUA, by omega, ?_⟩
    rw [hPcard, hQcard]
    push_cast [Nat.cast_sub hp, Nat.cast_sub hq] at hd2 ⊢
    linarith
  · refine ⟨rn H b \ (UB \ P₀), FlipDecoder.nbr H a \ (UA \ Q₀), sdiff_subset, sdiff_subset, ?_, ?_⟩
    · rw [card_sdiff_of_subset (hPc.trans hUB), card_sdiff_of_subset (hQc.trans hUA)]
      omega
    · rw [hgpHX_mulVec_flipVec_compl (hPc.trans hUB) (hQc.trans hUA),
        card_sdiff_of_subset (hPc.trans hUB), card_sdiff_of_subset (hQc.trans hUA),
        hPcard, hQcard]
      push_cast [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_sub hcA, Nat.cast_sub hcB,
        Nat.cast_sub (Nat.sub_le_of_le_add (by omega : #UB ≤ #(rn H b) + #P₀)),
        Nat.cast_sub (Nat.sub_le_of_le_add (by omega : #UA ≤ #(FlipDecoder.nbr H a) + #Q₀))]
        at hd2 h ⊢
      linarith

/-- A single flip `(a, j)` lowers the syndrome weight by at least a third of its weight when the
syndrome is `1` on more than two thirds of the column `Γ(a) × {j}`. -/
theorem single_A23 (σ : κ × ι → F2) {a : ι} {b : κ} {UA : Finset κ} (hUA : UA ⊆ FlipDecoder.nbr H a)
    (huA : 2 * #(FlipDecoder.nbr H a) + 1 ≤ 3 * #UA) {j : ι} (hjb : H b j ≠ 0)
    (hσ : ∀ i ∈ UA, σ (i, j) ≠ 0) :
    ((#({j} : Finset ι) + #(∅ : Finset κ) : ℕ) : ℤ) ≤
      3 * ((hammingNorm σ : ℤ) - hammingNorm (σ + hgpHX H H *ᵥ flipVec a b {j} ∅)) := by
  have hUB : ({j} : Finset ι) ⊆ rn H b := singleton_subset_iff.2 (by simpa [rn] using hjb)
  have hd := drop_flipVec_ge σ hUA hUB (P := {j}) (Q := ∅) subset_rfl (empty_subset _)
  rw [sum_sgn_single_A σ hUA hUB (mem_singleton_self j)] at hd
  have hin : ∑ i ∈ UA, (if σ (i, j) = 0 then (-1 : ℤ) else 1) = #UA := by
    rw [sum_congr rfl fun i hi => by rw [ite_eq_right_iff.2 fun h => absurd h (hσ i hi)]]
    simp
  rw [hin] at hd
  have hcA : (#UA : ℤ) ≤ #(FlipDecoder.nbr H a) := by exact_mod_cast card_le_card hUA
  have h3 : (2 * #(FlipDecoder.nbr H a) + 1 : ℤ) ≤ 3 * #UA := by exact_mod_cast huA
  have h0 : (0 : ℤ) ≤ #(FlipDecoder.nbr H a) := by positivity
  simp only [card_singleton, card_empty] at hd ⊢
  push_cast at hd ⊢
  linarith

/-- A single flip `(i, b)` lowers the syndrome weight by at least a third of its weight when the
syndrome is `1` on more than two thirds of the row `{i} × Γ(b)`. -/
theorem single_B23 (σ : κ × ι → F2) {a : ι} {b : κ} {UB : Finset ι} (hUB : UB ⊆ rn H b)
    (huB : 2 * #(rn H b) + 1 ≤ 3 * #UB) {i : κ} (hia : H i a ≠ 0)
    (hσ : ∀ j ∈ UB, σ (i, j) ≠ 0) :
    ((#(∅ : Finset ι) + #({i} : Finset κ) : ℕ) : ℤ) ≤
      3 * ((hammingNorm σ : ℤ) - hammingNorm (σ + hgpHX H H *ᵥ flipVec a b ∅ {i})) := by
  have hUA : ({i} : Finset κ) ⊆ FlipDecoder.nbr H a := singleton_subset_iff.2
      (by simpa [FlipDecoder.nbr] using hia)
  have hd := drop_flipVec_ge σ hUA hUB (P := ∅) (Q := {i}) (empty_subset _) subset_rfl
  rw [sum_sgn_single_B σ hUA hUB (mem_singleton_self i)] at hd
  have hin : ∑ j ∈ UB, (if σ (i, j) = 0 then (-1 : ℤ) else 1) = #UB := by
    rw [sum_congr rfl fun j hj => by rw [ite_eq_right_iff.2 fun h => absurd h (hσ j hj)]]
    simp
  rw [hin] at hd
  have hcB : (#UB : ℤ) ≤ #(rn H b) := by exact_mod_cast card_le_card hUB
  have h3 : (2 * #(rn H b) + 1 : ℤ) ≤ 3 * #UB := by exact_mod_cast huB
  have h0 : (0 : ℤ) ≤ #(rn H b) := by positivity
  simp only [card_singleton, card_empty] at hd ⊢
  push_cast at hd ⊢
  linarith

/-- **Good flips for a locally reduced error** (LTZ, Lemma 8 (i)). Let `x` have nonzero syndrome,
weight below `W`, and no `Z`-generator lowering its weight. Under unique-neighbour expansion with
ratio `2/3` of both the bits and the checks below `W`, some flip inside one generator lowers the
syndrome weight by at least a third of its own weight. -/
theorem exists_good_flip_of_reduced23 {W : ℕ} (hA : UniqA23 H W) (hB : UniqB23 H W)
    (x : Qb κ ι → F2) (hx : hgpHX H H *ᵥ x ≠ 0) (hW : hammingNorm x < W)
    (hred : ∀ g, hammingNorm x ≤ hammingNorm (x + hgpHZ H H g)) :
    ∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤ 3 * ((hammingNorm (hgpHX H H *ᵥ x) : ℤ) -
        hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ flipVec a b P Q)) := by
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
        by simp, single_A23 σ (uA_subset SA a) huA hb fun i hi => ?_⟩
      rw [hσdef, hgpHX_mulVec_apply, hrowA i hi j, Finset.sum_eq_zero, add_zero]
      · exact hj
      · intro i₂ _
        by_cases h : x (Sum.inr (i, i₂)) = 0
        · rw [h, mul_zero]
        · have := hE i hi i₂ h; rw [hE0] at this; exact absurd this (notMem_empty _)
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
      have hhalf : 2 * (#P₀ + #Q₀) ≤ #(FlipDecoder.nbr H a) + #(rn H b) := by
        have hw := weight_add_flipVec_ge x a b (P := rn H b) (Q := FlipDecoder.nbr H a)
          ((filter_subset _ _).trans (uB_subset E b)) ((filter_subset _ _).trans
            (uA_subset SA a)) (fun j hj => (mem_filter.1 hj).2) (fun i hi => (mem_filter.1 hi).2)
        have hr := hred (a, b)
        rw [hgpHZ_eq_flipVec] at hr
        have hr' : (hammingNorm x : ℤ) ≤ hammingNorm (x + flipVec a b (rn H b) (FlipDecoder.nbr H
            a)) := by
          exact_mod_cast hr
        have h1 : #P₀ ≤ #(rn H b) := card_le_card ((filter_subset _ _).trans (uB_subset E b))
        have h2 : #Q₀ ≤ #(FlipDecoder.nbr H a) := card_le_card ((filter_subset _ _).trans
            (uA_subset SA a))
        have : ((#P₀ + #Q₀ : ℕ) : ℤ) - ((#(rn H b) + #(FlipDecoder.nbr H a) : ℕ) - (#P₀ + #Q₀ : ℕ))
            ≤ 0 := by
          linarith
        push_cast [Nat.cast_sub (show #P₀ + #Q₀ ≤ #(rn H b) + #(FlipDecoder.nbr H a) by
            omega)] at this
        omega
      obtain ⟨P, Q, hP, hQ, hpos, hd⟩ := exists_flip_local23 σ (uA_subset SA a) (uB_subset E b)
        huA huB (filter_subset _ _) (filter_subset _ _) hσ hne hhalf
      exact ⟨a, b, P, Q, hP, hQ, hpos, hd⟩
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
    refine ⟨a, b, ∅, {i}, empty_subset _, singleton_subset_iff.2 (by simpa [FlipDecoder.nbr] using
        ha),
      by simp, single_B23 σ (uB_subset TB b) huB ha fun j hj => ?_⟩
    rw [hσdef, hgpHX_mulVec_apply, sum_col_eq x (hTB i) hj, Finset.sum_eq_zero, zero_add]
    · exact hi
    · intro j₁ _; rw [hMA, mul_zero]

/-- **Good flips exist** (Leverrier–Tillich–Zémor, Lemmas 7–8 (i), with the paper's ratio
`1/3`): under unique-neighbour expansion with ratio `2/3` of both the bits and the checks below
`W`, every vector `x` of weight below `W` with nonzero syndrome admits a flip inside one generator
which lowers the syndrome weight by at least a third of its own weight. -/
theorem exists_good_flip23 {W : ℕ} (hA : UniqA23 H W) (hB : UniqB23 H W)
    (x : Qb κ ι → F2) (hx : hgpHX H H *ᵥ x ≠ 0) (hW : hammingNorm x < W) :
    ∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤ 3 * ((hammingNorm (hgpHX H H *ᵥ x) : ℤ) -
        hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ flipVec a b P Q)) := by
  induction hn : hammingNorm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hred : ∃ g, hammingNorm (x + hgpHZ H H g) < hammingNorm x
    · obtain ⟨g, hg⟩ := hred
      have hs : hgpHX H H *ᵥ (x + hgpHZ H H g) = hgpHX H H *ᵥ x := by
        rw [mulVec_add, hgpHX_mulVec_hgpHZ, add_zero]
      have := ih _ (by omega) (x + hgpHZ H H g) (by rwa [hs]) (by omega) rfl
      rwa [hs] at this
    · push Not at hred
      exact exists_good_flip_of_reduced23 hA hB x hx hW hred

/-! ### The decoding theorem -/

/-- The hypotheses of the small-set-flip decoding theorem hold for `hgp H H` with ratio `β = 3`,
under unique-neighbour expansion with ratio `2/3` of `H` and `Hᵀ` below `W`, degrees at most `D`,
and an error of weight below `W / (1 + 3 D)`. -/
theorem hyp23 {W D : ℕ} (hA : UniqA23 H W) (hB : UniqB23 H W) (hcn : ∀ j, #(FlipDecoder.nbr H j)
    ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {e : Qb κ ι → F2} (he : (1 + 3 * D) * hammingNorm e < W) :
    SmallSetFlip.Hyp (hgpHX H H) (gen H) 3 D W e where
  key x hx hW := by
    obtain ⟨a, b, P, Q, hP, hQ, hpos, hd⟩ := exists_good_flip23 hA hB x hx hW
    refine ⟨flipVec a b P Q, small_flipVec H hP hQ hpos, by omega, ?_⟩
    rw [hammingNorm_flipVec, SmallSetFlip.drop]
    omega
  col := FlipDecoder.hammingNorm_mulVec_le (card_nbr_hgpHX_le hcn hrn)
  small := he

/-- **Small-set-flip decoding of the hypergraph product** under unique-neighbour expansion with
ratio `2/3`. Let `H` and `Hᵀ` have it below `W`, and all degrees at most `D`. Then for every
`X`-error `e` with `(1 + 3 D) |e| < W`, the decoder started from the syndrome of `e` stops, and
every stopped run corrects `e` up to a `Z`-stabilizer. -/
theorem decodes_of_uniq23 {W D : ℕ} (hA : UniqA23 H W) (hB : UniqB23 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) {e : Qb κ ι → F2}
    (he : (1 + 3 * D) * hammingNorm e < W) :
    (∃ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
        (hgpHX H H *ᵥ e, 0) s ∧ SmallSetFlip.Terminal (hgpHX H H) (gen H) s) ∧
      ∀ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
        (hgpHX H H *ᵥ e, 0) s → SmallSetFlip.Terminal (hgpHX H H) (gen H) s →
        e + s.2 ∈ LinearCode.ofGenerator (hgpHZ H H) := by
  have hdist := zDistGE_of_uniq hA.exists_uniq hB.exists_uniq
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  exact SmallSetFlip.decodes (hyp23 hA hB hcn hrn he) hdist

/-- **Small-set-flip decoding of the hypergraph product** (Leverrier–Tillich–Zémor, Theorem 2,
for `X`-errors). Let every bit of `H` have degree `Δ_A > 0` and every check degree `Δ_B > 0`. Let
every nonempty set `S` of fewer than `W` bits have at least `(1 - δ_A) Δ_A |S|` checks, and every
nonempty set `T` of fewer than `W` checks at least `(1 - δ_B) Δ_B |T|` bits, with
`δ_A, δ_B < 1/6`. Then for every `X`-error `e` with `(1 + 3 D) |e| < W`, where `D` bounds both
degrees, the small-set-flip decoder started from the syndrome of `e` stops, and every stopped run
corrects `e` up to a `Z`-stabilizer.

LTZ state the radius as `|e| < W / (3 (1 + Δ_B))` with `Δ_A ≤ Δ_B`; with `D = Δ_B` the radius
here is at least as large. Not proved here: `Z`-errors (the symmetric argument) and the running
time. -/
theorem decodes_of_expansion {W D cA cB : ℕ} {δA δB : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcB : 0 < cB) (hδA : δA < 1 / 6)
    (hδB : δB < 1 / 6)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δA) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δB) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    (hDA : cA ≤ D) (hDB : cB ≤ D) {e : Qb κ ι → F2} (he : (1 + 3 * D) * hammingNorm e < W) :
    (∃ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
        (hgpHX H H *ᵥ e, 0) s ∧ SmallSetFlip.Terminal (hgpHX H H) (gen H) s) ∧
      ∀ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
        (hgpHX H H *ᵥ e, 0) s → SmallSetFlip.Terminal (hgpHX H H) (gen H) s →
        e + s.2 ∈ LinearCode.ofGenerator (hgpHZ H H) :=
  decodes_of_uniq23 (uniqA23_of_expansion hdegA hcA hδA hexpA)
    (uniqB23_of_uniqA23_transpose (uniqA23_of_expansion (H := Hᵀ) hdegB hcB hδB hexpB))
    (fun j => (hdegA j).le.trans hDA) (fun i => (hdegB i).le.trans hDB) he

/-! ### `Z`-errors by the hypergraph-product symmetry -/

/-- The support of the `X`-generator `g` of `hgp H H`, used for `Z`-error flips. -/
def genX (H : Matrix κ ι F2) (g : κ × ι) : Finset (Qb κ ι) :=
  univ.filter (hgpHX H H g · ≠ 0)

/-- The `Z`-error syndrome of `hgp H H` is the `X`-error syndrome after `hgpSwapEquiv` and
swapping the check coordinates. -/
theorem hgpHZ_mulVec_eq_comp (H : Matrix κ ι F2) (x : Qb κ ι → F2) :
    hgpHZ H H *ᵥ x =
      (hgpHX H H *ᵥ (x ∘ (hgpSwapEquiv κ ι κ ι).symm)) ∘ Equiv.prodComm ι κ := by
  rw [hgpHZ_eq_submatrix_hgpHX H H]
  exact submatrix_mulVec_equiv _ _ (Equiv.prodComm ι κ) _

theorem hypZ23 {W D : ℕ} (hA : UniqA23 H W) (hB : UniqB23 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) {e : Qb κ ι → F2}
    (he : (1 + 3 * D) * hammingNorm e < W) :
    SmallSetFlip.Hyp (hgpHZ H H) (genX H) 3 D W e := by
  set σ := hgpSwapEquiv κ ι κ ι
  set τ := Equiv.prodComm ι κ
  have hX := hyp23 hA hB hcn hrn (e := e ∘ σ.symm) (by rwa [hammingNorm_comp_equiv])
  refine ⟨fun x hx0 hxW => ?_, fun x => ?_, he⟩
  · have hx0' : hgpHX H H *ᵥ (x ∘ σ.symm) ≠ 0 := by
      intro h0
      apply hx0
      rw [hgpHZ_mulVec_eq_comp, h0]
      rfl
    obtain ⟨f', hf', hlt', hle'⟩ := hX.key (x ∘ σ.symm) hx0' (by rwa [hammingNorm_comp_equiv])
    refine ⟨f' ∘ σ, ⟨fun h => hf'.1 (funext fun q => by simpa using congrFun h (σ.symm q)), ?_⟩,
      ?_, ?_⟩
    · obtain ⟨g, hg⟩ := hf'.2
      refine ⟨g.swap, fun q hq => ?_⟩
      simp only [genX, mem_filter, mem_univ, true_and]
      rw [hgpHX_eq_submatrix_hgpHZ H H, Matrix.submatrix_apply, Prod.swap_swap]
      exact (mem_filter.1 (hg (σ q) hq)).2
    · have hadd : (x + f' ∘ σ) ∘ σ.symm = x ∘ σ.symm + f' := by funext q; simp
      rw [← mulVec_add, hgpHZ_mulVec_eq_comp, hgpHZ_mulVec_eq_comp, hadd,
        hammingNorm_comp_equiv τ, hammingNorm_comp_equiv τ]
      simpa [mulVec_add] using hlt'
    · have hadd : (x + f' ∘ σ) ∘ σ.symm = x ∘ σ.symm + f' := by funext q; simp
      rw [SmallSetFlip.drop, ← mulVec_add, hgpHZ_mulVec_eq_comp, hgpHZ_mulVec_eq_comp, hadd,
        hammingNorm_comp_equiv σ, hammingNorm_comp_equiv τ, hammingNorm_comp_equiv τ]
      simpa [SmallSetFlip.drop, mulVec_add] using hle'
  · rw [hgpHZ_mulVec_eq_comp, hammingNorm_comp_equiv τ]
    simpa [hammingNorm_comp_equiv σ.symm] using hX.col (x ∘ σ.symm)

/-- **Small-set-flip decoding for `Z`-errors under two-thirds unique-neighbour expansion**
(Leverrier–Tillich–Zémor, Theorem 2, symmetric `Z`-error statement). Every `Z`-error `e` with
`(1 + 3 D) |e| < W` is decoded by the small-set-flip decoder with `X`-generator flips up to an
`X`-stabilizer. -/
theorem decodesZ_of_uniq23 {W D : ℕ} (hA : UniqA23 H W) (hB : UniqB23 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) {e : Qb κ ι → F2}
    (he : (1 + 3 * D) * hammingNorm e < W) :
    (∃ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHZ H H) (genX H))
        (hgpHZ H H *ᵥ e, 0) s ∧ SmallSetFlip.Terminal (hgpHZ H H) (genX H) s) ∧
      ∀ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHZ H H) (genX H))
        (hgpHZ H H *ᵥ e, 0) s → SmallSetFlip.Terminal (hgpHZ H H) (genX H) s →
        e + s.2 ∈ LinearCode.ofGenerator (hgpHX H H) := by
  have hdist : (CSSCode.hgp H H).XDistGE W :=
    (CSSCode.zDistGE_hgp_iff H H W).1 (zDistGE_of_uniq hA.exists_uniq hB.exists_uniq)
  simp only [CSSCode.hgp, CSSCode.xDistGE_ofCheck_iff] at hdist
  exact SmallSetFlip.decodes (hypZ23 hA hB hcn hrn he) hdist

/-- **Small-set-flip decoding of the hypergraph product for `Z`-errors**
(Leverrier–Tillich–Zémor, Theorem 2, symmetric `Z`-error statement). Under the same expansion
hypotheses `δ_A, δ_B < 1/6` as `decodes_of_expansion`, every `Z`-error `e` with
`(1 + 3 D) |e| < W` is corrected by the small-set-flip decoder on `hgpHZ H H` with `X`-generator
flips up to an `X`-stabilizer. -/
theorem decodesZ_of_expansion {W D cA cB : ℕ} {δA δB : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcB : 0 < cB) (hδA : δA < 1 / 6)
    (hδB : δB < 1 / 6)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δA) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δB) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    (hDA : cA ≤ D) (hDB : cB ≤ D) {e : Qb κ ι → F2} (he : (1 + 3 * D) * hammingNorm e < W) :
    (∃ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHZ H H) (genX H))
        (hgpHZ H H *ᵥ e, 0) s ∧ SmallSetFlip.Terminal (hgpHZ H H) (genX H) s) ∧
      ∀ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHZ H H) (genX H))
        (hgpHZ H H *ᵥ e, 0) s → SmallSetFlip.Terminal (hgpHZ H H) (genX H) s →
        e + s.2 ∈ LinearCode.ofGenerator (hgpHX H H) :=
  decodesZ_of_uniq23 (uniqA23_of_expansion hdegA hcA hδA hexpA)
    (uniqB23_of_uniqA23_transpose (uniqA23_of_expansion (H := Hᵀ) hdegB hcB hδB hexpB))
    (fun j => (hdegA j).le.trans hDA) (fun i => (hdegB i).le.trans hDB) he

end HGPSSF
