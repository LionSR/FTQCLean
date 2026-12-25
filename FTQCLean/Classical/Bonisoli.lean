/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Lloyd

/-!
# Equidistant binary linear codes (Bonisoli's theorem)

**Theorem** (Bonisoli 1984, binary case). Let `G` be a binary `k × n` matrix such that every
nonzero combination `u G` of its rows has the same weight `w`. Then every nonzero vector of
`𝔽₂^k` occurs as a column of `G` exactly `w / 2^{k-1}` times
(`LinearCode.Bonisoli.two_pow_mul_card_col_eq`). So `G` is, up to zero columns and the order of
the columns, a repeated simplex code.

Consequently a `k`-dimensional binary linear code all of whose nonzero words have weight `w` has
`2^{k-1} ∣ w` and length at least `(2^k - 1) w / 2^{k-1}`
(`LinearCode.Bonisoli.two_pow_dvd_of_constantWeight`,
`LinearCode.Bonisoli.le_card_of_constantWeight`); the simplex code attains the bound.

## Proof

With `f(y)` the number of columns equal to `y`, `wt(u G) = Σ_y f(y) [u · y = 1]`. Multiply by
`(-1)^{u · y}` and sum over all `u`: the character sums give `-2^{k-1} f(y)` for `y ≠ 0`, while
the hypothesis gives `w (Σ_u (-1)^{u · y} - 1) = -w`.

## References

* A. Bonisoli, *Every equidistant linear code is a sequence of dual Hamming codes*,
  Ars Combin. 18 (1984).
-/

open Finset Module Matrix

namespace LinearCode.Bonisoli

open Lloyd

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The weight of a binary word as a sum of signs. -/
theorem hammingNorm_eq_sum_sgn (v : ι → ZMod 2) :
    (hammingNorm v : ℂ) = ∑ i, (1 - sgn (v i)) / 2 := by
  classical
  simp only [hammingNorm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (v i) with h | h <;> rw [h] <;> norm_num

omit [Fintype ι] in
/-- `(u G)_i = u · (column i of G)`. -/
theorem vecMul_apply_eq (G : Matrix κ ι (ZMod 2)) (u : κ → ZMod 2) (i : ι) :
    (u ᵥ* G) i = u ⬝ᵥ G.col i := rfl

/-- **Bonisoli's theorem (binary case).** If all nonzero combinations of the rows of `G` have
weight `w`, every nonzero vector is a column of `G` exactly `w / 2^{k-1}` times. -/
theorem two_pow_mul_card_col_eq (G : Matrix κ ι (ZMod 2)) {w : ℕ}
    (hw : ∀ u : κ → ZMod 2, u ≠ 0 → hammingNorm (u ᵥ* G) = w) {y : κ → ZMod 2} (hy : y ≠ 0) :
    2 ^ (Fintype.card κ - 1) * #(univ.filter fun i => G.col i = y) = w := by
  classical
  have hk : 1 ≤ Fintype.card κ := by
    rw [Nat.one_le_iff_ne_zero, Ne, Fintype.card_eq_zero_iff, not_isEmpty_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    exact hy (Subsingleton.elim _ _)
  -- the weighted sum of the weights, computed from the columns
  have hcols : ∑ u : κ → ZMod 2, sgn (u ⬝ᵥ y) * (hammingNorm (u ᵥ* G) : ℂ) =
      -(2 ^ (Fintype.card κ - 1) * #(univ.filter fun i => G.col i = y) : ℂ) := by
    simp_rw [hammingNorm_eq_sum_sgn, vecMul_apply_eq, mul_sum]
    rw [sum_comm]
    have hterm : ∀ i, ∑ u : κ → ZMod 2, sgn (u ⬝ᵥ y) * ((1 - sgn (u ⬝ᵥ G.col i)) / 2) =
        -(2 ^ (Fintype.card κ - 1) : ℂ) * if G.col i = y then 1 else 0 := by
      intro i
      have h1 : ∀ u : κ → ZMod 2, sgn (u ⬝ᵥ y) * ((1 - sgn (u ⬝ᵥ G.col i)) / 2) =
          (sgn (u ⬝ᵥ y) - sgn (u ⬝ᵥ (y + G.col i))) / 2 := by
        intro u
        rw [dotProduct_add, sgn_add]
        ring
      rw [sum_congr rfl fun u _ => h1 u, ← sum_div, sum_sub_distrib, sum_sgn_univ, sum_sgn_univ]
      simp only [hy, ↓reduceIte]
      have hiff : y + G.col i = 0 ↔ G.col i = y := by
        constructor
        · intro h
          have := congrArg (· + y) h
          rw [add_comm y, add_assoc, ZModModule.add_self, add_zero, zero_add] at this
          exact this
        · intro h
          rw [h, ZModModule.add_self]
      by_cases hc : G.col i = y
      · simp only [hiff.2 hc, ↓reduceIte]
        simp only [hc, ↓reduceIte]
        have : (2 : ℂ) ^ Fintype.card κ = 2 * 2 ^ (Fintype.card κ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        rw [this]
        ring
      · have : ¬ y + G.col i = 0 := fun h => hc (hiff.1 h)
        simp only [this, hc, ↓reduceIte]
        ring
    rw [sum_congr rfl fun i _ => hterm i, ← mul_sum, sum_boole]
    ring
  -- the same sum from the hypothesis
  have hhyp : ∑ u : κ → ZMod 2, sgn (u ⬝ᵥ y) * (hammingNorm (u ᵥ* G) : ℂ) = -(w : ℂ) := by
    have : ∀ u : κ → ZMod 2, sgn (u ⬝ᵥ y) * (hammingNorm (u ᵥ* G) : ℂ) =
        sgn (u ⬝ᵥ y) * w - if u = 0 then (w : ℂ) else 0 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp
      · simp only [hw u hu, hu, ↓reduceIte, sub_zero]
    rw [sum_congr rfl fun u _ => this u, sum_sub_distrib, ← sum_mul,
      sum_ite_eq' univ (0 : κ → ZMod 2)]
    simp only [mem_univ, ↓reduceIte]
    have := sum_sgn_univ (ι := κ) y
    simp_rw [dotProduct_comm _ y] at this ⊢
    rw [this]
    simp only [hy, ↓reduceIte]
    ring
  have := hcols.symm.trans hhyp
  have : ((2 ^ (Fintype.card κ - 1) * #(univ.filter fun i => G.col i = y) : ℕ) : ℂ) = w := by
    push_cast
    linear_combination -this
  exact_mod_cast this

/-- The number of nonzero columns of an equidistant matrix. -/
theorem card_nonzero_cols (G : Matrix κ ι (ZMod 2)) {w : ℕ}
    (hw : ∀ u : κ → ZMod 2, u ≠ 0 → hammingNorm (u ᵥ* G) = w) :
    2 ^ (Fintype.card κ - 1) * #(univ.filter fun i => G.col i ≠ 0) =
      (2 ^ Fintype.card κ - 1) * w := by
  classical
  rw [card_eq_sum_card_fiberwise (f := G.col) (t := univ.filter fun y : κ → ZMod 2 => y ≠ 0)
    (fun i hi => by simpa using hi), mul_sum]
  have : ∀ y ∈ univ.filter fun y : κ → ZMod 2 => y ≠ 0,
      2 ^ (Fintype.card κ - 1) * #((univ.filter fun i => G.col i ≠ 0).filter fun i => G.col i = y)
        = w := by
    intro y hy
    rw [mem_filter] at hy
    rw [← two_pow_mul_card_col_eq G hw hy.2, filter_filter]
    congr 2
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hy.2, h⟩
  rw [sum_congr rfl this, sum_const, smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fun, ZMod.card]

omit [Fintype ι] in
/-- A generator matrix of a code from a basis. -/
theorem exists_generator [Finite ι] (C : LinearCode (ZMod 2) ι) {k : ℕ}
    (hk : finrank (ZMod 2) C = k) :
    ∃ G : Matrix (Fin k) ι (ZMod 2),
      ∀ u : Fin k → ZMod 2, u ᵥ* G ∈ C ∧ (u ≠ 0 → u ᵥ* G ≠ 0) := by
  classical
  let b := Module.finBasisOfFinrankEq (ZMod 2) C hk
  refine ⟨fun r i => (b r : ι → ZMod 2) i, fun u => ?_⟩
  have hG : u ᵥ* (fun r i => (b r : ι → ZMod 2) i) = ((∑ r, u r • b r : C) : ι → ZMod 2) := by
    funext i
    simp [vecMul, dotProduct, Finset.sum_apply]
  rw [hG]
  refine ⟨Submodule.coe_mem _, fun hu h => hu ?_⟩
  rw [Submodule.coe_eq_zero] at h
  funext r
  exact Fintype.linearIndependent_iff.1 b.linearIndependent u h r

/-- **Equidistant binary linear codes.** If every nonzero word of a `k`-dimensional binary code
(`k ≥ 1`) has weight `w`, then `2^{k-1} ∣ w` and the length is at least `(2^k - 1) w / 2^{k-1}`.
-/
theorem constantWeight (C : LinearCode (ZMod 2) ι) {k w : ℕ} (hk : finrank (ZMod 2) C = k)
    (hk1 : 1 ≤ k) (hw : ∀ x ∈ C, x ≠ 0 → hammingNorm x = w) :
    2 ^ (k - 1) ∣ w ∧ (2 ^ k - 1) * w ≤ 2 ^ (k - 1) * Fintype.card ι := by
  classical
  obtain ⟨G, hG⟩ := exists_generator C hk
  have hwG : ∀ u : Fin k → ZMod 2, u ≠ 0 → hammingNorm (u ᵥ* G) = w :=
    fun u hu => hw _ (hG u).1 ((hG u).2 hu)
  have hy : (Pi.single ⟨0, hk1⟩ 1 : Fin k → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hk1⟩
    simp at this
  constructor
  · have := two_pow_mul_card_col_eq G hwG hy
    rw [Fintype.card_fin] at this
    exact ⟨_, this.symm⟩
  · have := card_nonzero_cols G hwG
    rw [Fintype.card_fin] at this
    rw [← this]
    exact Nat.mul_le_mul_left _ (card_filter_le _ _)

/-- `2^{k-1} ∣ w` for an equidistant code of dimension `k ≥ 1` and weight `w`. -/
theorem two_pow_dvd_of_constantWeight (C : LinearCode (ZMod 2) ι) {k w : ℕ}
    (hk : finrank (ZMod 2) C = k) (hk1 : 1 ≤ k) (hw : ∀ x ∈ C, x ≠ 0 → hammingNorm x = w) :
    2 ^ (k - 1) ∣ w :=
  (constantWeight C hk hk1 hw).1

/-- The length bound for an equidistant code: `(2^k - 1) w ≤ 2^{k-1} n`. -/
theorem le_card_of_constantWeight (C : LinearCode (ZMod 2) ι) {k w : ℕ}
    (hk : finrank (ZMod 2) C = k) (hk1 : 1 ≤ k) (hw : ∀ x ∈ C, x ≠ 0 → hammingNorm x = w) :
    (2 ^ k - 1) * w ≤ 2 ^ (k - 1) * Fintype.card ι :=
  (constantWeight C hk hk1 hw).2

end LinearCode.Bonisoli
