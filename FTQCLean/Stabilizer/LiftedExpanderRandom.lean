/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LiftedExpanderLowerBound

/-!
# Existence of expanding matrices by a first-moment count

Panteleev–Kalachev (arXiv:2012.04068v2, §IV.B, Proposition 1; review §4.3, L557–558) show that
random `w`-limited matrices are `(α, β)`-expanding with high probability. This file proves the
first-moment count behind such statements for random binary matrices with `w` ones in every
column, chosen uniformly from the finite space `Ω` of families `A : [n] → \binom{[m]}{w}`.

* `two_mul_card_nbhd_le` (unique neighbours): if the support `S` of `x` has neighbourhood
  `N(S) = ⋃_{j ∈ S} A j`, then `2 |N(S)| ≤ |H x| + w |S|`, `H` the column matrix of `A`.
* `exists_isExpanding_of_sum_lt`: if
  `Σ_{s=1}^{⌊αn⌋} C(n, s) C(m, k_s) C(k_s, w)^s C(m, w)^{n−s} < C(m, w)^n`,
  `k_s = min(⌊(w + β)s/2⌋, m)`, then some `A ∈ Ω` has `(α, β)`-expanding column matrix. The
  left side bounds the number of non-expanding `A`: a bad `x` with support `S`, `|S| = s`, forces
  `N(S)` into a set `T` of size `k_s`, and the families with `A j ⊆ T` for `j ∈ S` number
  `C(k_s, w)^s C(m, w)^{n−s}`.

**Scope restriction (BE-15, random matrices):** this is the first-moment count for random
column-regular binary matrices. PK's Proposition 1 concerns the block matrices `B(A)` of random
`w`-limited matrices over `𝔽₂[C_ℓ]` and their transposes simultaneously; neither the lifted model
nor the transposed expansion is treated here, and no asymptotic estimate of the sum is given.
See `docs/paper-gaps/breuckmann_eberhardt_errata.tex`.
-/

open Finset Matrix

namespace LiftedExpanderBound

variable {ρ c : Type*} [Fintype ρ] [Fintype c] [DecidableEq ρ] [DecidableEq c]

/-- The binary matrix whose column `j` is the indicator vector of `A j`. -/
def colMatrix (A : c → Finset ρ) : Matrix ρ c F2 := fun i j => if i ∈ A j then 1 else 0

omit [Fintype ρ] [DecidableEq c] in
theorem colMatrix_mulVec_apply (A : c → Finset ρ) (x : c → F2) (i : ρ) :
    (colMatrix A *ᵥ x) i = (#{j | x j ≠ 0 ∧ i ∈ A j} : F2) := by
  rw [Matrix.mulVec, dotProduct, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [colMatrix]
  by_cases h : i ∈ A j
  · simp only [h, ite_true, one_mul, and_true]
    generalize x j = a
    revert a
    decide
  · simp [h]

/-- **Unique neighbours**: with `S` the support of `x`, `N(S) = ⋃_{j ∈ S} A j` and every `A j` of
size `w`, the rows of `N(S)` met by exactly one column of `S` lie in the support of `H x`, so
`2 |N(S)| ≤ |H x| + w |S|`. -/
theorem two_mul_card_nbhd_le (A : c → Finset ρ) {w : ℕ} (hA : ∀ j, (A j).card = w)
    (x : c → F2) :
    2 * (({j | x j ≠ 0} : Finset c).biUnion A).card ≤
      hammingNorm (colMatrix A *ᵥ x) + w * hammingNorm x := by
  classical
  set S : Finset c := {j | x j ≠ 0}
  set N := S.biUnion A
  set d : ρ → ℕ := fun i => #{j ∈ S | i ∈ A j}
  have hd : ∀ i, d i = #{j | x j ≠ 0 ∧ i ∈ A j} := fun i => by
    simp only [d, S, Finset.filter_filter]
  -- double counting
  have h1 : ∑ i ∈ N, d i = w * S.card := by
    simp only [d, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ j ∈ S, ∑ i ∈ N, (if i ∈ A j then 1 else 0) = w := fun j hj => by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem A hj), hA]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  -- rows met exactly once
  have h2 : #{i ∈ N | d i = 1} ≤ hammingNorm (colMatrix A *ᵥ x) := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [colMatrix_mulVec_apply, ← hd, hi.2]
    simp
  have h3 : ∑ i ∈ N, 2 ≤ ∑ i ∈ N, (d i + if d i = 1 then 1 else 0) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hpos : 1 ≤ d i := by
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.1 hi
      exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hij⟩⟩
    split_ifs with h <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, h1, Finset.sum_const, smul_eq_mul] at h3
  have hS : hammingNorm x = S.card := rfl
  rw [hS]
  omega

/-- The size `k_s = min(⌊(w + β) s / 2⌋, m)` of a set containing the neighbourhood of the support
of a vector of weight `s` that `H` fails to expand by `β`. -/
noncomputable def badSize (w : ℕ) (β : ℝ) (m s : ℕ) : ℕ := min ⌊(w + β) * s / 2⌋₊ m

omit [DecidableEq ρ] in
/-- The families `A` with `|A j| = w` for all `j` and `A j ⊆ T` for `j ∈ S` number
`C(|T|, w)^{|S|} C(m, w)^{n − |S|}`. -/
theorem card_piFinset_subset (w : ℕ) (S : Finset c) (T : Finset ρ) :
    (Fintype.piFinset fun j => if j ∈ S then T.powersetCard w else
        (univ : Finset ρ).powersetCard w).card =
      (T.card.choose w) ^ S.card * ((Fintype.card ρ).choose w) ^ (Fintype.card c - S.card) := by
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_powersetCard, Finset.card_univ]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

/-- **First-moment count for expanding column-regular matrices** (Panteleev–Kalachev,
arXiv:2012.04068v2, §IV.B, Proposition 1, the counting step, for random binary matrices with `w`
ones per column; review §4.3, L557–558). If the number of bad events,
`Σ_{s=1}^{⌊αn⌋} C(n, s) C(m, k_s) C(k_s, w)^s C(m, w)^{n−s}` with `k_s = badSize w β m s`, is
less than the number `C(m, w)^n` of families, then some family of `w`-subsets of the `m` rows has
an `(α, β)`-expanding column matrix (whose columns have weight exactly `w`).

**Scope restriction (BE-15, random matrices):** see the module docstring and
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`. -/
theorem exists_isExpanding_of_sum_lt (w : ℕ) {α β : ℝ}
    (h : ∑ s ∈ Icc 1 ⌊α * Fintype.card c⌋₊,
        (Fintype.card c).choose s * (Fintype.card ρ).choose (badSize w β (Fintype.card ρ) s) *
          ((badSize w β (Fintype.card ρ) s).choose w) ^ s *
          ((Fintype.card ρ).choose w) ^ (Fintype.card c - s) <
      ((Fintype.card ρ).choose w) ^ Fintype.card c) :
    ∃ A : c → Finset ρ, (∀ j, (A j).card = w) ∧ IsExpanding (colMatrix A) α β := by
  classical
  by_contra hne
  push Not at hne
  set m := Fintype.card ρ
  set n := Fintype.card c
  set k := badSize w β m
  let Ω : Finset (c → Finset ρ) := Fintype.piFinset fun _ => (univ : Finset ρ).powersetCard w
  let F : ℕ → Finset c → Finset ρ → Finset (c → Finset ρ) := fun _ S T =>
    Fintype.piFinset fun j => if j ∈ S then T.powersetCard w else
      (univ : Finset ρ).powersetCard w
  let B := (Icc 1 ⌊α * n⌋₊).biUnion fun s => ((univ : Finset c).powersetCard s).biUnion
    fun S => ((univ : Finset ρ).powersetCard (k s)).biUnion fun T => F s S T
  have hΩ : Ω.card = m.choose w ^ n := by
    simp [Ω, Fintype.card_piFinset, Finset.card_powersetCard, m, n]
  have hsub : Ω ⊆ B := by
    intro A hAΩ
    have hA : ∀ j, (A j).card = w := fun j =>
      (Finset.mem_powersetCard.1 (Fintype.mem_piFinset.1 hAΩ j)).2
    have h' := hne A hA
    simp only [IsExpanding, not_forall, not_le, exists_prop] at h'
    obtain ⟨x, hx, hlt⟩ := h'
    set S : Finset c := {j | x j ≠ 0}
    set s := S.card
    have hs : hammingNorm x = s := rfl
    have hN := two_mul_card_nbhd_le A hA x
    rw [hs] at hN
    rw [hs] at hx hlt
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · rw [h0] at hlt
        simp at hlt
        exact absurd hlt (not_lt.2 (Nat.cast_nonneg _))
      · exact h0
    have hsL : s ≤ ⌊α * n⌋₊ := Nat.le_floor hx
    have hNk : (S.biUnion A).card ≤ k s := by
      refine le_min (Nat.le_floor ?_) ((Finset.card_le_univ _).trans le_rfl)
      have : (2 * (S.biUnion A).card : ℝ) ≤ hammingNorm (colMatrix A *ᵥ x) + w * s := by
        exact_mod_cast hN
      have h2 : (2 * (S.biUnion A).card : ℝ) < β * s + w * s := by linarith
      linarith
    obtain ⟨T, hNT, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hNk
      ((min_le_right _ _).trans (Finset.card_univ (α := ρ)).ge)
    refine Finset.mem_biUnion.2 ⟨s, Finset.mem_Icc.2 ⟨hs1, hsL⟩, Finset.mem_biUnion.2
      ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩, Finset.mem_biUnion.2
        ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hT⟩, ?_⟩⟩⟩
    refine Fintype.mem_piFinset.2 fun j => ?_
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      exact Finset.mem_powersetCard.2
        ⟨(Finset.subset_biUnion_of_mem A hj).trans hNT, hA j⟩
    · simp only [hj, ↓reduceIte]
      exact Fintype.mem_piFinset.1 hAΩ j
  have hB : B.card ≤ ∑ s ∈ Icc 1 ⌊α * n⌋₊,
      n.choose s * m.choose (k s) * (k s).choose w ^ s * m.choose w ^ (n - s) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
    refine Finset.card_biUnion_le.trans ?_
    have hS : ∀ S ∈ (univ : Finset c).powersetCard s,
        (((univ : Finset ρ).powersetCard (k s)).biUnion fun T => F s S T).card ≤
          m.choose (k s) * ((k s).choose w ^ s * m.choose w ^ (n - s)) := by
      intro S hS
      refine Finset.card_biUnion_le.trans (le_of_eq ?_)
      have hS' := (Finset.mem_powersetCard.1 hS).2
      rw [Finset.sum_congr rfl (g := fun _ => (k s).choose w ^ s * m.choose w ^ (n - s))
        fun T hT => (card_piFinset_subset w S T).trans (by rw [(Finset.mem_powersetCard.1 hT).2,
          hS'])]
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    calc _ ≤ ∑ S ∈ (univ : Finset c).powersetCard s,
          m.choose (k s) * ((k s).choose w ^ s * m.choose w ^ (n - s)) := Finset.sum_le_sum hS
      _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
        ring
  have := (Finset.card_le_card hsub).trans hB
  rw [hΩ] at this
  omega

end LiftedExpanderBound
