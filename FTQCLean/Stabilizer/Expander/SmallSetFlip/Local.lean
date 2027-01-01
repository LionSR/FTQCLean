/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.SmallSetFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import FTQCLean.Classical.LDPC.ExpanderCodes

/-!
# Unique-neighbour expansion and the local step of the small-set-flip decoder

This file contains the combinatorial ingredients of the analysis of the small-set-flip decoder of
Leverrier, Tillich and Zémor (arXiv:1504.00822) that do not mention the hypergraph product.

* **Vertex expansion and unique neighbours.** A binary matrix `M` (rows: checks, columns: bits)
  whose columns all have weight `Δ` is `(m, δ)`-vertex expanding (`IsVertexExpanding`) if every
  set `S` of at most `m` columns has at least `(1 - δ) Δ |S|` neighbouring rows (LTZ, §2, the
  definition of `(γ_A, δ_A)`-left expansion, with `m = γ_A n_A`). Then some `j ∈ S` has at least
  `(1 - 2δ) Δ` unique neighbours with respect to `S` (Sipser–Spielman; LTZ, Lemma 2, used in
  this form in the proof of Lemma 4), and the code with check matrix `M` has no nonzero codeword
  of weight at most `m` when `δ < 1/2` (LTZ, Proposition 3).

* **The local step.** Inside one generator of the hypergraph product the syndrome lives on a grid
  `L_C × L_V`, each qubit of the generator is a line of the grid, and flipping a set of lines
  changes the syndrome exactly on the cells lying on exactly one flipped line. If the syndrome
  on a large subgrid `G_C × G_V` is the sum of the errors on its two lines (a *critical*
  generator, LTZ, Definition 1), then one of three flips decreases the syndrome weight by at least
  a third of its size (LTZ, Lemma 5 and its proof in Appendix B). The numerical core is
  `SmallSetFlip.ltz_arith`; it is the four-case analysis of Appendix B, carried out on integers.

Source: A. Leverrier, J.-P. Tillich and G. Zémor, *Quantum expander codes*, arXiv:1504.00822,
§4 and Appendices A–B; cited as quantum expander codes in N. P. Breuckmann and J. N. Eberhardt,
*Quantum low-density parity-check codes*, arXiv:2103.06309v2, §4.1 (L504) and §6.3 (L776).

## Main statements

* `SmallSetFlip.hammingNorm_add_add_two_mul`: `|s + t| + 2 |s ∧ t| = |s| + |t|` over `F₂`.
* `SmallSetFlip.exists_card_uniqueNbr_ge`: unique-neighbour expansion.
* `SmallSetFlip.eq_zero_of_mulVec_eq_zero`: expanding check matrices have distance above `m`.
* `SmallSetFlip.ltz_arith`: the arithmetic of LTZ, Appendix B.
* `SmallSetFlip.exists_local_flip`: the local step (LTZ, Lemma 5).
-/

open Finset Matrix

namespace SmallSetFlip

/-! ### Weights of sums over `F₂` -/

section Weights

variable {κ : Type*} [Fintype κ]

/-- Over `F₂`, `|s + t| + 2 |s ∧ t| = |s| + |t|`, where `|s ∧ t|` counts the common support
(LTZ, arXiv:1504.00822, Appendix B: the change of syndrome weight under a flip). -/
theorem hammingNorm_add_add_two_mul (s t : κ → F2) :
    hammingNorm (s + t) + 2 * (univ.filter fun k ↦ s k ≠ 0 ∧ t k ≠ 0).card =
      hammingNorm s + hammingNorm t := by
  simp only [hammingNorm, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.add_apply]
  have key : ∀ a b : F2, ((if a + b ≠ 0 then 1 else 0) + 2 * if a ≠ 0 ∧ b ≠ 0 then 1 else 0) =
      (if a ≠ 0 then 1 else 0) + if b ≠ 0 then 1 else 0 := by decide
  exact key (s k) (t k)

/-- **The decrease of the syndrome weight under a flip** (LTZ, arXiv:1504.00822, Appendix B,
eqs. (6)–(7)). If the change `t` of the syndrome is nonzero and the syndrome `s` is nonzero on a
set `G` of *gain* cells, and every other cell where `t` is nonzero lies in a set `B` of *bad*
cells, then the weight of `s` decreases by at least `|G| - |B|`. -/
theorem card_sub_card_le (s t : κ → F2) (G B : Finset κ)
    (hG : ∀ k ∈ G, t k ≠ 0 ∧ s k ≠ 0) (hB : ∀ k, t k ≠ 0 → k ∉ G → k ∈ B) :
    (G.card : ℤ) - B.card ≤ (hammingNorm s : ℤ) - hammingNorm (s + t) := by
  classical
  have h1 := hammingNorm_add_add_two_mul s t
  have h2 : G.card ≤ (univ.filter fun k ↦ s k ≠ 0 ∧ t k ≠ 0).card :=
    card_le_card fun k hk ↦ mem_filter.2 ⟨mem_univ _, (hG k hk).2, (hG k hk).1⟩
  have h3 : hammingNorm t ≤ G.card + B.card := by
    refine (card_le_card fun k hk ↦ ?_).trans (card_union_le G B)
    have hk' : t k ≠ 0 := (mem_filter.1 hk).2
    by_cases hkG : k ∈ G
    · exact mem_union_left _ hkG
    · exact mem_union_right _ (hB k hk' hkG)
  have h1' : (hammingNorm (s + t) : ℤ) + 2 * (univ.filter fun k ↦ s k ≠ 0 ∧ t k ≠ 0).card =
      hammingNorm s + hammingNorm t := by exact_mod_cast h1
  have h2' : (G.card : ℤ) ≤ (univ.filter fun k ↦ s k ≠ 0 ∧ t k ≠ 0).card := by exact_mod_cast h2
  have h3' : (hammingNorm t : ℤ) ≤ G.card + B.card := by exact_mod_cast h3
  linarith

end Weights

/-! ### Vertex expansion and unique neighbours -/

section Expansion

variable {R N : Type*} [Fintype R] [Fintype N] [DecidableEq R] [DecidableEq N]

/-- The rows adjacent to the column `j` whose only neighbour in `S` is `j`, when `j ∈ S`: the
unique neighbours of `j` with respect to `S` (LTZ, arXiv:1504.00822, Appendix A, `Γ_u^S(a)`). -/
def uniqueNbr (M : Matrix R N F2) (S : Finset N) (j : N) : Finset R :=
  univ.filter fun i ↦ M i j ≠ 0 ∧ ExpanderCode.deg M S i = 1

/-- **Vertex expansion** (LTZ, arXiv:1504.00822, §2: `(γ, δ)`-left expansion, with the size
bound `m` in place of `γ n`): every set `S` of at most `m` columns of `M` has at least
`(1 - δ) Δ |S|` neighbouring rows. -/
def IsVertexExpanding (M : Matrix R N F2) (Δ m : ℕ) (δ : ℝ) : Prop :=
  ∀ S : Finset N, S.card ≤ m →
    (1 - δ) * Δ * S.card ≤ (S.biUnion fun j ↦ univ.filter fun i ↦ M i j ≠ 0).card

omit [Fintype N] [DecidableEq R] [DecidableEq N] in
/-- A unique neighbour of `j ∈ S` sees no other column of `S`. -/
theorem eq_of_mem_uniqueNbr {M : Matrix R N F2} {S : Finset N} {j j' : N} {i : R}
    (hi : i ∈ uniqueNbr M S j) (hj : j ∈ S) (hj' : j' ∈ S) (hij' : M i j' ≠ 0) : j' = j := by
  obtain ⟨-, hij, hdeg⟩ := mem_filter.1 hi
  obtain ⟨k, hk⟩ := card_eq_one.1 hdeg
  have h1 : j ∈ S.filter fun j ↦ M i j ≠ 0 := mem_filter.2 ⟨hj, hij⟩
  have h2 : j' ∈ S.filter fun j ↦ M i j ≠ 0 := mem_filter.2 ⟨hj', hij'⟩
  rw [hk, mem_singleton] at h1 h2
  rw [h1, h2]

omit [Fintype N] [DecidableEq N] in
/-- **Unique-neighbour expansion** (Sipser–Spielman; LTZ, arXiv:1504.00822, Lemma 2, in the
form used in Appendix A). If every column of `M` has weight `Δ` and `M` is `(m, δ)`-vertex
expanding, then every nonempty set `S` of at most `m` columns contains a column with at least
`(1 - 2δ) Δ` unique neighbours. -/
theorem exists_card_uniqueNbr_ge {M : Matrix R N F2} {Δ m : ℕ} {δ : ℝ}
    (hdeg : ∀ j, hammingNorm (M.col j) = Δ) (hexp : IsVertexExpanding M Δ m δ)
    {S : Finset N} (hS : S.Nonempty) (hSm : S.card ≤ m) :
    ∃ j ∈ S, (1 - 2 * δ) * Δ ≤ (uniqueNbr M S j).card := by
  -- double counting of the edges between `S` and the rows
  have hsum : ∑ i, ExpanderCode.deg M S i = Δ * S.card := by
    simp only [ExpanderCode.deg, card_filter]
    rw [sum_comm]
    have : ∀ j ∈ S, ∑ i : R, (if M i j ≠ 0 then 1 else 0) = Δ := by
      intro j _
      rw [← hdeg j, hammingNorm, card_filter]
      rfl
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  have hnb : (S.biUnion fun j ↦ univ.filter fun i ↦ M i j ≠ 0) =
      univ.filter fun i ↦ 0 < ExpanderCode.deg M S i := by
    ext i
    rw [mem_biUnion, mem_filter, ExpanderCode.deg, card_pos, filter_nonempty_iff]
    simp
  -- `2 |Γ(S)| ≤ Δ |S| + |Γ_u(S)|`
  have hpt : ∀ i, 2 * (if 0 < ExpanderCode.deg M S i then 1 else 0) ≤
      ExpanderCode.deg M S i + (if ExpanderCode.deg M S i = 1 then 1 else 0) := by
    intro i
    split_ifs <;> omega
  have hcount : 2 * ((univ : Finset R).filter fun i ↦ 0 < ExpanderCode.deg M S i).card ≤
      Δ * S.card + ((univ : Finset R).filter fun i ↦ ExpanderCode.deg M S i = 1).card := by
    rw [card_filter, card_filter, mul_sum, ← hsum, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ hpt i
  -- the unique neighbours of the members of `S` are all the unique neighbours of `S`
  have huniq : ∑ j ∈ S, (uniqueNbr M S j).card =
      ((univ : Finset R).filter fun i ↦ ExpanderCode.deg M S i = 1).card := by
    simp only [uniqueNbr, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ExpanderCode.deg M S i = 1
    · simp only [hi, and_true]
      rw [← card_filter]
      exact hi
    · simp [hi]
  have hexpS := hexp S hSm
  rw [hnb] at hexpS
  have hcount' : (2 : ℝ) * ((univ : Finset R).filter fun i ↦ 0 < ExpanderCode.deg M S i).card ≤
      Δ * S.card + ((univ : Finset R).filter fun i ↦ ExpanderCode.deg M S i = 1).card := by
    exact_mod_cast hcount
  have hsumU : (1 - 2 * δ) * Δ * S.card ≤ ∑ j ∈ S, ((uniqueNbr M S j).card : ℝ) := by
    rw [← Nat.cast_sum, huniq]
    linarith
  have hle : ∑ _j ∈ S, (1 - 2 * δ) * (Δ : ℝ) ≤ ∑ j ∈ S, ((uniqueNbr M S j).card : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    linarith
  obtain ⟨j, hj, hj'⟩ := exists_le_of_sum_le hS hle
  exact ⟨j, hj, hj'⟩

omit [Fintype N] [DecidableEq N] in
/-- **Few non-unique neighbours** (LTZ, arXiv:1504.00822, Appendix A and the bound
`|χ| ≤ 2 δ Δ` of Definition 1). With `δ < 1/6` and `Δ > 0`, the column `j` of the previous lemma
has fewer than a third of its `Δ` neighbours outside its unique neighbours. -/
theorem three_mul_card_sdiff_lt {M : Matrix R N F2} {Δ : ℕ} {δ : ℝ} {S : Finset N} {j : N}
    (hdeg : ∀ j, hammingNorm (M.col j) = Δ) (hΔ : 0 < Δ) (hδ : δ < 1 / 6)
    (hj : (1 - 2 * δ) * Δ ≤ (uniqueNbr M S j).card) :
    3 * ((univ.filter fun i ↦ M i j ≠ 0) \ uniqueNbr M S j).card <
      (univ.filter fun i ↦ M i j ≠ 0).card := by
  have hsub : uniqueNbr M S j ⊆ univ.filter fun i ↦ M i j ≠ 0 :=
    fun i hi ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩
  have hsd := card_sdiff_add_card_eq_card hsub
  have hΔj : (univ.filter fun i ↦ M i j ≠ 0).card = Δ := hdeg j
  rw [hΔj] at hsd ⊢
  have hsd' : (((univ.filter fun i ↦ M i j ≠ 0) \ uniqueNbr M S j).card : ℝ) +
      (uniqueNbr M S j).card = Δ := by exact_mod_cast hsd
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have : (3 : ℝ) * ((univ.filter fun i ↦ M i j ≠ 0) \ uniqueNbr M S j).card < Δ := by
    nlinarith
  exact_mod_cast this

omit [DecidableEq N] in
/-- **Expansion gives distance** (LTZ, arXiv:1504.00822, Proposition 3). If every column of `M`
has weight `Δ > 0` and `M` is `(m, δ)`-vertex expanding with `δ < 1/2`, then the only vector
`x` with `M x = 0` and `|x| ≤ m` is zero: a nonzero one has a unique neighbour, at which
`(M x)_i = 1`. -/
theorem eq_zero_of_mulVec_eq_zero {M : Matrix R N F2} {Δ m : ℕ} {δ : ℝ}
    (hdeg : ∀ j, hammingNorm (M.col j) = Δ) (hΔ : 0 < Δ) (hexp : IsVertexExpanding M Δ m δ)
    (hδ : δ < 1 / 2) {x : N → F2} (hx : M *ᵥ x = 0) (hxm : hammingNorm x ≤ m) : x = 0 := by
  by_contra hx0
  set S := univ.filter fun j ↦ x j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  obtain ⟨j, hjS, hj⟩ := exists_card_uniqueNbr_ge hdeg hexp hS hxm
  have hpos : (0 : ℝ) < (uniqueNbr M S j).card := by
    have : (0 : ℝ) < (1 - 2 * δ) * Δ := mul_pos (by linarith) (by exact_mod_cast hΔ)
    linarith
  obtain ⟨i, hi⟩ := card_pos.1 (by exact_mod_cast hpos)
  have hval : (M *ᵥ x) i = M i j * x j := by
    simp only [mulVec, dotProduct]
    refine sum_eq_single j (fun j' _ hj' ↦ ?_) (by simp)
    by_cases hxj' : x j' = 0
    · simp [hxj']
    · have hj'S : j' ∈ S := mem_filter.2 ⟨mem_univ _, hxj'⟩
      by_cases hM : M i j' = 0
      · simp [hM]
      · exact absurd (eq_of_mem_uniqueNbr hi hjS hj'S hM) hj'
  have h1 : M i j = 1 := F2.eq_one_of_ne_zero (mem_filter.1 hi).2.1
  have h2 : x j = 1 := F2.eq_one_of_ne_zero (mem_filter.1 hjS).2
  have := congrFun hx i
  rw [hval, h1, h2] at this
  exact one_ne_zero this

end Expansion

/-! ### The arithmetic of the local step -/

/-- **The arithmetic of LTZ, Appendix B** (arXiv:1504.00822, proof of Lemma 5, cases 1–4, on
integers). In a critical generator with `a` error lines and `ā` error-free lines among the good
`V`-lines and `z_V` bad `V`-lines (`3 z_V < a + ā + z_V`), and similarly `b`, `b̄`, `z_C` for the
`C`-lines, if the error covers at most half of the generator (`2 (a + b) ≤ |g|`),
then flipping the error lines, the error-free good lines, or the error lines
together with the bad lines decreases the syndrome weight by at least a third of the size of the
flip. The two decreases are bounded below by `D - b z_V - z_C a` and `D - b̄ z_V - z_C ā`, with
`D = b ā + b̄ a`. -/
theorem ltz_arith (a a' zV b b' zC : ℤ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hzV : 0 ≤ zV) (hb : 0 ≤ b)
    (hb' : 0 ≤ b') (hzC : 0 ≤ zC) (hV : 3 * zV < a + a' + zV) (hC : 3 * zC < b + b' + zC)
    (hred : 2 * (a + b) ≤ a + a' + zV + (b + b' + zC)) :
    a + b ≤ 3 * (b * a' + b' * a - b * zV - zC * a) ∨
      (0 < a' + b' ∧ a' + b' ≤ 3 * (b * a' + b' * a - b' * zV - zC * a')) ∨
      a + zV + b + zC ≤ 3 * (b * a' + b' * a - b' * zV - zC * a') := by
  rcases le_or_gt a a' with h1 | h1 <;> rcases le_or_gt b b' with h2 | h2
  · -- LTZ case 2: `x ≤ x̄` and `y ≤ ȳ`
    left
    have hv : 1 ≤ a' - zV := by omega
    have hu : 1 ≤ b' - zC := by omega
    nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
  · -- LTZ case 4, `x ≤ x̄` and `y > ȳ`
    have ha'1 : 1 ≤ a' := by omega
    have hmix : 0 ≤ (a' - a) * (b - b') := mul_nonneg (by omega) (by omega)
    have hP : 0 ≤ a + a' + zV - 3 * zV - 1 := by omega
    have hQ : 0 ≤ b + b' + zC - 3 * zC - 1 := by omega
    have hsum : a + a' + zV + (b + b' + zC) ≤
        3 * ((b * a' + b' * a - b * zV - zC * a) + (b * a' + b' * a - b' * zV - zC * a')) := by
      nlinarith [mul_nonneg hP hQ, mul_nonneg hP hzC, mul_nonneg hQ hzV, mul_nonneg hzV hzC]
    by_cases hx : a + a' + zV + (b + b' + zC) ≤ 6 * (b * a' + b' * a - b * zV - zC * a)
    · left; omega
    · right
      by_cases hs : 2 * (a' + b') ≤ a + a' + zV + (b + b' + zC)
      · left; constructor <;> omega
      · right; omega
  · -- LTZ case 4, `x > x̄` and `y ≤ ȳ`
    have hb'1 : 1 ≤ b' := by omega
    have hmix : 0 ≤ (a - a') * (b' - b) := mul_nonneg (by omega) (by omega)
    have hP : 0 ≤ a + a' + zV - 3 * zV - 1 := by omega
    have hQ : 0 ≤ b + b' + zC - 3 * zC - 1 := by omega
    have hsum : a + a' + zV + (b + b' + zC) ≤
        3 * ((b * a' + b' * a - b * zV - zC * a) + (b * a' + b' * a - b' * zV - zC * a')) := by
      nlinarith [mul_nonneg hP hQ, mul_nonneg hP hzC, mul_nonneg hQ hzV, mul_nonneg hzV hzC]
    by_cases hx : a + a' + zV + (b + b' + zC) ≤ 6 * (b * a' + b' * a - b * zV - zC * a)
    · left; omega
    · right
      by_cases hs : 2 * (a' + b') ≤ a + a' + zV + (b + b' + zC)
      · left; constructor <;> omega
      · right; omega
  · -- LTZ case 3: `x > x̄` and `y > ȳ`
    right; left
    have hv : 1 ≤ a - zV := by omega
    have hu : 1 ≤ b - zC := by omega
    have hne : 0 < a' + b' := by
      by_contra h0
      omega
    refine ⟨hne, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hu ha', mul_le_mul_of_nonneg_left hv hb']

/-! ### The local step inside one generator -/

section Grid

variable {R N : Type*} [Fintype R] [Fintype N] [DecidableEq R] [DecidableEq N]

/-- The change of the syndrome on the grid `L_C × L_V` of one generator when the `C`-lines `B`
and the `V`-lines `A` of the generator are flipped: a cell changes exactly when it lies on one
flipped line (LTZ, arXiv:1504.00822, Appendix B and Fig. 2). -/
def flipSyn (LC : Finset R) (LV : Finset N) (B : Finset R) (A : Finset N) : R × N → F2 :=
  fun p ↦ (if p.1 ∈ LC ∧ p.2 ∈ A then 1 else 0) + (if p.2 ∈ LV ∧ p.1 ∈ B then 1 else 0)

omit [Fintype R] [Fintype N] in
/-- Flipping the complementary lines of a generator changes the syndrome in the same way, since
the two flips differ by the whole generator, which has zero syndrome (LTZ, arXiv:1504.00822,
Appendix B: `x_a ∪ x_b ∪ χ_a ∪ χ_b` versus `x̄_a ∪ x̄_b`). -/
theorem flipSyn_sdiff {LC B : Finset R} {LV A : Finset N} (hB : B ⊆ LC) (hA : A ⊆ LV) :
    flipSyn LC LV (LC \ B) (LV \ A) = flipSyn LC LV B A := by
  funext ⟨i, j⟩
  have hA' : j ∈ A → j ∈ LV := fun h ↦ hA h
  have hB' : i ∈ B → i ∈ LC := fun h ↦ hB h
  simp only [flipSyn, mem_sdiff]
  by_cases hi : i ∈ LC <;> by_cases hj : j ∈ LV <;> by_cases hiB : i ∈ B <;>
    by_cases hjA : j ∈ A <;>
    simp_all [show (1 : F2) + 1 = 0 from rfl]

/-- **The decrease of the syndrome weight under one flip of lines** (LTZ, arXiv:1504.00822,
Appendix B, eqs. (6)–(7)). Let `X_C`, `Y_C` be disjoint sets of `C`-lines and `X_V`, `Y_V`
disjoint sets of `V`-lines of a generator, and flip `X_C` and `X_V`. If the syndrome is nonzero
on `X_C × Y_V` and `Y_C × X_V`, the weight decreases by at least
`|X_C| |Y_V| + |Y_C| |X_V| - |X_C| |χ_V| - |χ_C| |X_V|`, where `χ` are the remaining lines. -/
theorem le_sub_hammingNorm_flipSyn (s : R × N → F2) {LC XC YC : Finset R} {LV XV YV : Finset N}
    (hXC : XC ⊆ LC) (hXV : XV ⊆ LV) (hYC : YC ⊆ LC) (hYV : YV ⊆ LV)
    (hdC : Disjoint XC YC) (hdV : Disjoint XV YV)
    (hs₁ : ∀ i ∈ XC, ∀ j ∈ YV, s (i, j) ≠ 0) (hs₂ : ∀ i ∈ YC, ∀ j ∈ XV, s (i, j) ≠ 0) :
    ((XC.card * YV.card + YC.card * XV.card : ℕ) : ℤ) -
        (XC.card * (LV \ (XV ∪ YV)).card + (LC \ (XC ∪ YC)).card * XV.card : ℕ) ≤
      (hammingNorm s : ℤ) - hammingNorm (s + flipSyn LC LV XC XV) := by
  have hG : (XC ×ˢ YV ∪ YC ×ˢ XV).card = XC.card * YV.card + YC.card * XV.card := by
    rw [card_union_of_disjoint, card_product, card_product]
    rw [disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    exact disjoint_left.1 hdC (mem_product.1 h1).1 (mem_product.1 h2).1
  have hB : (XC ×ˢ (LV \ (XV ∪ YV)) ∪ (LC \ (XC ∪ YC)) ×ˢ XV).card ≤
      XC.card * (LV \ (XV ∪ YV)).card + (LC \ (XC ∪ YC)).card * XV.card := by
    refine (card_union_le _ _).trans ?_
    rw [card_product, card_product]
  have key := card_sub_card_le s (flipSyn LC LV XC XV) (XC ×ˢ YV ∪ YC ×ˢ XV)
    (XC ×ˢ (LV \ (XV ∪ YV)) ∪ (LC \ (XC ∪ YC)) ×ˢ XV) ?_ ?_
  · have hB' : ((XC ×ˢ (LV \ (XV ∪ YV)) ∪ (LC \ (XC ∪ YC)) ×ˢ XV).card : ℤ) ≤
        ((XC.card * (LV \ (XV ∪ YV)).card + (LC \ (XC ∪ YC)).card * XV.card : ℕ) : ℤ) := by
      exact_mod_cast hB
    rw [hG] at key
    linarith
  · rintro ⟨i, j⟩ hk
    rcases mem_union.1 hk with hk | hk <;> obtain ⟨hi, hj⟩ := mem_product.1 hk
    · have hjX : j ∉ XV := disjoint_right.1 hdV hj
      refine ⟨?_, hs₁ i hi j hj⟩
      simpa [flipSyn, hjX, hXC hi, hYV hj] using hi
    · have hiX : i ∉ XC := disjoint_right.1 hdC hi
      refine ⟨?_, hs₂ i hi j hj⟩
      simpa [flipSyn, hiX, hYC hi, hXV hj] using hj
  · rintro ⟨i, j⟩ ht hG'
    simp only [flipSyn] at ht
    split_ifs at ht with h1 h2 h2
    · exact absurd rfl ht
    · -- `i ∈ L_C`, `j ∈ X_V`, `i ∉ X_C`
      have hiX : i ∉ XC := fun h ↦ h2 ⟨hXV h1.2, h⟩
      refine mem_union_right _ (mem_product.2 ⟨mem_sdiff.2 ⟨h1.1, ?_⟩, h1.2⟩)
      intro hiU
      rcases mem_union.1 hiU with h | h
      · exact hiX h
      · exact hG' (mem_union_right _ (mem_product.2 ⟨h, h1.2⟩))
    · -- `j ∈ L_V`, `i ∈ X_C`, `j ∉ X_V`
      have hjX : j ∉ XV := fun h ↦ h1 ⟨hXC h2.2, h⟩
      refine mem_union_left _ (mem_product.2 ⟨h2.2, mem_sdiff.2 ⟨h2.1, ?_⟩⟩)
      intro hjU
      rcases mem_union.1 hjU with h | h
      · exact hjX h
      · exact hG' (mem_union_left _ (mem_product.2 ⟨h2.2, h⟩))
    · exact absurd rfl ht

/-- **The local step** (LTZ, arXiv:1504.00822, Lemma 5 and its proof in Appendix B). Let the
syndrome `s` on the grid `L_C × L_V` of a generator be the sum `u i + w j` of the errors on the
two lines through each cell of the good subgrid `G_C × G_V`, with fewer than a third of the
lines bad (`3 |L \ G| < |L|`), at least one good line in error, and at most half of the generator
in error on its good lines. Then some nonempty set of lines `B ⊆ L_C`, `A ⊆ L_V` decreases the
syndrome weight by at least a third of `|B| + |A|`. -/
theorem exists_local_flip (s : R × N → F2) {LC GC : Finset R} {LV GV : Finset N}
    (hGC : GC ⊆ LC) (hGV : GV ⊆ LV) (u : R → F2) (w : N → F2)
    (hs : ∀ i ∈ GC, ∀ j ∈ GV, s (i, j) = u i + w j)
    (hχC : 3 * (LC \ GC).card < LC.card) (hχV : 3 * (LV \ GV).card < LV.card)
    (hne : 0 < (GC.filter (u · ≠ 0)).card + (GV.filter (w · ≠ 0)).card)
    (hred : 2 * ((GC.filter (u · ≠ 0)).card + (GV.filter (w · ≠ 0)).card) ≤
      LC.card + LV.card) :
    ∃ B ⊆ LC, ∃ A ⊆ LV, 0 < B.card + A.card ∧
      B.card + A.card + 3 * hammingNorm (s + flipSyn LC LV B A) ≤ 3 * hammingNorm s := by
  set XC := GC.filter (u · ≠ 0)
  set YC := GC.filter (fun i ↦ ¬ u i ≠ 0)
  set XV := GV.filter (w · ≠ 0)
  set YV := GV.filter (fun j ↦ ¬ w j ≠ 0)
  have hXC : XC ⊆ LC := (filter_subset _ _).trans hGC
  have hYC : YC ⊆ LC := (filter_subset _ _).trans hGC
  have hXV : XV ⊆ LV := (filter_subset _ _).trans hGV
  have hYV : YV ⊆ LV := (filter_subset _ _).trans hGV
  have hdC : Disjoint XC YC := disjoint_filter_filter_not _ _ _
  have hdV : Disjoint XV YV := disjoint_filter_filter_not _ _ _
  have hUC : XC ∪ YC = GC := filter_union_filter_not_eq _ _
  have hUV : XV ∪ YV = GV := filter_union_filter_not_eq _ _
  have hcC : XC.card + YC.card = GC.card := card_filter_add_card_filter_not _
  have hcV : XV.card + YV.card = GV.card := card_filter_add_card_filter_not _
  have hLC := card_sdiff_add_card_eq_card hGC
  have hLV := card_sdiff_add_card_eq_card hGV
  have one_of {a : F2} (h : a ≠ 0) : a = 1 := F2.eq_one_of_ne_zero h
  have zero_of {a : F2} (h : ¬ a ≠ 0) : a = 0 := not_not.1 h
  -- the syndrome is `1` on the gain cells of both flips
  have g₁ : ∀ i ∈ XC, ∀ j ∈ YV, s (i, j) ≠ 0 := by
    intro i hi j hj
    obtain ⟨hiG, hiu⟩ := mem_filter.1 hi
    obtain ⟨hjG, hjw⟩ := mem_filter.1 hj
    rw [hs i hiG j hjG, one_of hiu, zero_of hjw]
    decide
  have g₂ : ∀ i ∈ YC, ∀ j ∈ XV, s (i, j) ≠ 0 := by
    intro i hi j hj
    obtain ⟨hiG, hiu⟩ := mem_filter.1 hi
    obtain ⟨hjG, hjw⟩ := mem_filter.1 hj
    rw [hs i hiG j hjG, zero_of hiu, one_of hjw]
    decide
  have d₁ := le_sub_hammingNorm_flipSyn s hXC hXV hYC hYV hdC hdV g₁ g₂
  have d₂ := le_sub_hammingNorm_flipSyn s hYC hYV hXC hXV hdC.symm hdV.symm
    (fun i hi j hj ↦ g₂ i hi j hj) (fun i hi j hj ↦ g₁ i hi j hj)
  rw [hUC, hUV] at d₁
  rw [union_comm YC, union_comm YV, hUC, hUV] at d₂
  push_cast at d₁ d₂
  have harith := ltz_arith XV.card YV.card (LV \ GV).card XC.card YC.card (LC \ GC).card
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by omega) (by omega) (by omega)
  rcases harith with h | h | h
  · refine ⟨XC, hXC, XV, hXV, hne, ?_⟩
    have : ((XC.card + XV.card + 3 * hammingNorm (s + flipSyn LC LV XC XV) : ℕ) : ℤ) ≤
        ((3 * hammingNorm s : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  · refine ⟨YC, hYC, YV, hYV, by omega, ?_⟩
    have : ((YC.card + YV.card + 3 * hammingNorm (s + flipSyn LC LV YC YV) : ℕ) : ℤ) ≤
        ((3 * hammingNorm s : ℕ) : ℤ) := by
      push_cast
      linarith [h.2]
    exact_mod_cast this
  · refine ⟨LC \ YC, sdiff_subset, LV \ YV, sdiff_subset, ?_, ?_⟩
    · have := card_le_card (show XC ⊆ LC \ YC from
        fun i hi ↦ mem_sdiff.2 ⟨hXC hi, disjoint_left.1 hdC hi⟩)
      have := card_le_card (show XV ⊆ LV \ YV from
        fun j hj ↦ mem_sdiff.2 ⟨hXV hj, disjoint_left.1 hdV hj⟩)
      omega
    · rw [flipSyn_sdiff hYC hYV]
      have h1 := card_sdiff_add_card_eq_card hYC
      have h2 := card_sdiff_add_card_eq_card hYV
      have : (((LC \ YC).card + (LV \ YV).card +
          3 * hammingNorm (s + flipSyn LC LV YC YV) : ℕ) : ℤ) ≤ ((3 * hammingNorm s : ℕ) : ℤ) := by
        push_cast
        have h1' : ((LC \ YC).card : ℤ) + YC.card = LC.card := by exact_mod_cast h1
        have h2' : ((LV \ YV).card : ℤ) + YV.card = LV.card := by exact_mod_cast h2
        have hLC' : ((LC \ GC).card : ℤ) + GC.card = LC.card := by exact_mod_cast hLC
        have hLV' : ((LV \ GV).card : ℤ) + GV.card = LV.card := by exact_mod_cast hLV
        have hcC' : (XC.card : ℤ) + YC.card = GC.card := by exact_mod_cast hcC
        have hcV' : (XV.card : ℤ) + YV.card = GV.card := by exact_mod_cast hcV
        linarith
      exact_mod_cast this

end Grid

end SmallSetFlip
