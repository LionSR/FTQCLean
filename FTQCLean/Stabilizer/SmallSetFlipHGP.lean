/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SmallSetFlipLocal
import FTQCLean.Stabilizer.HGPDecoder

/-!
# The small-set-flip decoder of quantum expander codes

Leverrier, Tillich and Zémor proved that the hypergraph product of the code of a biregular
bipartite graph `G` with itself (a *quantum expander code*) is decoded by the small-set-flip
decoder against every adversarial error of weight less than
`w₀ = min (γ_A n_A, γ_B n_B) / (3 (1 + Δ_B))`, a constant fraction of the distance, when `G` is
`(γ_A, δ_A)`-left and `(γ_B, δ_B)`-right expanding with `δ_A, δ_B < 1/6` (LTZ, Theorem 1). This
file proves the theorem for the hypergraph product `CSSCode.hgp H₁ H₂` of two check matrices,
the setting of Tillich–Zémor which LTZ restrict to `H₁ = H₂` for ease of notation (LTZ, §2).

**Hypotheses** (`SmallSetFlip.IsLTZExpanding`). For the `Z`-errors of `CSSCode.hgp H₁ H₂`
(checked by `hgpHX H₁ H₂`, corrected by flips inside the `Z`-generators) the analysis uses the
columns (bits) of `H₁` and the rows (checks) of `H₂`: every column of `H₁` has weight `Δ₁`, every
row of `H₂` has weight `Δ₂`, every set of at most `m₁` columns of `H₁` has at least
`(1 - δ₁) Δ₁ |S|` neighbours, every set of at most `m₂` rows of `H₂` has at least
`(1 - δ₂) Δ₂ |S|` neighbours, `δ₁, δ₂ < 1/6`, every row of `H₁` and every column of `H₂` is
nonzero. For `H₁ = H₂ = H` the Tanner graph of `H` is `(Δ_A, Δ_B)`-biregular, `(m₁/n_A, δ₁)`-left
and `(m₂/n_B, δ₂)`-right expanding, which are LTZ's hypotheses.

**Statement.** Every `Z`-error `e` with `(1 + 3 max(Δ₁, Δ₂)) |e| ≤ min(m₁, m₂)` is corrected:
the decoder clears the syndrome, and its output differs from `e` by a `Z`-stabilizer. With
`m_i = γ_i n_i` and LTZ's convention `Δ_A ≤ Δ_B` (LTZ, §2), `max(Δ₁, Δ₂) = Δ_B`, and LTZ's
condition `|e| < w₀`, that is `3 (1 + Δ_B) |e| < min(γ_A n_A, γ_B n_B)`, implies ours, so LTZ's
Theorem 1 is the case `H₁ = H₂`.

**Scope restriction (adversarial errors):** this file states `Z`-errors; `X`-errors are in
`FTQCLean/Stabilizer/SmallSetFlipHGPDual.lean`. Neither the running time nor the local stochastic
analysis of Fawzi–Grospellier–Leverrier is formalized; recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, section BE-17.

**Proof** (LTZ, Appendices A–B). An error of weight at most `min(m₁, m₂)` with nonzero syndrome
is replaced by a minimum-weight representative `e'` of its coset (same syndrome). The projection
of the `V`-part of `e'` on the columns of `H₁` has a column `j₁` with many unique neighbours;
the projection of the part of the `C`-part of `e'` on these unique neighbours, on the rows of
`H₂`, has a row `i₂` with many unique neighbours. Inside the generator `(j₁, i₂)` the syndrome on
the grid of these unique neighbours is the sum of the errors on the two lines through each cell
(a *critical* generator, LTZ, Definition 1 and Lemma 4), so `SmallSetFlip.exists_local_flip`
gives a flip decreasing the syndrome weight by a third of its size (LTZ, Lemma 5). The generic
analysis `SmallSetFlip.add_decoder_mem_of_robust_of_colWeight` (LTZ, Lemma 6) finishes, with the
distance bound coming from expansion (LTZ, Proposition 3 and Corollary 1).

Source: A. Leverrier, J.-P. Tillich and G. Zémor, *Quantum expander codes*, arXiv:1504.00822,
Theorem 1; N. P. Breuckmann and J. N. Eberhardt, *Quantum low-density parity-check codes*,
arXiv:2103.06309v2, §4.1 (L504) and §6.3 (L776).

## Main definitions

* `SmallSetFlip.IsLTZExpanding`: the expansion hypotheses.
* `CSSCode.hgpFlips`: the vectors supported inside one `Z`-generator.

## Main statements

* `CSSCode.exists_flip_hgp`: robustness (LTZ, Lemma 5).
* `CSSCode.add_ssfDecoder_hgp`: the small-set-flip decoder corrects every `Z`-error of weight
  at most `min(m₁, m₂) / (1 + 3 max(Δ₁, Δ₂))` (LTZ, Theorem 1).
-/

open Finset Matrix

namespace SmallSetFlip

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **The expansion hypotheses of LTZ, Theorem 1**, for the `Z`-errors of `CSSCode.hgp H₁ H₂`
(arXiv:1504.00822, §2: biregularity, `(γ_A, δ_A)`-left and `(γ_B, δ_B)`-right expansion with
`δ < 1/6`, read on the columns of `H₁` and the rows of `H₂`; `m_i` plays the role of `γ_i n_i`). -/
structure IsLTZExpanding (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (Δ₁ Δ₂ m₁ m₂ : ℕ)
    (δ₁ δ₂ : ℝ) : Prop where
  /-- Every column (bit) of `H₁` has weight `Δ₁`. -/
  col_weight₁ : ∀ j, hammingNorm (H₁.col j) = Δ₁
  /-- Every row (check) of `H₂` has weight `Δ₂`. -/
  row_weight₂ : ∀ i, hammingNorm (H₂.row i) = Δ₂
  pos₁ : 0 < Δ₁
  pos₂ : 0 < Δ₂
  /-- Left expansion of `H₁`: sets of at most `m₁` bits have `(1 - δ₁) Δ₁ |S|` neighbours. -/
  expand₁ : IsVertexExpanding H₁ Δ₁ m₁ δ₁
  /-- Right expansion of `H₂`: sets of at most `m₂` checks have `(1 - δ₂) Δ₂ |S|` neighbours. -/
  expand₂ : IsVertexExpanding H₂ᵀ Δ₂ m₂ δ₂
  δ₁_lt : δ₁ < 1 / 6
  δ₂_lt : δ₂ < 1 / 6
  /-- Every check of `H₁` involves a bit. -/
  row_ne₁ : ∀ i, ∃ j, H₁ i j ≠ 0
  /-- Every bit of `H₂` is involved in a check. -/
  col_ne₂ : ∀ j, ∃ i, H₂ i j ≠ 0

/-- The `C`-lines of the generator `(j₁, ·)`: the checks of `H₁` on the bit `j₁`. -/
def lineC (H₁ : Matrix r₁ n₁ F2) (j₁ : n₁) : Finset r₁ := univ.filter fun i ↦ H₁ i j₁ ≠ 0

/-- The `V`-lines of the generator `(·, i₂)`: the bits of the check `i₂` of `H₂`. -/
def lineV (H₂ : Matrix r₂ n₂ F2) (i₂ : r₂) : Finset n₂ := univ.filter fun j ↦ H₂ i₂ j ≠ 0

/-- The vector supported on the `V`-qubits `(j₁, j₂)`, `j₂ ∈ A`, and the `C`-qubits `(i₁, i₂)`,
`i₁ ∈ B`, of the generator `(j₁, i₂)` (LTZ, arXiv:1504.00822, §3: a candidate flip `e₁`). -/
def lineVec (j₁ : n₁) (i₂ : r₂) (A : Finset n₂) (B : Finset r₁) :
    (n₁ × n₂) ⊕ (r₁ × r₂) → F2 :=
  Sum.elim (fun p ↦ if p.1 = j₁ ∧ p.2 ∈ A then 1 else 0)
    (fun p ↦ if p.2 = i₂ ∧ p.1 ∈ B then 1 else 0)

theorem hammingNorm_sumElim {α β : Type*} [Fintype α] [Fintype β] (f : α → F2)
    (g : β → F2) : hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

omit [Fintype r₁] [Fintype r₂] [DecidableEq r₁] [DecidableEq r₂] in
theorem hammingNorm_ite_left (j₁ : n₁) (A : Finset n₂) :
    hammingNorm (fun p : n₁ × n₂ ↦ if p.1 = j₁ ∧ p.2 ∈ A then (1 : F2) else 0) = A.card := by
  rw [hammingNorm, card_filter, Fintype.sum_prod_type, sum_eq_single j₁]
  · simp
  · intro b _ hb; simp [hb]
  · simp

omit [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] in
theorem hammingNorm_ite_right (i₂ : r₂) (B : Finset r₁) :
    hammingNorm (fun p : r₁ × r₂ ↦ if p.2 = i₂ ∧ p.1 ∈ B then (1 : F2) else 0) = B.card := by
  rw [hammingNorm, card_filter, Fintype.sum_prod_type_right, sum_eq_single i₂]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The weight of `lineVec j₁ i₂ A B` is `|A| + |B|`. -/
theorem hammingNorm_lineVec (j₁ : n₁) (i₂ : r₂) (A : Finset n₂) (B : Finset r₁) :
    hammingNorm (lineVec j₁ i₂ A B) = A.card + B.card := by
  rw [lineVec, hammingNorm_sumElim, hammingNorm_ite_left, hammingNorm_ite_right]

omit [DecidableEq n₁] [DecidableEq r₂] in
/-- The `X`-syndrome of a `Z`-error `e` at the check `(i₁, j₂)` of `CSSCode.hgp H₁ H₂`. -/
theorem hgpHX_mulVec_apply (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (i₁ : r₁) (j₂ : n₂) :
    (hgpHX H₁ H₂ *ᵥ e) (i₁, j₂) =
      ∑ j₁, H₁ i₁ j₁ * e (Sum.inl (j₁, j₂)) + ∑ i₂, e (Sum.inr (i₁, i₂)) * H₂ i₂ j₂ := by
  classical
  have := congrArg (fun M : Matrix r₁ n₂ F2 ↦ M i₁ j₂) (CSSCode.hgpSyndrome_eq H₁ H₂ e)
  simpa [Matrix.mul_apply, CSSCode.hgpVBlock, CSSCode.hgpCBlock] using this

/-- Flipping lines of a generator changes the syndrome by `flipSyn` (LTZ, arXiv:1504.00822,
Appendix B). -/
theorem hgpHX_mulVec_lineVec (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (j₁ : n₁) (i₂ : r₂)
    (A : Finset n₂) (B : Finset r₁) :
    hgpHX H₁ H₂ *ᵥ lineVec j₁ i₂ A B = flipSyn (lineC H₁ j₁) (lineV H₂ i₂) B A := by
  funext ⟨i₁, j₂⟩
  rw [hgpHX_mulVec_apply]
  have h1 : ∑ j, H₁ i₁ j * lineVec j₁ i₂ A B (Sum.inl (j, j₂)) =
      H₁ i₁ j₁ * (if j₂ ∈ A then 1 else 0) := by
    rw [sum_eq_single j₁ (fun j _ hj ↦ by simp [lineVec, hj]) (by simp)]
    simp [lineVec]
  have h2 : ∑ i, lineVec j₁ i₂ A B (Sum.inr (i₁, i)) * H₂ i j₂ =
      (if i₁ ∈ B then 1 else 0) * H₂ i₂ j₂ := by
    rw [sum_eq_single i₂ (fun i _ hi ↦ by simp [lineVec, hi]) (by simp)]
    simp [lineVec]
  rw [h1, h2]
  simp only [flipSyn, lineC, lineV, mem_filter, mem_univ, true_and]
  rcases F2.eq_zero_or_eq_one (H₁ i₁ j₁) with h | h <;>
    rcases F2.eq_zero_or_eq_one (H₂ i₂ j₂) with h' | h' <;> simp [h, h']

omit [Fintype n₁] [Fintype r₂] in
/-- The `Z`-generator `(j₁, i₂)` is the vector of all its lines. -/
theorem hgpHZ_row_eq_lineVec (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (j₁ : n₁)
    (i₂ : r₂) : (hgpHZ H₁ H₂).row (j₁, i₂) = lineVec j₁ i₂ (lineV H₂ i₂) (lineC H₁ j₁) := by
  funext q
  rcases q with ⟨j₁', j₂⟩ | ⟨i₁, i₂'⟩
  · simp only [Matrix.row_apply, hgpHZ_apply_inl, lineVec, Sum.elim_inl, lineV, mem_filter,
      mem_univ, true_and]
    by_cases hj : j₁' = j₁
    · subst hj
      rcases F2.eq_zero_or_eq_one (H₂ i₂ j₂) with h | h <;> simp [h]
    · simp [hj, Ne.symm hj]
  · simp only [Matrix.row_apply, hgpHZ_apply_inr, lineVec, Sum.elim_inr, lineC, mem_filter,
      mem_univ, true_and]
    by_cases hi : i₂' = i₂
    · subst hi
      rcases F2.eq_zero_or_eq_one (H₁ i₁ j₁) with h | h <;> simp [h]
    · simp [hi, Ne.symm hi]

/-- **A minimum-weight representative** of the coset of an error modulo the stabilizers (LTZ,
arXiv:1504.00822, Appendix B: "we may suppose that the error vector is in reduced form"). For
`H_X H_Zᵀ = 0` there is `e'` with the same syndrome as `ε`, `|e'| ≤ |ε|`, and no generator
lowers its weight. -/
theorem exists_reduced {ι ρX ρZ : Type*} [Fintype ι]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) (ε : ι → F2) :
    ∃ e' : ι → F2, HX *ᵥ e' = HX *ᵥ ε ∧ hammingNorm e' ≤ hammingNorm ε ∧
      ∀ g, hammingNorm e' ≤ hammingNorm (e' + HZ.row g) := by
  classical
  have hHX : ∀ v ∈ LinearCode.ofGenerator HZ, HX *ᵥ v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      ext i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h i) g
    | zero => exact mulVec_zero _
    | add x y _ _ hx hy => rw [mulVec_add, hx, hy, add_zero]
    | smul a x _ hx => rw [mulVec_smul, hx, smul_zero]
  obtain ⟨v, hv, hmin⟩ := exists_min_image
    ((univ : Finset (ι → F2)).filter (· ∈ LinearCode.ofGenerator HZ))
    (fun v ↦ hammingNorm (ε + v)) ⟨0, mem_filter.2 ⟨mem_univ _, zero_mem _⟩⟩
  have hv' := (mem_filter.1 hv).2
  refine ⟨ε + v, by rw [mulVec_add, hHX v hv', add_zero], ?_, fun g ↦ ?_⟩
  · simpa using hmin 0 (mem_filter.2 ⟨mem_univ _, zero_mem _⟩)
  · rw [add_assoc]
    exact hmin _ (mem_filter.2 ⟨mem_univ _,
      add_mem hv' (LinearCode.row_mem_ofGenerator HZ g)⟩)

omit [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂] in
theorem card_filter_inl_le (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    (univ.filter fun p : n₁ × n₂ ↦ e (Sum.inl p) ≠ 0).card ≤ hammingNorm e := by
  rw [hammingNorm, ← card_map ⟨Sum.inl, Sum.inl_injective⟩]
  refine card_le_card fun q hq ↦ ?_
  obtain ⟨p, hp, rfl⟩ := mem_map.1 hq
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩

omit [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂] in
theorem card_filter_inr_le (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    (univ.filter fun p : r₁ × r₂ ↦ e (Sum.inr p) ≠ 0).card ≤ hammingNorm e := by
  rw [hammingNorm, ← card_map ⟨Sum.inr, Sum.inr_injective⟩]
  refine card_le_card fun q hq ↦ ?_
  obtain ⟨p, hp, rfl⟩ := mem_map.1 hq
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩

omit [DecidableEq r₂] [DecidableEq n₂] [DecidableEq n₁] in
/-- **First half of the critical generator** (LTZ, arXiv:1504.00822, Appendix A). For a nonzero
error `e` of weight at most `m₁` there is a bit `j₁` of `H₁` and a set `G_C` of checks on `j₁`,
containing more than two thirds of them, such that no other bit of a check of `G_C` carries a
`V`-error in any column, and the error meets `j₁` or the rows `G_C`. -/
theorem exists_critical_left {H₁ : Matrix r₁ n₁ F2} {Δ₁ m₁ : ℕ} {δ₁ : ℝ}
    (hdeg : ∀ j, hammingNorm (H₁.col j) = Δ₁) (hΔ : 0 < Δ₁)
    (hexp : IsVertexExpanding H₁ Δ₁ m₁ δ₁) (hδ : δ₁ < 1 / 6) (hrow : ∀ i, ∃ j, H₁ i j ≠ 0)
    {e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (he : e ≠ 0) (hem : hammingNorm e ≤ m₁) :
    ∃ j₁ : n₁, ∃ GC : Finset r₁, GC ⊆ lineC H₁ j₁ ∧
      3 * (lineC H₁ j₁ \ GC).card < (lineC H₁ j₁).card ∧
      (∀ i₁ ∈ GC, ∀ j₁', j₁' ≠ j₁ → H₁ i₁ j₁' ≠ 0 → ∀ j₂, e (Sum.inl (j₁', j₂)) = 0) ∧
      ((∃ j₂, e (Sum.inl (j₁, j₂)) ≠ 0) ∨ ∃ i₁ ∈ GC, ∃ i₂, e (Sum.inr (i₁, i₂)) ≠ 0) := by
  classical
  set P : Finset n₁ := univ.filter fun j₁ ↦ ∃ j₂, e (Sum.inl (j₁, j₂)) ≠ 0 with hP
  have hPm : P.card ≤ m₁ := by
    refine le_trans ?_ (hem.trans' (card_filter_inl_le e))
    refine le_trans (card_le_card (t := (univ.filter fun p : n₁ × n₂ ↦
      e (Sum.inl p) ≠ 0).image Prod.fst) fun j₁ hj₁ ↦ ?_) card_image_le
    obtain ⟨j₂, hj₂⟩ := (mem_filter.1 hj₁).2
    exact mem_image.2 ⟨(j₁, j₂), mem_filter.2 ⟨mem_univ _, hj₂⟩, rfl⟩
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · -- no `V`-error: start from a `C`-error
    have hV : ∀ p, e (Sum.inl p) = 0 := by
      rintro ⟨j₁, j₂⟩
      by_contra h
      have : j₁ ∈ P := mem_filter.2 ⟨mem_univ _, j₂, h⟩
      simp [hPe] at this
    obtain ⟨q, hq⟩ := Function.ne_iff.1 he
    rcases q with p | ⟨i₁, i₂⟩
    · exact absurd (hV p) hq
    obtain ⟨j₁, hj₁⟩ := hrow i₁
    have hi₁ : i₁ ∈ lineC H₁ j₁ := mem_filter.2 ⟨mem_univ _, hj₁⟩
    refine ⟨j₁, lineC H₁ j₁, subset_rfl, ?_, fun _ _ _ _ _ j₂ ↦ hV _, ?_⟩
    · rw [sdiff_self, bot_eq_empty, card_empty, mul_zero]
      exact card_pos.2 ⟨i₁, hi₁⟩
    · exact Or.inr ⟨i₁, hi₁, i₂, hq⟩
  · obtain ⟨j₁, hj₁P, hj₁⟩ := exists_card_uniqueNbr_ge hdeg hexp hPne hPm
    refine ⟨j₁, uniqueNbr H₁ P j₁, fun i hi ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩,
      three_mul_card_sdiff_lt hdeg hΔ hδ hj₁, ?_, Or.inl (mem_filter.1 hj₁P).2⟩
    intro i₁ hi₁ j₁' hne hH j₂
    by_contra h
    exact hne (eq_of_mem_uniqueNbr hi₁ hj₁P (mem_filter.2 ⟨mem_univ _, j₂, h⟩) hH)

omit [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] in
/-- **Second half of the critical generator** (LTZ, arXiv:1504.00822, Appendix A). Given the
bit `j₁` and the rows `G_C`, there is a check `i₂` of `H₂` and a set `G_V` of its bits,
containing more than two thirds of them, such that no other check of a bit of `G_V` carries a
`C`-error in a row of `G_C`, and the error meets the generator `(j₁, i₂)` on its good lines. -/
theorem exists_critical_right {H₂ : Matrix r₂ n₂ F2} {Δ₂ m₂ : ℕ} {δ₂ : ℝ}
    (hdeg : ∀ i, hammingNorm (H₂.row i) = Δ₂) (hΔ : 0 < Δ₂)
    (hexp : IsVertexExpanding H₂ᵀ Δ₂ m₂ δ₂) (hδ : δ₂ < 1 / 6) (hcol : ∀ j, ∃ i, H₂ i j ≠ 0)
    {e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (hem : hammingNorm e ≤ m₂) (j₁ : n₁) (GC : Finset r₁)
    (hne : (∃ j₂, e (Sum.inl (j₁, j₂)) ≠ 0) ∨ ∃ i₁ ∈ GC, ∃ i₂, e (Sum.inr (i₁, i₂)) ≠ 0) :
    ∃ i₂ : r₂, ∃ GV : Finset n₂, GV ⊆ lineV H₂ i₂ ∧
      3 * (lineV H₂ i₂ \ GV).card < (lineV H₂ i₂).card ∧
      (∀ j₂ ∈ GV, ∀ i₂', i₂' ≠ i₂ → H₂ i₂' j₂ ≠ 0 → ∀ i₁ ∈ GC, e (Sum.inr (i₁, i₂')) = 0) ∧
      ((∃ j₂ ∈ GV, e (Sum.inl (j₁, j₂)) ≠ 0) ∨ ∃ i₁ ∈ GC, e (Sum.inr (i₁, i₂)) ≠ 0) := by
  classical
  have hdeg' : ∀ i, hammingNorm (H₂ᵀ.col i) = Δ₂ := hdeg
  set Q : Finset r₂ := univ.filter fun i₂ ↦ ∃ i₁ ∈ GC, e (Sum.inr (i₁, i₂)) ≠ 0 with hQ
  have hQm : Q.card ≤ m₂ := by
    refine le_trans ?_ (hem.trans' (card_filter_inr_le e))
    refine le_trans (card_le_card (t := (univ.filter fun p : r₁ × r₂ ↦
      e (Sum.inr p) ≠ 0).image Prod.snd) fun i₂ hi₂ ↦ ?_) card_image_le
    obtain ⟨i₁, -, hi₁⟩ := (mem_filter.1 hi₂).2
    exact mem_image.2 ⟨(i₁, i₂), mem_filter.2 ⟨mem_univ _, hi₁⟩, rfl⟩
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · have hC : ∀ i₁ ∈ GC, ∀ i₂, e (Sum.inr (i₁, i₂)) = 0 := by
      intro i₁ hi₁ i₂
      by_contra h
      have : i₂ ∈ Q := mem_filter.2 ⟨mem_univ _, i₁, hi₁, h⟩
      simp [hQe] at this
    obtain ⟨j₂, hj₂⟩ : ∃ j₂, e (Sum.inl (j₁, j₂)) ≠ 0 := by
      rcases hne with h | ⟨i₁, hi₁, i₂, h⟩
      · exact h
      · exact absurd (hC i₁ hi₁ i₂) h
    obtain ⟨i₂, hi₂⟩ := hcol j₂
    have hj₂L : j₂ ∈ lineV H₂ i₂ := mem_filter.2 ⟨mem_univ _, hi₂⟩
    refine ⟨i₂, lineV H₂ i₂, subset_rfl, ?_, fun _ _ i₂' _ _ i₁ hi₁ ↦ hC i₁ hi₁ i₂',
      Or.inl ⟨j₂, hj₂L, hj₂⟩⟩
    rw [sdiff_self, bot_eq_empty, card_empty, mul_zero]
    exact card_pos.2 ⟨j₂, hj₂L⟩
  · obtain ⟨i₂, hi₂Q, hi₂⟩ := exists_card_uniqueNbr_ge hdeg' hexp hQne hQm
    refine ⟨i₂, uniqueNbr H₂ᵀ Q i₂,
      fun j hj ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.1⟩,
      three_mul_card_sdiff_lt hdeg' hΔ hδ hi₂, ?_, ?_⟩
    · intro j₂ hj₂ i₂' hne' hH i₁ hi₁
      by_contra h
      exact hne' (eq_of_mem_uniqueNbr hj₂ hi₂Q (mem_filter.2 ⟨mem_univ _, i₁, hi₁, h⟩) hH)
    · obtain ⟨i₁, hi₁, h⟩ := (mem_filter.1 hi₂Q).2
      exact Or.inr ⟨i₁, hi₁, h⟩

end SmallSetFlip

namespace CSSCode

open SmallSetFlip

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

open Classical in
/-- **The candidate flips of the small-set-flip decoder** for the `Z`-errors of
`CSSCode.hgp H₁ H₂`: the vectors supported inside the support of one `Z`-generator (LTZ,
arXiv:1504.00822, §3: "the support of `e₁` is included in some generator `g_{ba}`"). -/
noncomputable def hgpFlips (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    Finset ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) :=
  univ.filter fun F ↦ ∃ g, ∀ q, F q ≠ 0 → hgpHZ H₁ H₂ g q ≠ 0

/-- A set of lines of the generator `(j₁, i₂)` is a candidate flip. -/
theorem lineVec_mem_hgpFlips {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {j₁ : n₁} {i₂ : r₂}
    {A : Finset n₂} {B : Finset r₁} (hA : A ⊆ lineV H₂ i₂) (hB : B ⊆ lineC H₁ j₁) :
    lineVec j₁ i₂ A B ∈ hgpFlips H₁ H₂ := by
  classical
  simp only [hgpFlips, mem_filter, mem_univ, true_and]
  refine ⟨(j₁, i₂), fun q hq ↦ ?_⟩
  have hrow := congrFun (hgpHZ_row_eq_lineVec H₁ H₂ j₁ i₂) q
  rw [Matrix.row_apply] at hrow
  rw [hrow]
  rcases q with ⟨a, b⟩ | ⟨a, b⟩
  · simp only [lineVec, Sum.elim_inl] at hq ⊢
    by_cases h : a = j₁ ∧ b ∈ A
    · simp [h.1, hA h.2]
    · simp [h] at hq
  · simp only [lineVec, Sum.elim_inr] at hq ⊢
    by_cases h : b = i₂ ∧ a ∈ B
    · simp [h.1, hB h.2]
    · simp [h] at hq

/-- **Robustness of quantum expander codes** (LTZ, arXiv:1504.00822, Lemma 5 with Lemma 4;
Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L504). Under the expansion hypotheses, every
`Z`-error `ε` of weight at most `min(m₁, m₂)` with nonzero syndrome admits a nonzero flip inside
one `Z`-generator that decreases the syndrome weight by at least a third of its size. -/
theorem exists_flip_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ : ℕ}
    {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂)
    (ε : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (hε : hammingNorm ε ≤ min m₁ m₂)
    (hs : hgpHX H₁ H₂ *ᵥ ε ≠ 0) :
    ∃ F ∈ hgpFlips H₁ H₂, F ≠ 0 ∧ hammingNorm F + 3 * hammingNorm (hgpHX H₁ H₂ *ᵥ (ε + F)) ≤
      3 * hammingNorm (hgpHX H₁ H₂ *ᵥ ε) := by
  obtain ⟨e', hsyn, hle, hmin⟩ := exists_reduced _ _ (hgpHX_mul_hgpHZ_transpose H₁ H₂) ε
  have he' : e' ≠ 0 := by
    rintro rfl
    rw [mulVec_zero] at hsyn
    exact hs hsyn.symm
  have hm₁ : hammingNorm e' ≤ m₁ := hle.trans (hε.trans (min_le_left _ _))
  have hm₂ : hammingNorm e' ≤ m₂ := hle.trans (hε.trans (min_le_right _ _))
  obtain ⟨j₁, GC, hGC, hχC, hVC, hne₁⟩ := exists_critical_left hL.col_weight₁ hL.pos₁
    hL.expand₁ hL.δ₁_lt hL.row_ne₁ he' hm₁
  obtain ⟨i₂, GV, hGV, hχV, hCV, hne₂⟩ := exists_critical_right hL.row_weight₂ hL.pos₂
    hL.expand₂ hL.δ₂_lt hL.col_ne₂ hm₂ j₁ GC hne₁
  set u : r₁ → F2 := fun i₁ ↦ e' (Sum.inr (i₁, i₂)) with hu
  set w : n₂ → F2 := fun j₂ ↦ e' (Sum.inl (j₁, j₂)) with hw
  -- the syndrome on the good grid is the sum of the errors on the two lines
  have hgrid : ∀ i₁ ∈ GC, ∀ j₂ ∈ GV, (hgpHX H₁ H₂ *ᵥ e') (i₁, j₂) = u i₁ + w j₂ := by
    intro i₁ hi₁ j₂ hj₂
    have hH₁ : H₁ i₁ j₁ = 1 := F2.eq_one_of_ne_zero (mem_filter.1 (hGC hi₁)).2
    have hH₂ : H₂ i₂ j₂ = 1 := F2.eq_one_of_ne_zero (mem_filter.1 (hGV hj₂)).2
    rw [hgpHX_mulVec_apply]
    have h1 : ∑ j, H₁ i₁ j * e' (Sum.inl (j, j₂)) = w j₂ := by
      rw [sum_eq_single j₁ (fun j _ hj ↦ ?_) (by simp), hH₁, one_mul]
      by_cases hH : H₁ i₁ j = 0
      · rw [hH, zero_mul]
      · rw [hVC i₁ hi₁ j hj hH j₂, mul_zero]
    have h2 : ∑ i, e' (Sum.inr (i₁, i)) * H₂ i j₂ = u i₁ := by
      rw [sum_eq_single i₂ (fun i _ hi ↦ ?_) (by simp), hH₂, mul_one]
      by_cases hH : H₂ i j₂ = 0
      · rw [hH, mul_zero]
      · rw [hCV j₂ hj₂ i hi hH i₁ hi₁, zero_mul]
    rw [h1, h2, add_comm]
  have hne : 0 < (GC.filter (u · ≠ 0)).card + (GV.filter (w · ≠ 0)).card := by
    rcases hne₂ with ⟨j₂, hj₂, h⟩ | ⟨i₁, hi₁, h⟩
    · have : 0 < (GV.filter (w · ≠ 0)).card := card_pos.2 ⟨j₂, mem_filter.2 ⟨hj₂, h⟩⟩
      omega
    · have : 0 < (GC.filter (u · ≠ 0)).card := card_pos.2 ⟨i₁, mem_filter.2 ⟨hi₁, h⟩⟩
      omega
  -- the error covers at most half of the generator
  have hred : 2 * ((GC.filter (u · ≠ 0)).card + (GV.filter (w · ≠ 0)).card) ≤
      (lineC H₁ j₁).card + (lineV H₂ i₂).card := by
    have hg := hmin (j₁, i₂)
    rw [hgpHZ_row_eq_lineVec] at hg
    have hid := SmallSetFlip.hammingNorm_add_add_two_mul e'
      (lineVec j₁ i₂ (lineV H₂ i₂) (lineC H₁ j₁))
    rw [hammingNorm_lineVec] at hid
    have hsub := card_le_card (s := univ.filter fun q ↦
        lineVec j₁ i₂ (GV.filter (w · ≠ 0)) (GC.filter (u · ≠ 0)) q ≠ 0)
      (t := univ.filter fun q ↦ e' q ≠ 0 ∧
        lineVec j₁ i₂ (lineV H₂ i₂) (lineC H₁ j₁) q ≠ 0) (by
      intro q hq
      have hq' := (mem_filter.1 hq).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases q with ⟨a, b⟩ | ⟨a, b⟩
      · simp only [lineVec, Sum.elim_inl] at hq' ⊢
        split_ifs at hq' with h
        · obtain ⟨rfl, hb⟩ := h
          obtain ⟨hbG, hbw⟩ := mem_filter.1 hb
          exact ⟨hbw, by simp [hGV hbG]⟩
        · exact absurd rfl hq'
      · simp only [lineVec, Sum.elim_inr] at hq' ⊢
        split_ifs at hq' with h
        · obtain ⟨rfl, ha⟩ := h
          obtain ⟨haG, hau⟩ := mem_filter.1 ha
          exact ⟨hau, by simp [hGC haG]⟩
        · exact absurd rfl hq')
    have hlv := hammingNorm_lineVec j₁ i₂ (GV.filter (w · ≠ 0)) (GC.filter (u · ≠ 0))
    rw [hammingNorm] at hlv
    omega
  obtain ⟨B, hB, A, hA, hpos, hineq⟩ :=
    exists_local_flip (hgpHX H₁ H₂ *ᵥ e') hGC hGV u w hgrid hχC hχV hne hred
  refine ⟨lineVec j₁ i₂ A B, lineVec_mem_hgpFlips hA hB, ?_, ?_⟩
  · intro h
    have := hammingNorm_lineVec j₁ i₂ A B
    rw [h, hammingNorm_zero] at this
    omega
  · rw [hammingNorm_lineVec, mulVec_add, ← hsyn, hgpHX_mulVec_lineVec]
    omega

/-- **The small-set-flip decoder corrects adversarial errors on quantum expander codes**
(Leverrier–Tillich–Zémor, arXiv:1504.00822, Theorem 1, for the `Z`-errors of the hypergraph
product of two check matrices; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L504 and §6.3,
L776). Under the expansion hypotheses `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂`, every `Z`-error
`e` with `(1 + 3 max(Δ₁, Δ₂)) |e| ≤ min(m₁, m₂)` is corrected by the small-set-flip decoder: the
residual `e + D(H_X e)` has zero syndrome and is a `Z`-stabilizer. With `m_i = ⌊γ_i n_i⌋` and
`H₁ = H₂`, this covers LTZ's bound `|e| < min(γ_A n_A, γ_B n_B) / (3 (1 + Δ_B))`. -/
theorem add_ssfDecoder_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ : ℕ}
    {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂)
    (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (he : (1 + 3 * max Δ₁ Δ₂) * hammingNorm e ≤ min m₁ m₂) :
    hgpHX H₁ H₂ *ᵥ (e + decoder (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (hgpHX H₁ H₂ *ᵥ e)) = 0 ∧
      e + decoder (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (hgpHX H₁ H₂ *ᵥ e) ∈
        (CSSCode.hgp H₁ H₂).C_Z := by
  have hdeg₂ : ∀ i, hammingNorm (H₂ᵀ.col i) = Δ₂ := hL.row_weight₂
  have hδ₁ : δ₁ < 1 / 2 := by linarith [hL.δ₁_lt]
  have hδ₂ : δ₂ < 1 / 2 := by linarith [hL.δ₂_lt]
  -- the distance bound from expansion (LTZ, Proposition 3 and Corollary 1)
  have hZ : (CSSCode.hgp H₁ H₂).ZDistGE (min m₁ m₂ + 1) := by
    rw [← CSSCode.le_zDistance_iff]
    refine le_trans ?_ (CSSCode.min_minDist_le_zDistance_hgp H₁ H₂)
    refine le_min ?_ ?_
    · rw [LinearCode.natCast_le_minDist_iff]
      intro x hx hx0
      by_contra hlt
      exact hx0 (eq_zero_of_mulVec_eq_zero hL.col_weight₁ hL.pos₁ hL.expand₁ hδ₁
        (LinearCode.mem_ofCheck.1 hx) (by omega))
    · rw [LinearCode.natCast_le_minDist_iff]
      intro x hx hx0
      by_contra hlt
      exact hx0 (eq_zero_of_mulVec_eq_zero hdeg₂ hL.pos₂ hL.expand₂ hδ₂
        (LinearCode.mem_ofCheck.1 hx) (by omega))
  rw [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hZ
  refine add_decoder_mem_of_robust_of_colWeight (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
    (LinearCode.ofGenerator (hgpHZ H₁ H₂) : Set _) (exists_flip_hgp hL)
    (fun ε hε h0 ↦ hZ ε h0 (by omega)) ?_ e he
  rintro (⟨j₁, j₂⟩ | ⟨i₁, i₂⟩)
  · have h := hammingNorm_col_hgpHX_inl H₁ H₂ j₁ j₂
    rw [hL.col_weight₁] at h
    exact h.le.trans (le_max_left _ _)
  · have h := hammingNorm_col_hgpHX_inr H₁ H₂ i₁ i₂
    rw [hL.row_weight₂] at h
    exact h.le.trans (le_max_right _ _)

end CSSCode
