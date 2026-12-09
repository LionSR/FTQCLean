/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SmallSetFlipHGP

/-!
# The small-set-flip decoder of quantum expander codes with noisy syndromes

Fawzi, Grospellier and Leverrier showed that the small-set-flip decoder of a quantum expander
code tolerates errors on the syndrome: run on the syndrome `σ = H e + D` of a data error `e` read
with a syndrome error `D`, it leaves a residual error equivalent, modulo the stabilizers, to an
error of weight at most `c₀ |D|`, as long as the data error and the residual are small
(FGL, arXiv:1808.03821, §3.2, Proposition `prop:error_qubits_syn`, Lemma `lem:robust` and
Corollary `coro:error_qubits_syn`). This file proves the adversarial form of this statement for
the `Z`-errors of the hypergraph product `CSSCode.hgp H₁ H₂` of two expanding check matrices.

**The argument** (FGL, proof of `prop:error_qubits_syn`). Weigh an error `e` by
`N(e) = Δ₁ |e_V| + Δ₂ |e_C|` (FGL's normalized weight `‖e‖`, scaled by `Δ₁ Δ₂`), and let `e₀` be
of minimal `N`-weight in its coset. Peel `e₀` by critical generators: each step removes from the
current error `e_i ⊆ e₀` the error lines `F_i ⊆ e_i` of a critical generator. The syndrome of
`F_i` has weight at least `N(F_i) / 2`, and removing `F_i` decreases the syndrome weight by at
least `|H F_i| - 4 δ N(F_i)` (`CSSCode.exists_subflip_hgp`, FGL's revisited Lemma 8 of LTZ).
Summing over the steps gives `(1 - 8δ) N(e₀) ≤ 2 |H e₀|` (robustness) and
`∑ |H F_i| ≤ |H e₀| + 4 δ N(e₀)` (near-disjointness of the `H F_i`). When the decoder stops on
`σ = H e₀ + D`, no `F_i` decreases `|σ|`, so `2 |σ ∧ H F_i| ≤ |H F_i|` for every `i`, while
`∑ |σ ∧ H F_i| ≥ |σ ∧ H e₀| ≥ |H e₀| - |D|`. Together, `(1 - 16 δ) N(e₀) ≤ 4 |D|`.

The weight of the run is controlled by the weight `Δ₁ + Δ₂` of the flips: every step lowers the
syndrome weight by at least one and flips at most `Δ₁ + Δ₂` qubits
(`SmallSetFlip.hammingNorm_decoder_le`).

**Decoder.** The decoder is `SmallSetFlip.decoder` of LTZ (apply a flip of maximal ratio while
some flip decreases the syndrome weight), not FGL's variant with the threshold
`Δ(σ, F) ≥ β |σ(F)|`. Only the stopping condition is used, so the statement holds for any
choice among the improving flips; FGL's constant `c₀ = 4 / (d_A (β₁ - β))`, `β₁ = 1 - 16 δ`,
is the bound here at `β = 0` with `d_A = min(Δ₁, Δ₂)`.

**Scope restriction (adversarial, Z-errors):** the source's Theorem `thm:correction` is for local
stochastic noise and is proved from this adversarial statement by a percolation argument, which
is not formalized; only `Z`-errors are stated. FGL's size condition `|e ⊕ ê| ≤ γ₀ √n` on the
residual is replaced by an explicit bound on the data error and the observed syndrome. Recorded in
`docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex`.

Source: O. Fawzi, A. Grospellier and A. Leverrier, *Constant overhead quantum fault-tolerance
with quantum expander codes*, arXiv:1808.03821, §3.2; A. Leverrier, J.-P. Tillich and G. Zémor,
*Quantum expander codes*, arXiv:1504.00822, Lemmas 4–5; used for single-shot hypergraph-product
codes in Q. Xu et al., arXiv:2308.08648, SI §II.

## Main statements

* `SmallSetFlip.hammingNorm_decoder_le`, `SmallSetFlip.le_hammingNorm_add_decoder`: the output
  weight and the stopping condition of the decoder.
* `CSSCode.exists_subflip_hgp`: removing the error lines of a critical generator.
* `CSSCode.peel_hgp`: the peeling sums.
* `CSSCode.robust_hgp`: `(1 - 8 δ) N(e) ≤ 2 |H e|` for `N`-reduced errors (FGL, `lem:robust`).
* `CSSCode.exists_residual_hgp`: the residual of the decoder on a noisy syndrome is equivalent
  to an error of weight at most `4 |D| / ((1 - 16 δ) min(Δ₁, Δ₂))`
  (FGL, `coro:error_qubits_syn`).
-/

open Finset Matrix

namespace SmallSetFlip

/-! ### The run of the decoder -/

section Run

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- **The weight of the decoder's output** (FGL, arXiv:1808.03821, §3.2, the execution support
of Algorithm 2). If every flip has weight at most `M`, the output on the syndrome `s` has weight
at most `M |s|`: every step lowers the syndrome weight by at least one. -/
theorem hammingNorm_decoder_le (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) {M : ℕ}
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M) (s : ρ → F2) :
    hammingNorm (decoder H 𝓕 s) ≤ M * hammingNorm s := by
  induction hn : hammingNorm s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h : (improving H 𝓕 s).Nonempty
    · rw [decoder_of_nonempty H 𝓕 s h]
      have hlt := hammingNorm_add_best_lt H 𝓕 s h
      rw [hn] at hlt
      have h1 := ih _ hlt _ rfl
      have h2 := hM _ (mem_filter.1 (best_mem H 𝓕 s h)).1
      have h3 : M * (hammingNorm (s + H *ᵥ best H 𝓕 s h) + 1) ≤ M * n :=
        Nat.mul_le_mul_left _ hlt
      refine (hammingNorm_add_le _ _).trans ?_
      rw [mul_add, mul_one] at h3
      omega
    · rw [decoder, dite_eq_right_of_eq_false (eq_false h), hammingNorm_zero]
      exact Nat.zero_le _

/-- **The stopping condition** (LTZ, arXiv:1504.00822, §3; FGL, arXiv:1808.03821, §3.2,
"the while loop condition is not satisfied for `σ_f`"). When the decoder stops, no flip of `𝓕`
decreases the weight of the final syndrome `s + H D(s)`. -/
theorem le_hammingNorm_add_decoder (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2) :
    ∀ F ∈ 𝓕, hammingNorm (s + H *ᵥ decoder H 𝓕 s) ≤
      hammingNorm (s + H *ᵥ decoder H 𝓕 s + H *ᵥ F) := by
  induction hn : hammingNorm s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h : (improving H 𝓕 s).Nonempty
    · have hlt := hammingNorm_add_best_lt H 𝓕 s h
      rw [hn] at hlt
      rw [decoder_of_nonempty H 𝓕 s h, mulVec_add, ← add_assoc]
      exact ih _ hlt _ rfl
    · intro F hF
      rw [decoder, dite_eq_right_of_eq_false (eq_false h), mulVec_zero, add_zero]
      by_contra hlt
      exact h ⟨F, mem_filter.2 ⟨hF, not_le.1 hlt⟩⟩

end Run

/-! ### Weighted weights and common supports -/

section Weighted

variable {ι : Type*} [Fintype ι]

/-- The **weighted weight** `∑_{q ∈ supp e} w q` (FGL, arXiv:1808.03821, §3.2: the normalized
weight `‖E‖ = |E ∩ A²| / d_B + |E ∩ B²| / d_A`, scaled to integers). -/
def wNorm (w : ι → ℕ) (e : ι → F2) : ℕ := ∑ q, if e q ≠ 0 then w q else 0

/-- The weighted weight of the common support of `a` and `b`. -/
def wMeet (w : ι → ℕ) (a b : ι → F2) : ℕ := ∑ q, if a q ≠ 0 ∧ b q ≠ 0 then w q else 0

/-- The size of the common support of two vectors (FGL, arXiv:1808.03821, §3.2: `|σ ∩ σ_X(F)|`).
-/
def meet (a b : ι → F2) : ℕ := (univ.filter fun q ↦ a q ≠ 0 ∧ b q ≠ 0).card

/-- `N(a + b) + 2 N(a ∧ b) = N(a) + N(b)` (FGL, arXiv:1808.03821, §3.2,
`‖E₁ ⊕ E₂‖ = ‖E₁‖ + ‖E₂‖ - 2 ‖E₁ ∩ E₂‖`). -/
theorem wNorm_add_add_two_mul (w : ι → ℕ) (a b : ι → F2) :
    wNorm w (a + b) + 2 * wMeet w a b = wNorm w a + wNorm w b := by
  simp only [wNorm, wMeet, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.add_apply]
  rcases F2.eq_zero_or_eq_one (a q) with h | h <;> rcases F2.eq_zero_or_eq_one (b q) with h' | h' <;>
    simp [h, h', show (1 : F2) + 1 = 0 from rfl, two_mul]

/-- The weighted weight is `0` on `0`. -/
@[simp] theorem wNorm_zero (w : ι → ℕ) : wNorm w 0 = 0 := by simp [wNorm]

/-- A vector supported inside the common support of `a` and `b` has weighted weight at most that
of the common support. -/
theorem wNorm_le_wMeet {w : ι → ℕ} {F a b : ι → F2} (h : ∀ q, F q ≠ 0 → a q ≠ 0 ∧ b q ≠ 0) :
    wNorm w F ≤ wMeet w a b := by
  refine sum_le_sum fun q _ ↦ ?_
  by_cases hF : F q ≠ 0
  · simp [hF, h q hF]
  · simp [hF]

/-- **Subsets of reduced errors are reduced** (FGL, arXiv:1808.03821, §3.2, Lemma
`lem:subset reduced`): if `a ⊆ b` and adding `x` does not lower the weighted weight of `b`, then
it does not lower that of `a`. -/
theorem wNorm_le_wNorm_add_of_subset {w : ι → ℕ} {a b x : ι → F2}
    (hab : ∀ q, a q ≠ 0 → b q ≠ 0) (hb : wNorm w b ≤ wNorm w (b + x)) :
    wNorm w a ≤ wNorm w (a + x) := by
  have h1 := wNorm_add_add_two_mul w a x
  have h2 := wNorm_add_add_two_mul w b x
  have h3 : wMeet w a x ≤ wMeet w b x := by
    refine sum_le_sum fun q _ ↦ ?_
    by_cases ha : a q ≠ 0 ∧ x q ≠ 0
    · simp [ha, hab q ha.1]
    · simp [ha]
  omega

/-- Removing a sub-vector: if `F ⊆ e`, then `N(e + F) + N(F) = N(e)`. -/
theorem wNorm_add_of_subset {w : ι → ℕ} {e F : ι → F2} (hF : ∀ q, F q ≠ 0 → e q ≠ 0) :
    wNorm w (e + F) + wNorm w F = wNorm w e := by
  have h1 := wNorm_add_add_two_mul w e F
  have h2 : wMeet w e F = wNorm w F := by
    refine sum_congr rfl fun q _ ↦ ?_
    by_cases h : F q ≠ 0
    · simp [h, hF q h]
    · simp [h]
  omega

omit [Fintype ι] in
/-- If `F ⊆ e`, then `e + F ⊆ e`. -/
theorem add_subset_of_subset {e F : ι → F2} (hF : ∀ q, F q ≠ 0 → e q ≠ 0) (q : ι)
    (h : (e + F) q ≠ 0) : e q ≠ 0 := by
  intro he
  have : F q = 0 := by
    by_contra hF'
    exact hF q hF' he
  simp [he, this] at h

/-- If `F ⊆ e`, then `|e + F| ≤ |e|`. -/
theorem hammingNorm_add_le_of_subset {e F : ι → F2} (hF : ∀ q, F q ≠ 0 → e q ≠ 0) :
    hammingNorm (e + F) ≤ hammingNorm e :=
  card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _,
    add_subset_of_subset hF q (mem_filter.1 hq).2⟩

/-- Weighted and plain weights: `w_min |e| ≤ N(e)`. -/
theorem mul_hammingNorm_le_wNorm {w : ι → ℕ} {a : ℕ} (hw : ∀ q, a ≤ w q) (e : ι → F2) :
    a * hammingNorm e ≤ wNorm w e := by
  rw [hammingNorm, card_filter, mul_sum]
  refine sum_le_sum fun q _ ↦ ?_
  by_cases h : e q ≠ 0
  · simp [h, hw q]
  · simp [h]

/-- Weighted and plain weights: `N(e) ≤ w_max |e|`. -/
theorem wNorm_le_mul_hammingNorm {w : ι → ℕ} {a : ℕ} (hw : ∀ q, w q ≤ a) (e : ι → F2) :
    wNorm w e ≤ a * hammingNorm e := by
  rw [hammingNorm, card_filter, mul_sum]
  refine sum_le_sum fun q _ ↦ ?_
  by_cases h : e q ≠ 0
  · simp [h, hw q]
  · simp [h]

/-- The common support of `s` with a sum is covered by the common supports with the summands
(FGL, arXiv:1808.03821, §3.2: `S ≥ |σ ∩ σ_X(E)|`). -/
theorem meet_add_le (s t₁ t₂ : ι → F2) : meet s (t₁ + t₂) ≤ meet s t₁ + meet s t₂ := by
  classical
  refine (card_le_card fun q hq ↦ ?_).trans (card_union_le _ _)
  obtain ⟨-, hs, ht⟩ := mem_filter.1 hq
  by_cases h₁ : t₁ q ≠ 0
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hs, h₁⟩)
  · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, hs, ?_⟩)
    intro h₂
    exact ht (by simp [not_not.1 h₁, h₂])

/-- `|x| ≤ |(x + D) ∧ x| + |D|` (FGL, arXiv:1808.03821, §3.2:
`|(σ_X(E) ⊕ D) ∩ σ_X(E)| = |σ_X(E)| - |D ∩ σ_X(E)|`). -/
theorem hammingNorm_le_meet_add (x D : ι → F2) :
    hammingNorm x ≤ meet (x + D) x + hammingNorm D := by
  classical
  refine (card_le_card fun q hq ↦ ?_).trans (card_union_le _ _)
  have hx := (mem_filter.1 hq).2
  by_cases hD : D q ≠ 0
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hD⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by simpa [not_not.1 hD] using hx, hx⟩)

/-- A flip that does not decrease `|s|` meets `s` on at most half of its syndrome (FGL,
arXiv:1808.03821, §3.2, `Δ(σ, F) = 2 |σ ∩ σ_X(F)| - |σ_X(F)|`). -/
theorem two_mul_meet_le {s t : ι → F2} (h : hammingNorm s ≤ hammingNorm (s + t)) :
    2 * meet s t ≤ hammingNorm t := by
  have := hammingNorm_add_add_two_mul s t
  rw [← meet] at this
  omega

end Weighted

/-! ### The syndrome of a flip of lines -/

section Lines

variable {R N : Type*} [Fintype R] [Fintype N] [DecidableEq R] [DecidableEq N]

/-- **The syndrome weight of a flip of lines** (FGL, arXiv:1808.03821, §3.2, proof of the
revisited Lemma 8: `|σ_X(F)| = |x_a| (|x̄_b| + |χ_b|) + |x_b| (|x̄_a| + |χ_a|)`). Flipping the
`C`-lines `B ⊆ L_C` and the `V`-lines `A ⊆ L_V` of a generator changes the syndrome on
`|B| |L_V \ A| + |L_C \ B| |A|` cells. -/
theorem hammingNorm_flipSyn {LC B : Finset R} {LV A : Finset N} (hB : B ⊆ LC) (hA : A ⊆ LV) :
    hammingNorm (flipSyn LC LV B A) = B.card * (LV \ A).card + (LC \ B).card * A.card := by
  have hsupp : (univ.filter fun p ↦ flipSyn LC LV B A p ≠ 0) =
      B ×ˢ (LV \ A) ∪ (LC \ B) ×ˢ A := by
    ext ⟨i, j⟩
    rw [mem_filter]
    have hA' : j ∈ A → j ∈ LV := fun h ↦ hA h
    have hB' : i ∈ B → i ∈ LC := fun h ↦ hB h
    simp only [flipSyn, mem_univ, true_and, mem_union, mem_product, mem_sdiff]
    by_cases hi : i ∈ LC <;> by_cases hj : j ∈ LV <;> by_cases hiB : i ∈ B <;>
      by_cases hjA : j ∈ A <;>
      simp_all [show (1 : F2) + 1 = 0 from rfl]
  rw [hammingNorm, hsupp, card_union_of_disjoint, card_product, card_product]
  rw [disjoint_left]
  rintro ⟨i, j⟩ h1 h2
  exact (mem_sdiff.1 (mem_product.1 h2).1).2 (mem_product.1 h1).1

end Lines

/-! ### Sharp critical generators -/

section Critical

variable {R N : Type*} [Fintype R] [DecidableEq R]

/-- **The non-unique neighbours of a good column** (LTZ, arXiv:1504.00822, Definition 1:
`|χ| ≤ 2 δ Δ`). If every column of `M` has weight `Δ` and `j` has at least `(1 - 2δ) Δ`
unique neighbours, at most `2 δ Δ` of its neighbours are not unique. -/
theorem card_sdiff_uniqueNbr_le [DecidableEq N] {M : Matrix R N F2} {Δ : ℕ} {δ : ℝ}
    {S : Finset N} {j : N} (hdeg : ∀ j, hammingNorm (M.col j) = Δ)
    (hj : (1 - 2 * δ) * Δ ≤ (uniqueNbr M S j).card) :
    (((univ.filter fun i ↦ M i j ≠ 0) \ uniqueNbr M S j).card : ℝ) ≤ 2 * δ * Δ := by
  have hsub : uniqueNbr M S j ⊆ univ.filter fun i ↦ M i j ≠ 0 :=
    fun i hi ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩
  have hsd := card_sdiff_add_card_eq_card hsub
  have hΔj : (univ.filter fun i ↦ M i j ≠ 0).card = Δ := hdeg j
  rw [hΔj] at hsd
  have hsd' : (((univ.filter fun i ↦ M i j ≠ 0) \ uniqueNbr M S j).card : ℝ) +
      (uniqueNbr M S j).card = Δ := by exact_mod_cast hsd
  linarith

end Critical

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

omit [DecidableEq r₂] [DecidableEq n₂] [DecidableEq n₁] in
/-- **First half of a critical generator, with the sharp bound** (LTZ, arXiv:1504.00822,
Appendix A; FGL, arXiv:1808.03821, §3.2: `‖χ_b‖ ≤ 2δ`). As
`SmallSetFlip.exists_critical_left`, with at most `2 δ₁ Δ₁` bad `C`-lines. -/
theorem exists_critical_left_sharp {H₁ : Matrix r₁ n₁ F2} {Δ₁ m₁ : ℕ} {δ₁ : ℝ}
    (hdeg : ∀ j, hammingNorm (H₁.col j) = Δ₁) (hδ0 : 0 ≤ δ₁)
    (hexp : IsVertexExpanding H₁ Δ₁ m₁ δ₁) (hrow : ∀ i, ∃ j, H₁ i j ≠ 0)
    {e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (he : e ≠ 0) (hem : hammingNorm e ≤ m₁) :
    ∃ j₁ : n₁, ∃ GC : Finset r₁, GC ⊆ lineC H₁ j₁ ∧
      ((lineC H₁ j₁ \ GC).card : ℝ) ≤ 2 * δ₁ * Δ₁ ∧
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
  · have hV : ∀ p, e (Sum.inl p) = 0 := by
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
    · rw [sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero]
      positivity
    · exact Or.inr ⟨i₁, hi₁, i₂, hq⟩
  · obtain ⟨j₁, hj₁P, hj₁⟩ := exists_card_uniqueNbr_ge hdeg hexp hPne hPm
    refine ⟨j₁, uniqueNbr H₁ P j₁, fun i hi ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩,
      card_sdiff_uniqueNbr_le hdeg hj₁, ?_, Or.inl (mem_filter.1 hj₁P).2⟩
    intro i₁ hi₁ j₁' hne hH j₂
    by_contra h
    exact hne (eq_of_mem_uniqueNbr hi₁ hj₁P (mem_filter.2 ⟨mem_univ _, j₂, h⟩) hH)

omit [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] in
/-- **Second half of a critical generator, with the sharp bound** (LTZ, arXiv:1504.00822,
Appendix A; FGL, arXiv:1808.03821, §3.2: `‖χ_a‖ ≤ 2δ`). As
`SmallSetFlip.exists_critical_right`, with at most `2 δ₂ Δ₂` bad `V`-lines. -/
theorem exists_critical_right_sharp {H₂ : Matrix r₂ n₂ F2} {Δ₂ m₂ : ℕ} {δ₂ : ℝ}
    (hdeg : ∀ i, hammingNorm (H₂.row i) = Δ₂) (hδ0 : 0 ≤ δ₂)
    (hexp : IsVertexExpanding H₂ᵀ Δ₂ m₂ δ₂) (hcol : ∀ j, ∃ i, H₂ i j ≠ 0)
    {e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (hem : hammingNorm e ≤ m₂) (j₁ : n₁) (GC : Finset r₁)
    (hne : (∃ j₂, e (Sum.inl (j₁, j₂)) ≠ 0) ∨ ∃ i₁ ∈ GC, ∃ i₂, e (Sum.inr (i₁, i₂)) ≠ 0) :
    ∃ i₂ : r₂, ∃ GV : Finset n₂, GV ⊆ lineV H₂ i₂ ∧
      ((lineV H₂ i₂ \ GV).card : ℝ) ≤ 2 * δ₂ * Δ₂ ∧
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
    rw [sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨i₂, hi₂Q, hi₂⟩ := exists_card_uniqueNbr_ge hdeg' hexp hQne hQm
    refine ⟨i₂, uniqueNbr H₂ᵀ Q i₂,
      fun j hj ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.1⟩,
      card_sdiff_uniqueNbr_le hdeg' hi₂, ?_, ?_⟩
    · intro j₂ hj₂ i₂' hne' hH i₁ hi₁
      by_contra h
      exact hne' (eq_of_mem_uniqueNbr hj₂ hi₂Q (mem_filter.2 ⟨mem_univ _, i₁, hi₁, h⟩) hH)
    · obtain ⟨i₁, hi₁, h⟩ := (mem_filter.1 hi₂Q).2
      exact Or.inr ⟨i₁, hi₁, h⟩

end SmallSetFlip

namespace CSSCode

open SmallSetFlip

/-- **The weights of FGL's normalized weight** on the qubits of a hypergraph product, scaled by
`Δ₁ Δ₂` (FGL, arXiv:1808.03821, §3.2: `‖E‖ = |E ∩ A²| / d_B + |E ∩ B²| / d_A`): weight `Δ₁` on
the `V`-qubits and `Δ₂` on the `C`-qubits, so that a generator, with `Δ₂` `V`-qubits and `Δ₁`
`C`-qubits, has weighted weight `2 Δ₁ Δ₂`. -/
def hgpWeight {α β : Type*} (Δ₁ Δ₂ : ℕ) : α ⊕ β → ℕ := Sum.elim (fun _ ↦ Δ₁) (fun _ ↦ Δ₂)

theorem sum_ite_ne_zero {κ : Type*} [Fintype κ] (f : κ → F2) (c : ℕ) :
    ∑ p, (if f p ≠ 0 then c else 0) = c * hammingNorm f := by
  rw [hammingNorm, card_filter, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- The weighted weight of a hypergraph-product error is `Δ₁ |e_V| + Δ₂ |e_C|`. -/
theorem wNorm_hgpWeight {α β : Type*} [Fintype α] [Fintype β] (Δ₁ Δ₂ : ℕ) (e : α ⊕ β → F2) :
    wNorm (hgpWeight Δ₁ Δ₂) e =
      Δ₁ * hammingNorm (fun p ↦ e (Sum.inl p)) + Δ₂ * hammingNorm (fun p ↦ e (Sum.inr p)) := by
  rw [wNorm, Fintype.sum_sum_type]
  simp only [hgpWeight, Sum.elim_inl, Sum.elim_inr]
  rw [sum_ite_ne_zero (fun p ↦ e (Sum.inl p)), sum_ite_ne_zero (fun p ↦ e (Sum.inr p))]

theorem min_le_hgpWeight {α β : Type*} (Δ₁ Δ₂ : ℕ) (q : α ⊕ β) :
    min Δ₁ Δ₂ ≤ hgpWeight Δ₁ Δ₂ q := by
  rcases q with q | q
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem hgpWeight_le_max {α β : Type*} (Δ₁ Δ₂ : ℕ) (q : α ⊕ β) :
    hgpWeight Δ₁ Δ₂ q ≤ max Δ₁ Δ₂ := by
  rcases q with q | q
  · exact le_max_left _ _
  · exact le_max_right _ _

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

omit [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂] in
/-- The weighted weight of a flip of lines of the generator `(j₁, i₂)`. -/
theorem wNorm_lineVec [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂] (Δ₁ Δ₂ : ℕ)
    (j₁ : n₁) (i₂ : r₂) (A : Finset n₂) (B : Finset r₁) :
    wNorm (hgpWeight Δ₁ Δ₂) (lineVec j₁ i₂ A B) = Δ₁ * A.card + Δ₂ * B.card := by
  rw [wNorm_hgpWeight]
  rw [show (fun p ↦ lineVec j₁ i₂ A B (Sum.inl p)) =
      fun p : n₁ × n₂ ↦ if p.1 = j₁ ∧ p.2 ∈ A then (1 : F2) else 0 from rfl,
    show (fun p ↦ lineVec j₁ i₂ A B (Sum.inr p)) =
      fun p : r₁ × r₂ ↦ if p.2 = i₂ ∧ p.1 ∈ B then (1 : F2) else 0 from rfl,
    hammingNorm_ite_left, hammingNorm_ite_right]

/-- The `X`-syndrome of a `Z`-stabilizer vanishes. -/
theorem hgpHX_mulVec_eq_zero_of_mem (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    {v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (hv : v ∈ LinearCode.ofGenerator (hgpHZ H₁ H₂)) :
    hgpHX H₁ H₂ *ᵥ v = 0 := by
  classical
  have h := hgpHX_mul_hgpHZ_transpose H₁ H₂
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h i) g
  | zero => exact mulVec_zero _
  | add x y _ _ hx hy => rw [mulVec_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mulVec_smul, hx, smul_zero]

/-- **The flips have weight at most `Δ₁ + Δ₂`**, the weight of a `Z`-generator (FGL,
arXiv:1808.03821, §3.2: "the weight of the stabilizer generators is `d_A + d_B`"). -/
theorem hammingNorm_le_of_mem_hgpFlips {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ : ℕ} (hc : ∀ j, hammingNorm (H₁.col j) = Δ₁) (hr : ∀ i, hammingNorm (H₂.row i) = Δ₂)
    {F : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (hF : F ∈ hgpFlips H₁ H₂) :
    hammingNorm F ≤ Δ₁ + Δ₂ := by
  classical
  simp only [hgpFlips, mem_filter, mem_univ, true_and] at hF
  obtain ⟨⟨j₁, i₂⟩, hg⟩ := hF
  have hrow := hgpHZ_row_eq_lineVec H₁ H₂ j₁ i₂
  have hle : hammingNorm F ≤ hammingNorm ((hgpHZ H₁ H₂).row (j₁, i₂)) :=
    card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _, hg q (mem_filter.1 hq).2⟩
  rw [hrow, hammingNorm_lineVec] at hle
  have h1 : (lineV H₂ i₂).card = Δ₂ := hr i₂
  have h2 : (lineC H₁ j₁).card = Δ₁ := hc j₁
  omega

/-- **Removing the error lines of a critical generator** (FGL, arXiv:1808.03821, §3.2, Lemma
"Lemma 8 of LTZ revisited"; LTZ, arXiv:1504.00822, Lemmas 4–5). Let `e ≠ 0` have weight at most
`min(m₁, m₂)` and be reduced for the weighted weight `N` against every `Z`-generator. Then there
is a flip `F` inside one `Z`-generator with `F ⊆ e`, `N(F) > 0`, `N(F) ≤ 2 |H F|` (FGL (i):
`|σ_X(F)| ≥ ½ d_A d_B ‖F‖`) and `|H (e + F)| + |H F| ≤ |H e| + 4 δ N(F)` (FGL (ii):
`Δ(σ_X(E), F) ≥ |σ_X(F)| - 4 δ d_A d_B ‖F‖`). -/
theorem exists_subflip_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ : ℕ}
    {δ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hδ0 : 0 ≤ δ)
    {e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (he : e ≠ 0) (hem : hammingNorm e ≤ min m₁ m₂)
    (hred : ∀ g, wNorm (hgpWeight Δ₁ Δ₂) e ≤
      wNorm (hgpWeight Δ₁ Δ₂) (e + (hgpHZ H₁ H₂).row g)) :
    ∃ F ∈ hgpFlips H₁ H₂, (∀ q, F q ≠ 0 → e q ≠ 0) ∧ 0 < wNorm (hgpWeight Δ₁ Δ₂) F ∧
      wNorm (hgpWeight Δ₁ Δ₂) F ≤ 2 * hammingNorm (hgpHX H₁ H₂ *ᵥ F) ∧
      (hammingNorm (hgpHX H₁ H₂ *ᵥ (e + F)) : ℝ) + hammingNorm (hgpHX H₁ H₂ *ᵥ F) ≤
        hammingNorm (hgpHX H₁ H₂ *ᵥ e) + 4 * δ * wNorm (hgpWeight Δ₁ Δ₂) F := by
  have hm₁ : hammingNorm e ≤ m₁ := hem.trans (min_le_left _ _)
  have hm₂ : hammingNorm e ≤ m₂ := hem.trans (min_le_right _ _)
  obtain ⟨j₁, GC, hGC, hχC, hVC, hne₁⟩ := exists_critical_left_sharp hL.col_weight₁ hδ0
    hL.expand₁ hL.row_ne₁ he hm₁
  obtain ⟨i₂, GV, hGV, hχV, hCV, hne₂⟩ := exists_critical_right_sharp hL.row_weight₂ hδ0
    hL.expand₂ hL.col_ne₂ hm₂ j₁ GC hne₁
  set u : r₁ → F2 := fun i₁ ↦ e (Sum.inr (i₁, i₂)) with hu
  set w : n₂ → F2 := fun j₂ ↦ e (Sum.inl (j₁, j₂)) with hw
  -- the syndrome on the good grid is the sum of the errors on the two lines
  have hgrid : ∀ i₁ ∈ GC, ∀ j₂ ∈ GV, (hgpHX H₁ H₂ *ᵥ e) (i₁, j₂) = u i₁ + w j₂ := by
    intro i₁ hi₁ j₂ hj₂
    have hH₁ : H₁ i₁ j₁ = 1 := F2.eq_one_of_ne_zero (mem_filter.1 (hGC hi₁)).2
    have hH₂ : H₂ i₂ j₂ = 1 := F2.eq_one_of_ne_zero (mem_filter.1 (hGV hj₂)).2
    rw [hgpHX_mulVec_apply]
    have h1 : ∑ j, H₁ i₁ j * e (Sum.inl (j, j₂)) = w j₂ := by
      rw [sum_eq_single j₁ (fun j _ hj ↦ ?_) (by simp), hH₁, one_mul]
      by_cases hH : H₁ i₁ j = 0
      · rw [hH, zero_mul]
      · rw [hVC i₁ hi₁ j hj hH j₂, mul_zero]
    have h2 : ∑ i, e (Sum.inr (i₁, i)) * H₂ i j₂ = u i₁ := by
      rw [sum_eq_single i₂ (fun i _ hi ↦ ?_) (by simp), hH₂, mul_one]
      by_cases hH : H₂ i j₂ = 0
      · rw [hH, mul_zero]
      · rw [hCV j₂ hj₂ i hi hH i₁ hi₁, zero_mul]
    rw [h1, h2, add_comm]
  set XC := GC.filter (u · ≠ 0)
  set YC := GC.filter (fun i ↦ ¬ u i ≠ 0)
  set XV := GV.filter (w · ≠ 0)
  set YV := GV.filter (fun j ↦ ¬ w j ≠ 0)
  have hXC : XC ⊆ lineC H₁ j₁ := (filter_subset _ _).trans hGC
  have hYC : YC ⊆ lineC H₁ j₁ := (filter_subset _ _).trans hGC
  have hXV : XV ⊆ lineV H₂ i₂ := (filter_subset _ _).trans hGV
  have hYV : YV ⊆ lineV H₂ i₂ := (filter_subset _ _).trans hGV
  have hdC : Disjoint XC YC := disjoint_filter_filter_not _ _ _
  have hdV : Disjoint XV YV := disjoint_filter_filter_not _ _ _
  have hUC : XC ∪ YC = GC := filter_union_filter_not_eq _ _
  have hUV : XV ∪ YV = GV := filter_union_filter_not_eq _ _
  have hcC : XC.card + YC.card = GC.card := card_filter_add_card_filter_not _
  have hcV : XV.card + YV.card = GV.card := card_filter_add_card_filter_not _
  have hLC := card_sdiff_add_card_eq_card hGC
  have hLV := card_sdiff_add_card_eq_card hGV
  have hLCc : (lineC H₁ j₁).card = Δ₁ := hL.col_weight₁ j₁
  have hLVc : (lineV H₂ i₂).card = Δ₂ := hL.row_weight₂ i₂
  have hXCs := card_sdiff_add_card_eq_card hXC
  have hXVs := card_sdiff_add_card_eq_card hXV
  have one_of {a : F2} (h : a ≠ 0) : a = 1 := F2.eq_one_of_ne_zero h
  have zero_of {a : F2} (h : ¬ a ≠ 0) : a = 0 := not_not.1 h
  have g₁ : ∀ i ∈ XC, ∀ j ∈ YV, (hgpHX H₁ H₂ *ᵥ e) (i, j) ≠ 0 := by
    intro i hi j hj
    obtain ⟨hiG, hiu⟩ := mem_filter.1 hi
    obtain ⟨hjG, hjw⟩ := mem_filter.1 hj
    rw [hgrid i hiG j hjG, one_of hiu, zero_of hjw]
    decide
  have g₂ : ∀ i ∈ YC, ∀ j ∈ XV, (hgpHX H₁ H₂ *ᵥ e) (i, j) ≠ 0 := by
    intro i hi j hj
    obtain ⟨hiG, hiu⟩ := mem_filter.1 hi
    obtain ⟨hjG, hjw⟩ := mem_filter.1 hj
    rw [hgrid i hiG j hjG, zero_of hiu, one_of hjw]
    decide
  have d₁ := le_sub_hammingNorm_flipSyn (hgpHX H₁ H₂ *ᵥ e) hXC hXV hYC hYV hdC hdV g₁ g₂
  rw [hUC, hUV] at d₁
  -- the flip of the error lines
  set F := lineVec j₁ i₂ XV XC with hFdef
  have hFmem : F ∈ hgpFlips H₁ H₂ := lineVec_mem_hgpFlips hXV hXC
  have hFe : ∀ q, F q ≠ 0 → e q ≠ 0 := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) hq
    · simp only [hFdef, lineVec, Sum.elim_inl] at hq
      split_ifs at hq with h
      · obtain ⟨rfl, hb⟩ := h
        exact (mem_filter.1 hb).2
      · exact absurd rfl hq
    · simp only [hFdef, lineVec, Sum.elim_inr] at hq
      split_ifs at hq with h
      · obtain ⟨rfl, ha⟩ := h
        exact (mem_filter.1 ha).2
      · exact absurd rfl hq
  have hFg : ∀ q, F q ≠ 0 → (hgpHZ H₁ H₂).row (j₁, i₂) q ≠ 0 := by
    rw [hgpHZ_row_eq_lineVec]
    rintro (⟨a, b⟩ | ⟨a, b⟩) hq
    · simp only [hFdef, lineVec, Sum.elim_inl] at hq ⊢
      split_ifs at hq with h
      · obtain ⟨rfl, hb⟩ := h
        simp [hXV hb]
      · exact absurd rfl hq
    · simp only [hFdef, lineVec, Sum.elim_inr] at hq ⊢
      split_ifs at hq with h
      · obtain ⟨rfl, ha⟩ := h
        simp [hXC ha]
      · exact absurd rfl hq
  have hwF : wNorm (hgpWeight Δ₁ Δ₂) F = Δ₁ * XV.card + Δ₂ * XC.card := wNorm_lineVec _ _ _ _ _ _
  have hwg : wNorm (hgpWeight Δ₁ Δ₂) ((hgpHZ H₁ H₂).row (j₁, i₂)) = Δ₁ * Δ₂ + Δ₂ * Δ₁ := by
    rw [hgpHZ_row_eq_lineVec, wNorm_lineVec, hLVc, hLCc]
  -- reducedness against the generator `(j₁, i₂)`: the error lines cover at most half of it
  have hlines : Δ₁ * XV.card + Δ₂ * XC.card ≤ Δ₁ * Δ₂ := by
    have h1 := wNorm_add_add_two_mul (hgpWeight Δ₁ Δ₂) e ((hgpHZ H₁ H₂).row (j₁, i₂))
    have h2 := wNorm_le_wMeet (w := hgpWeight Δ₁ Δ₂) (fun q hq ↦ ⟨hFe q hq, hFg q hq⟩)
    have h3 := hred (j₁, i₂)
    rw [hwF] at h2
    rw [hwg, mul_comm Δ₂ Δ₁] at h1
    omega
  have htF : hgpHX H₁ H₂ *ᵥ F = flipSyn (lineC H₁ j₁) (lineV H₂ i₂) XC XV :=
    hgpHX_mulVec_lineVec H₁ H₂ j₁ i₂ XV XC
  have hHF : hammingNorm (hgpHX H₁ H₂ *ᵥ F) =
      XC.card * (lineV H₂ i₂ \ XV).card + (lineC H₁ j₁ \ XC).card * XV.card := by
    rw [htF, hammingNorm_flipSyn hXC hXV]
  have hpos₁ := hL.pos₁
  have hpos₂ := hL.pos₂
  refine ⟨F, hFmem, hFe, ?_, ?_, ?_⟩
  · rw [hwF]
    rcases hne₂ with ⟨j₂, hj₂, h⟩ | ⟨i₁, hi₁, h⟩
    · have : 0 < XV.card := card_pos.2 ⟨j₂, mem_filter.2 ⟨hj₂, h⟩⟩
      have := Nat.mul_pos hpos₁ this
      omega
    · have : 0 < XC.card := card_pos.2 ⟨i₁, mem_filter.2 ⟨hi₁, h⟩⟩
      have := Nat.mul_pos hpos₂ this
      omega
  · -- `N(F) ≤ 2 |H F|`, from `4 a b ≤ Δ₁ a + Δ₂ b` when `Δ₁ a + Δ₂ b ≤ Δ₁ Δ₂`
    rw [hwF, hHF]
    have ha : ((lineV H₂ i₂ \ XV).card : ℝ) = Δ₂ - XV.card := by
      have : ((lineV H₂ i₂ \ XV).card : ℝ) + XV.card = Δ₂ := by exact_mod_cast hXVs.trans hLVc
      linarith
    have hb : ((lineC H₁ j₁ \ XC).card : ℝ) = Δ₁ - XC.card := by
      have : ((lineC H₁ j₁ \ XC).card : ℝ) + XC.card = Δ₁ := by exact_mod_cast hXCs.trans hLCc
      linarith
    have hl : (Δ₁ : ℝ) * XV.card + Δ₂ * XC.card ≤ Δ₁ * Δ₂ := by exact_mod_cast hlines
    have hP : (0 : ℝ) < Δ₁ * Δ₂ := by positivity
    have k1 : ((Δ₁ : ℝ) * XV.card + Δ₂ * XC.card) ^ 2 ≤
        ((Δ₁ : ℝ) * XV.card + Δ₂ * XC.card) * (Δ₁ * Δ₂) :=
      by rw [sq]; exact mul_le_mul_of_nonneg_left hl (by positivity)
    have k2 : 4 * ((Δ₁ : ℝ) * XV.card) * (Δ₂ * XC.card) ≤
        ((Δ₁ : ℝ) * XV.card + Δ₂ * XC.card) ^ 2 := by
      nlinarith [sq_nonneg ((Δ₁ : ℝ) * XV.card - Δ₂ * XC.card)]
    have k3 : (Δ₁ * Δ₂ : ℝ) * (4 * XV.card * XC.card) ≤
        (Δ₁ * Δ₂ : ℝ) * (Δ₁ * XV.card + Δ₂ * XC.card) := by nlinarith
    have k4 := le_of_mul_le_mul_left k3 hP
    have : ((Δ₁ * XV.card + Δ₂ * XC.card : ℕ) : ℝ) ≤
        ((2 * (XC.card * (lineV H₂ i₂ \ XV).card + (lineC H₁ j₁ \ XC).card * XV.card) : ℕ) :
          ℝ) := by
      push_cast
      rw [ha, hb]
      nlinarith
    exact_mod_cast this
  · -- the decrease of the syndrome weight
    rw [hwF, hHF, mulVec_add, htF]
    have hYV' : (YV.card : ℝ) = Δ₂ - (lineV H₂ i₂ \ GV).card - XV.card := by
      have h1 : (XV.card : ℝ) + YV.card = GV.card := by exact_mod_cast hcV
      have h2 : ((lineV H₂ i₂ \ GV).card : ℝ) + GV.card = Δ₂ := by exact_mod_cast hLV.trans hLVc
      linarith
    have hYC' : (YC.card : ℝ) = Δ₁ - (lineC H₁ j₁ \ GC).card - XC.card := by
      have h1 : (XC.card : ℝ) + YC.card = GC.card := by exact_mod_cast hcC
      have h2 : ((lineC H₁ j₁ \ GC).card : ℝ) + GC.card = Δ₁ := by exact_mod_cast hLC.trans hLCc
      linarith
    have ha : ((lineV H₂ i₂ \ XV).card : ℝ) = Δ₂ - XV.card := by
      have : ((lineV H₂ i₂ \ XV).card : ℝ) + XV.card = Δ₂ := by exact_mod_cast hXVs.trans hLVc
      linarith
    have hb : ((lineC H₁ j₁ \ XC).card : ℝ) = Δ₁ - XC.card := by
      have : ((lineC H₁ j₁ \ XC).card : ℝ) + XC.card = Δ₁ := by exact_mod_cast hXCs.trans hLCc
      linarith
    have d₁' : ((XC.card : ℝ) * YV.card + YC.card * XV.card) -
        (XC.card * (lineV H₂ i₂ \ GV).card + (lineC H₁ j₁ \ GC).card * XV.card) ≤
        (hammingNorm (hgpHX H₁ H₂ *ᵥ e) : ℝ) -
          hammingNorm (hgpHX H₁ H₂ *ᵥ e + flipSyn (lineC H₁ j₁) (lineV H₂ i₂) XC XV) := by
      have := d₁
      push_cast at this
      exact_mod_cast this
    rw [hYV', hYC'] at d₁'
    push_cast
    rw [ha, hb]
    have hx0 : (0 : ℝ) ≤ XC.card := by positivity
    have hv0 : (0 : ℝ) ≤ XV.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hχV hx0, mul_le_mul_of_nonneg_left hχC hv0]

end CSSCode
