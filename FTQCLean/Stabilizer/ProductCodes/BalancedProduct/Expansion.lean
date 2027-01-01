/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.BalancedProduct.CayleyHalfEdges

/-!
# Expansion of the Cayley Tanner matrix from a spectral bound

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.4, L584–585; arXiv:2012.09271, §§IV–VI) build
their codes from the Tanner code of a Cayley graph of `G` with a local code, and derive the
distance from the spectral gap of the graph. `BalancedProductCodes.le_distance_beCode` gives the
distance once the Tanner matrix `T` of the Cayley multigraph and its transpose are small-set
expanding. This file proves that expansion from a spectral bound on the Cayley adjacency matrix,
by the Sipser–Spielman argument run over the half-edges of the multigraph (loops, repeated and
involutive generators allowed), with explicit constants, and closes the conditional chain.

With `Δ = 2 |J|`, spectral bound `lam ≥ 0` (`Matrix.IsSpectralBound (cayleyAdj t) lam`), local
code `ker h` of distance `d ≥ 1`, and dual local code (the span of the `r` independent rows of
`h`) of distance `d'`:

* `isExpanding_tannerMatrix_cayley`: `T` is `(α, (d - lam - α Δ² / d) / d²)`-expanding. A set
  `X` of at most `α |G| |J|` edges has few vertices meeting it in at least `d` half-edges (the
  mixing lemma bounds the half-edges inside them); every other vertex meeting `X` sees a nonzero
  local word of weight below `d`, hence a violated check.
* `isExpanding_tannerMatrix_cayley_transpose`: `Tᵀ` is `(α, (d' - lam - α Δ r) / r)`-expanding:
  the vertices `W` carrying a nonzero syndrome vector each emit at least `d'` nonzero half-edges,
  and those whose other end leaves `W` give distinct nonzero entries of `Tᵀ y`.
* `le_distance_beCode_of_isSpectralBound`: if `lam + α Δ² / d < d` and `lam + α Δ r < d'`,
  the code has distance at least `⌈γ |H|⌉` with `γ = min(α/2, αβ/4, α min(β, 1)/(4w))`,
  `β = cayleyTannerBeta Δ lam α d d' r > 0`, `w = 2 max(|J|, r)`;
  `le_distance_beCode_of_isSpectralBound'` chooses `α = cayleyTannerAlpha Δ lam d d' r`, so the
  constant depends only on `Δ`, `lam`, `d`, `d'`, `r` whenever `lam < min(d, d')`.

Combined with `card_sub_mul_card_le_numLogical_beCode` (`(|J| - r)|G| ≤ k |H|`) this gives
`k d ≥ c n` for a constant `c`; the bound on `d` is linear in `|H|`, and since `k ∈ Θ(n / |H|)`
no choice of `|H|` makes it the `Ω(n^{3/5})` of arXiv:2012.09271, §VI, which needs a finer
argument.

**Scope restriction (spectral bound and size of `H`):** the spectral bound is a hypothesis;
the Ramanujan property of the Lubotzky–Phillips–Sarnak graphs (quoted in the source) is not
proved, and the `Ω(n^{3/5})` bound is not derived.

## Main statements

* `isExpanding_tannerMatrix_cayley`, `isExpanding_tannerMatrix_cayley_transpose`.
* `le_distance_beCode_of_isSpectralBound`, `le_distance_beCode_of_isSpectralBound'`.
-/

open Finset Matrix LiftedExpander LiftedExpanderBound

namespace BalancedProductCodes

/-! ### Sipser–Spielman expansion of the Cayley Tanner matrix -/

section TannerExpansion

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {J : Type} [Fintype J] [DecidableEq J]
  {r : ℕ}

/-- Every column of the Cayley Tanner matrix has weight at most `2r`: an edge has two ends
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1085). -/
theorem colWeightLe_tannerMatrix_cayley (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) :
    (tannerMatrix (cayleyEdge t) h).ColWeightLe (2 * r) := by
  intro e
  refine (card_le_card (t := ({e.1, t e.2 * e.1} : Finset G) ×ˢ univ) ?_).trans ?_
  · intro p hp
    have hp' := (mem_filter.1 hp).2
    simp only [col, transpose_apply, tannerMatrix, Matrix.of_apply] at hp'
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
    refine mem_product.2 ⟨?_, mem_univ _⟩
    obtain ⟨x, j⟩ := e
    cases k with
    | inl k =>
      simp only [cayleyEdge, Prod.mk.injEq] at hk
      simp [hk.1.1]
    | inr k =>
      simp only [cayleyEdge, Prod.mk.injEq] at hk
      obtain ⟨⟨h1, rfl⟩, -⟩ := hk
      simp [← h1]
  · rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    have h2 : #({e.1, t e.2 * e.1} : Finset G) ≤ 2 := card_le_two
    rw [mul_comm 2 r]
    exact Nat.mul_le_mul_left _ h2

/-- **Vertices of small nonzero local weight carry a violated check** (Sipser–Spielman;
Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585): if every nonzero codeword of the local
code `ker h` has weight at least `d`, the vertices whose local view has weight in `(0, d)` number
at most the weight of the syndrome. -/
theorem card_light_le_hammingNorm (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {d : ℕ}
    (hloc : ∀ y : J ⊕ J → F2, h *ᵥ y = 0 → y ≠ 0 → d ≤ hammingNorm y) (f : G × J → F2) :
    #{v | 0 < hammingNorm (fun k ↦ f (cayleyEdge t v k)) ∧
        hammingNorm (fun k ↦ f (cayleyEdge t v k)) < d} ≤
      hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) := by
  have hex : ∀ v ∈ (univ.filter fun v ↦ 0 < hammingNorm (fun k ↦ f (cayleyEdge t v k)) ∧
        hammingNorm (fun k ↦ f (cayleyEdge t v k)) < d),
      ∃ i, (tannerMatrix (cayleyEdge t) h *ᵥ f) (v, i) ≠ 0 := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    by_contra hne
    push Not at hne
    have h0 : h *ᵥ (fun k ↦ f (cayleyEdge t v k)) = 0 := by
      funext i
      rw [← tannerMatrix_mulVec_apply]
      exact hne i
    have := hloc _ h0 (hammingNorm_pos_iff.1 hv.1)
    omega
  rw [hammingNorm]
  refine (card_le_card ?_).trans (card_image_le (f := Prod.fst))
  intro v hv
  obtain ⟨i, hi⟩ := hex v hv
  exact mem_image.2 ⟨(v, i), by simpa using hi, rfl⟩

/-- **Sipser–Spielman count for the Cayley Tanner matrix** (Sipser–Spielman 1996; Panteleev–
Kalachev, arXiv:2012.04068v2, §IV.B; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585).
Let the Cayley adjacency matrix have spectral bound `lam ≥ 0`, let every nonzero codeword of the
local code `ker h` have weight at least `d ≥ 1`, and let `|f| ≤ α |G| |J|`. With `Δ = 2 |J|`,
`(d - lam - α Δ² / d) |f| ≤ d (d - 1) |T f|`. -/
theorem mul_hammingNorm_le_tannerMatrix_cayley (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {lam : ℝ} (hlam : 0 ≤ lam) (hspec : (cayleyAdj t).IsSpectralBound lam) {d : ℕ} (hd : 0 < d)
    (hloc : ∀ y : J ⊕ J → F2, h *ᵥ y = 0 → y ≠ 0 → d ≤ hammingNorm y) {α : ℝ} (hα : 0 ≤ α)
    (f : G × J → F2) (hf : (hammingNorm f : ℝ) ≤ α * Fintype.card (G × J)) :
    (d - lam - α * (2 * Fintype.card J) ^ 2 / d) * hammingNorm f ≤
      d * (d - 1) * hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) := by
  set deg : G → ℕ := fun v ↦ hammingNorm (fun k ↦ f (cayleyEdge t v k)) with hdeg
  set S : Finset G := univ.filter fun v ↦ d ≤ deg v with hSdef
  set L : Finset G := univ.filter fun v ↦ 0 < deg v ∧ deg v < d with hLdef
  have hsum : ∑ v, deg v = 2 * hammingNorm f := sum_localWeight t f
  have hsplit : ∑ v ∈ S, deg v + ∑ v ∈ Sᶜ, deg v = ∑ v, deg v := sum_add_sum_compl S deg
  have hS : #S * d ≤ ∑ v ∈ S, deg v := by
    have := Finset.card_nsmul_le_sum S deg d fun v hv ↦ (mem_filter.1 hv).2
    simpa using this
  have hbd : ∑ v ∈ S, deg v ≤ ∑ v ∈ S, #{k | cayleyOther t v k ∈ S} + ∑ v ∈ Sᶜ, deg v :=
    sum_localWeight_le t f S
  have hL : ∑ v ∈ Sᶜ, deg v + #L ≤ #L * d := by
    have hsub : L ⊆ Sᶜ := fun v hv ↦ by
      simp only [hLdef, hSdef, mem_filter, mem_univ, true_and, mem_compl] at hv ⊢
      omega
    rw [← Finset.sum_subset hsub fun v hv hvL ↦ by
      simp only [hLdef, hSdef, mem_filter, mem_univ, true_and, mem_compl, not_and,
        not_lt] at hv hvL
      omega]
    have := Finset.sum_le_card_nsmul L (fun v ↦ deg v + 1) d fun v hv ↦ by
      simp only [hLdef, mem_filter, mem_univ, true_and] at hv
      omega
    simpa [Finset.sum_add_distrib] using this
  have hLT : #L ≤ hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) :=
    card_light_le_hammingNorm t h hloc f
  have hmix := sum_card_within_le t hlam hspec S
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Fintype.card_prod, Nat.cast_mul] at hf
  set DS := ∑ v ∈ S, deg v
  set DC := ∑ v ∈ Sᶜ, deg v
  set W := ∑ u ∈ S, #{k | cayleyOther t u k ∈ S}
  have r1 : (DS : ℝ) + DC = 2 * (hammingNorm f : ℝ) := by exact_mod_cast hsplit.trans hsum
  have r2 : (#S : ℝ) * d ≤ DS := by exact_mod_cast hS
  have r3 : (DS : ℝ) ≤ W + DC := by exact_mod_cast hbd
  have r4 : (DC : ℝ) + #L ≤ #L * d := by exact_mod_cast hL
  have r5 : (#L : ℝ) ≤ hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) := by exact_mod_cast hLT
  have hs0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdc0 : (0 : ℝ) ≤ DC := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ #L := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  generalize (hammingNorm f : ℝ) = a at *
  generalize (hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) : ℝ) = m at *
  generalize (Fintype.card G : ℝ) = n at *
  generalize (Fintype.card J : ℝ) = Jc at *
  generalize (#S : ℝ) = s at *
  generalize (#L : ℝ) = l at *
  generalize (W : ℝ) = w at *
  generalize (DS : ℝ) = ds at *
  generalize (DC : ℝ) = dc at *
  generalize (d : ℝ) = dd at *
  set q : ℝ := α * (2 * Jc) ^ 2 / dd with hq
  -- `Δ |S| ≤ q n`
  have e1 : 2 * Jc * s ≤ q * n := by
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ hdR]
    have : s * dd ≤ 2 * (α * (n * Jc)) := by linarith
    nlinarith
  have e2 : 2 * Jc * s ^ 2 / n ≤ q * s := by
    rw [div_le_iff₀ hn]
    nlinarith
  have hq0 : 0 ≤ q := by positivity
  have e3 : w ≤ (q + lam) * s := by nlinarith
  have e4 : dd * w ≤ (q + lam) * (2 * a) := by
    have : (q + lam) * (s * dd) ≤ (q + lam) * (2 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have e5 : dd * (dd - 1) * l ≤ dd * (dd - 1) * m :=
    mul_le_mul_of_nonneg_left r5 (by nlinarith)
  nlinarith

/-- **The Cayley Tanner matrix is small-set expanding** (Sipser–Spielman 1996; Panteleev–Kalachev,
arXiv:2012.04068v2, §IV.B; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585): under the
hypotheses of `mul_hammingNorm_le_tannerMatrix_cayley`, the Tanner matrix `T` of the Cayley
multigraph is `(α, β)`-expanding with `β = (d - lam - α Δ² / d) / d²`, `Δ = 2 |J|`. -/
theorem isExpanding_tannerMatrix_cayley (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {lam : ℝ} (hlam : 0 ≤ lam) (hspec : (cayleyAdj t).IsSpectralBound lam) {d : ℕ} (hd : 0 < d)
    (hloc : ∀ y : J ⊕ J → F2, h *ᵥ y = 0 → y ≠ 0 → d ≤ hammingNorm y) {α : ℝ} (hα : 0 ≤ α) :
    IsExpanding (tannerMatrix (cayleyEdge t) h) α
      ((d - lam - α * (2 * Fintype.card J) ^ 2 / d) / d ^ 2) := by
  intro f hf
  have key := mul_hammingNorm_le_tannerMatrix_cayley t h hlam hspec hd hloc hα f hf
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : (0 : ℝ) ≤ hammingNorm f := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) := Nat.cast_nonneg _
  set c : ℝ := d - lam - α * (2 * Fintype.card J) ^ 2 / d
  rcases le_or_gt c 0 with hc | hc
  · have : c / d ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- **The transposed Cayley Tanner matrix at an edge** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§4.4, L584–585): its value at the edge of the half-edge `p` is the sum of the local dual
codewords `hᵀ y_v` at the two half-edges of that edge. -/
theorem tannerMatrix_cayley_transpose_mulVec_apply (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    (y : G × Fin r → F2) (p : G × (J ⊕ J)) :
    ((tannerMatrix (cayleyEdge t) h)ᵀ *ᵥ y) (cayleyEdge t p.1 p.2) =
      (hᵀ *ᵥ fun i ↦ y (p.1, i)) p.2 +
        (hᵀ *ᵥ fun i ↦ y ((halfEdgeSwap t p).1, i)) (halfEdgeSwap t p).2 := by
  rw [tannerMatrix_transpose_mulVec_apply, ← Fintype.sum_prod_type' (f := fun v j ↦
    if cayleyEdge t v j = cayleyEdge t p.1 p.2 then (hᵀ *ᵥ fun i ↦ y (v, i)) j else 0)]
  rw [Fintype.sum_eq_add p (halfEdgeSwap t p) (halfEdgeSwap_ne t p).symm]
  · simp only [halfEdgeSwap_apply, cayleyEdge_cayleyOther, ite_true]
  · intro q hq
    split_ifs with hq'
    · rcases (cayleyEdge_eq_iff t).1 hq' with h1 | h1
      · exact absurd h1 hq.1
      · exact absurd h1 hq.2
    · rfl

/-- **Sipser–Spielman count for the transposed Cayley Tanner matrix** (Sipser–Spielman 1996;
Panteleev–Kalachev, arXiv:2012.04068v2, §IV.B; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L584–585). Let the Cayley adjacency matrix have spectral bound `lam ≥ 0`, let `hᵀ z` have weight
at least `d'` for every nonzero `z` (the rows of `h` are independent and span a code of distance
`d'`), and let `|y| ≤ α r |G|`. With `Δ = 2 |J|`, `(d' - lam - α Δ r) |y| ≤ r |Tᵀ y|`. -/
theorem mul_hammingNorm_le_tannerMatrix_cayley_transpose (t : J → G)
    (h : Matrix (Fin r) (J ⊕ J) F2) {lam : ℝ} (hlam : 0 ≤ lam)
    (hspec : (cayleyAdj t).IsSpectralBound lam) {d' : ℕ}
    (hdual : ∀ z : Fin r → F2, z ≠ 0 → d' ≤ hammingNorm (hᵀ *ᵥ z)) {α : ℝ}
    (y : G × Fin r → F2) (hy : (hammingNorm y : ℝ) ≤ α * Fintype.card (G × Fin r)) :
    (d' - lam - α * (2 * Fintype.card J) * r) * hammingNorm y ≤
      r * hammingNorm ((tannerMatrix (cayleyEdge t) h)ᵀ *ᵥ y) := by
  set c : G → J ⊕ J → F2 := fun v ↦ hᵀ *ᵥ fun i ↦ y (v, i) with hc
  set W : Finset G := univ.filter fun v ↦ (fun i ↦ y (v, i)) ≠ 0 with hWdef
  have hzero : ∀ v, v ∉ W → c v = 0 := by
    intro v hv
    simp only [hWdef, mem_filter, mem_univ, true_and, not_not] at hv
    simp [hc, hv]
  set B : Finset (G × (J ⊕ J)) :=
    univ.filter fun p ↦ p.1 ∈ W ∧ (cayleyOther t p.1 p.2 ∉ W ∧ c p.1 p.2 ≠ 0) with hBdef
  have hB : #B ≤ hammingNorm ((tannerMatrix (cayleyEdge t) h)ᵀ *ᵥ y) := by
    rw [hammingNorm]
    refine card_le_card_of_injOn (fun p ↦ cayleyEdge t p.1 p.2) ?_ ?_
    · intro p hp
      simp only [hBdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      rw [tannerMatrix_cayley_transpose_mulVec_apply]
      have h0 := hzero _ hp.2.1
      simp only [hc] at h0 ⊢
      rw [halfEdgeSwap_apply, h0, Pi.zero_apply, add_zero]
      exact hp.2.2
    · intro p hp q hq hpq
      simp only [hBdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      rcases (cayleyEdge_eq_iff t).1 hpq.symm with h1 | h1
      · exact Prod.ext (congrArg Prod.fst h1).symm (congrArg Prod.snd h1).symm
      · have h2 := congrArg Prod.fst h1
        simp only [halfEdgeSwap_apply] at h2
        exact absurd (h2 ▸ hq.1) hp.2.1
  have hcount : ∑ v ∈ W, hammingNorm (c v) ≤
      #B + ∑ v ∈ W, #{k | cayleyOther t v k ∈ W} := by
    have h1 : ∀ v, hammingNorm (c v) ≤
        #{k | cayleyOther t v k ∉ W ∧ c v k ≠ 0} + #{k | cayleyOther t v k ∈ W} := by
      intro v
      classical
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro k hk
      simp only [mem_filter, mem_univ, true_and, mem_union] at hk ⊢
      by_cases hS : cayleyOther t v k ∈ W
      · exact Or.inr hS
      · exact Or.inl ⟨hS, hk⟩
    calc ∑ v ∈ W, hammingNorm (c v)
        ≤ ∑ v ∈ W, (#{k | cayleyOther t v k ∉ W ∧ c v k ≠ 0} +
            #{k | cayleyOther t v k ∈ W}) := sum_le_sum fun v _ ↦ h1 v
      _ = #B + ∑ v ∈ W, #{k | cayleyOther t v k ∈ W} := by
        rw [sum_add_distrib, sum_card_filter_eq W fun v k ↦ cayleyOther t v k ∉ W ∧ c v k ≠ 0]
  have hdW : #W * d' ≤ ∑ v ∈ W, hammingNorm (c v) := by
    have := Finset.card_nsmul_le_sum W (fun v ↦ hammingNorm (c v)) d' fun v hv ↦
      hdual _ (mem_filter.1 hv).2
    simpa using this
  have hyv : hammingNorm y = ∑ v ∈ W, hammingNorm fun i ↦ y (v, i) := by
    rw [Finset.sum_subset (subset_univ W) fun v _ hv ↦ by
      simp only [hWdef, mem_filter, mem_univ, true_and, not_not] at hv
      rw [hv, hammingNorm_zero]]
    rw [hammingNorm, card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hammingNorm, card_filter]
  have hyW : hammingNorm y ≤ #W * r := by
    rw [hyv]
    have := Finset.sum_le_card_nsmul W (fun v ↦ hammingNorm fun i ↦ y (v, i)) r fun v _ ↦ by
      simpa using hammingNorm_le_card_fintype (x := fun i ↦ y (v, i))
    simpa using this
  have hWy : #W ≤ hammingNorm y := by
    rw [hyv]
    have := Finset.card_nsmul_le_sum W (fun v ↦ hammingNorm fun i ↦ y (v, i)) 1 fun v hv ↦
      hammingNorm_pos_iff.2 (mem_filter.1 hv).2
    simpa using this
  have hmix := sum_card_within_le t hlam hspec W
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hy
  set C := ∑ v ∈ W, hammingNorm (c v)
  set Ws := ∑ v ∈ W, #{k | cayleyOther t v k ∈ W}
  have r1 : (C : ℝ) ≤ #B + Ws := by exact_mod_cast hcount
  have r2 : (#W : ℝ) * d' ≤ C := by exact_mod_cast hdW
  have r3 : (hammingNorm y : ℝ) ≤ #W * r := by exact_mod_cast hyW
  have r4 : (#W : ℝ) ≤ hammingNorm y := by exact_mod_cast hWy
  have r5 : (#B : ℝ) ≤ hammingNorm ((tannerMatrix (cayleyEdge t) h)ᵀ *ᵥ y) := by
    exact_mod_cast hB
  have hW0 : (0 : ℝ) ≤ #W := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ hammingNorm ((tannerMatrix (cayleyEdge t) h)ᵀ *ᵥ y) := Nat.cast_nonneg _
  generalize (hammingNorm y : ℝ) = b at *
  generalize (hammingNorm ((tannerMatrix (cayleyEdge t) h)ᵀ *ᵥ y) : ℝ) = m at *
  generalize (Fintype.card G : ℝ) = n at *
  generalize (Fintype.card J : ℝ) = Jc at *
  generalize (#W : ℝ) = w at *
  generalize (#B : ℝ) = bb at *
  generalize (Ws : ℝ) = ws at *
  generalize (C : ℝ) = cc at *
  generalize (r : ℝ) = rr at *
  generalize (d' : ℝ) = dd at *
  have e1 : 2 * Jc * w ^ 2 / n ≤ α * (2 * Jc) * rr * w := by
    rw [div_le_iff₀ hn]
    have : w ≤ α * (n * rr) := by linarith
    have : 2 * Jc * w * w ≤ 2 * Jc * w * (α * (n * rr)) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have e2 : (dd - lam - α * (2 * Jc) * rr) * w ≤ m := by nlinarith
  rcases le_or_gt (dd - lam - α * (2 * Jc) * rr) 0 with hc0 | hc0
  · nlinarith
  · have : (dd - lam - α * (2 * Jc) * rr) * b ≤ (dd - lam - α * (2 * Jc) * rr) * (w * rr) :=
      mul_le_mul_of_nonneg_left r3 hc0.le
    nlinarith

/-- **The transposed Cayley Tanner matrix is small-set expanding** (Sipser–Spielman 1996;
Panteleev–Kalachev, arXiv:2012.04068v2, §IV.B; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L584–585): under the hypotheses of `mul_hammingNorm_le_tannerMatrix_cayley_transpose`, `Tᵀ` is
`(α, β')`-expanding with `β' = (d' - lam - α Δ r) / r`, `Δ = 2 |J|`. -/
theorem isExpanding_tannerMatrix_cayley_transpose (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {lam : ℝ} (hlam : 0 ≤ lam) (hspec : (cayleyAdj t).IsSpectralBound lam) {d' : ℕ}
    (hdual : ∀ z : Fin r → F2, z ≠ 0 → d' ≤ hammingNorm (hᵀ *ᵥ z)) (α : ℝ) :
    IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α
      ((d' - lam - α * (2 * Fintype.card J) * r) / r) := by
  intro y hy
  have key := mul_hammingNorm_le_tannerMatrix_cayley_transpose t h hlam hspec hdual y hy
  have ha : (0 : ℝ) ≤ hammingNorm y := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ hammingNorm ((tannerMatrix (cayleyEdge t) h)ᵀ *ᵥ y) := Nat.cast_nonneg _
  set c : ℝ := d' - lam - α * (2 * Fintype.card J) * r
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp only [Nat.cast_zero, div_zero, zero_mul]
    exact hm
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [div_mul_eq_mul_div, div_le_iff₀ hrR]
  linarith

end TannerExpansion

/-! ### The distance of Breuckmann–Eberhardt codes from a spectral bound -/

section Distance

/-- Small-set expansion persists when the expansion factor is lowered (Panteleev–Kalachev,
arXiv:2012.04068v2, §IV.B; used for Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L584–585). -/
theorem _root_.LiftedExpanderBound.IsExpanding.mono_right {ρ c : Type*} [Fintype ρ] [Fintype c]
    {M : Matrix ρ c F2} {α β β' : ℝ} (h : IsExpanding M α β) (hβ : β' ≤ β) :
    IsExpanding M α β' := fun x hx ↦
  (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _)).trans (h x hx)

/-- The expansion factor of the Cayley Tanner matrix and its transpose (Sipser–Spielman;
Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585): for vertex degree `Δ`, spectral bound
`lam`, size parameter `α`, local distance `d`, dual local distance `d'` and `r` local checks,
`min((d - lam - α Δ² / d) / d², (d' - lam - α Δ r) / r)`. -/
noncomputable def cayleyTannerBeta (Δ lam α d d' r : ℝ) : ℝ :=
  min ((d - lam - α * Δ ^ 2 / d) / d ^ 2) ((d' - lam - α * Δ * r) / r)

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {J : Type} [Fintype J] [DecidableEq J]
  (H : Subgroup G) [DecidablePred (· ∈ H)]

/-- **Distance of the Breuckmann–Eberhardt codes from a spectral bound** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.4, L584–585; arXiv:2012.09271, §§IV–VI; Sipser–Spielman 1996;
Panteleev–Kalachev, arXiv:2012.04068v2, Proposition 2). Let `s` generate `H`, let the Cayley
multigraph of `(G, t)` (degree `Δ = 2 |J|`) have spectral bound `lam ≥ 0` on the complement of
the constants, let the local code `ker h` have distance at least `d ≥ 1` and the code spanned by
the `r ≥ 1` rows of `h` have distance at least `d'` with independent rows, and let `α > 0` satisfy
`lam + α Δ² / d < d` and `lam + α Δ r < d'`. Then the Cayley Tanner matrix and its transpose are
`(α, β)`-expanding with `β = cayleyTannerBeta Δ lam α d d' r > 0`, and the code has distance at
least `⌈γ |H|⌉`, `γ = min(α/2, αβ/4, α min(β, 1)/(4w))`, `w = 2 max(|J|, r)`.

**Scope restriction (spectral bound and size of `H`):** the spectral bound is a
hypothesis (the Ramanujan property of the Lubotzky–Phillips–Sarnak graphs is quoted, not
proved), and the bound is linear in `|H|`, not the `Ω(n^{3/5})` of arXiv:2012.09271, §VI. -/
theorem le_distance_beCode_of_isSpectralBound {r : ℕ} (t : J → G)
    (h : Matrix (Fin r) (J ⊕ J) F2) {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {lam : ℝ}
    (hlam : 0 ≤ lam) (hspec : (cayleyAdj t).IsSpectralBound lam) {d d' : ℕ} (hd : 0 < d)
    (hloc : ∀ y : J ⊕ J → F2, h *ᵥ y = 0 → y ≠ 0 → d ≤ hammingNorm y)
    (hdual : ∀ z : Fin r → F2, z ≠ 0 → d' ≤ hammingNorm (hᵀ *ᵥ z)) (hr : 0 < r) {α : ℝ}
    (hα : 0 < α) (hαd : lam + α * (2 * Fintype.card J) ^ 2 / d < d)
    (hαd' : lam + α * (2 * Fintype.card J) * r < d') :
    (⌈min (min (α / 2) (α * cayleyTannerBeta (2 * Fintype.card J) lam α d d' r / 4))
        (α * min (cayleyTannerBeta (2 * Fintype.card J) lam α d d' r) 1 /
          (4 * ((2 * max (Fintype.card J) r : ℕ) : ℝ))) * Fintype.card H⌉₊ : ℕ∞) ≤
      (beCode H t h s).toStabCode.distance := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hβ : 0 < cayleyTannerBeta (2 * Fintype.card J) lam α d d' r :=
    lt_min (div_pos (by linarith) (by positivity)) (div_pos (by linarith) hrR)
  refine le_distance_beCode H t h hs hα hβ ?_ ?_ ?_ ?_
  · have := rowWeightLe_tannerMatrix (cayleyEdge t) h
    refine this.mono ?_
    rw [Fintype.card_sum]
    omega
  · refine (colWeightLe_tannerMatrix_cayley t h).mono ?_
    omega
  · exact (isExpanding_tannerMatrix_cayley t h hlam hspec hd hloc hα.le).mono_right
      (min_le_left _ _)
  · exact (isExpanding_tannerMatrix_cayley_transpose t h hlam hspec hdual α).mono_right
      (min_le_right _ _)

/-- An admissible size parameter for `le_distance_beCode_of_isSpectralBound`
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585): half the spectral margin
`min(d, d') - lam` divided by `max(Δ² / d, Δ r)`. -/
noncomputable def cayleyTannerAlpha (Δ lam d d' r : ℝ) : ℝ :=
  (min d d' - lam) / (2 * max (Δ ^ 2 / d) (Δ * r))

/-- **Distance of the Breuckmann–Eberhardt codes, constant depending only on the graph and the
local code** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585; arXiv:2012.09271,
§§IV–VI; Sipser–Spielman 1996). If the Cayley multigraph (degree `Δ = 2 |J| > 0`) has spectral
bound `0 ≤ lam < min(d, d')`, where `d ≥ 1` is the distance of the local code `ker h` and `d'` that
of the code spanned by its `r ≥ 1` independent rows, then with `α = cayleyTannerAlpha Δ lam d d' r`
and `β = cayleyTannerBeta Δ lam α d d' r` the distance is at least `⌈γ |H|⌉`,
`γ = min(α/2, αβ/4, α min(β, 1)/(4w))`, `w = 2 max(|J|, r)`: `γ > 0` depends only on `Δ`,
`lam`, `d`, `d'` and `r`.

**Scope restriction (spectral bound and size of `H`):** as for
`le_distance_beCode_of_isSpectralBound`. -/
theorem le_distance_beCode_of_isSpectralBound' {r : ℕ} (t : J → G)
    (h : Matrix (Fin r) (J ⊕ J) F2) {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {lam : ℝ}
    (hlam : 0 ≤ lam) (hspec : (cayleyAdj t).IsSpectralBound lam) {d d' : ℕ} (hd : 0 < d)
    (hloc : ∀ y : J ⊕ J → F2, h *ᵥ y = 0 → y ≠ 0 → d ≤ hammingNorm y)
    (hdual : ∀ z : Fin r → F2, z ≠ 0 → d' ≤ hammingNorm (hᵀ *ᵥ z)) (hr : 0 < r)
    (hJ : 0 < Fintype.card J) (hlamd : lam < d) (hlamd' : lam < d') :
    let α := cayleyTannerAlpha (2 * Fintype.card J) lam d d' r
    let β := cayleyTannerBeta (2 * Fintype.card J) lam α d d' r
    (⌈min (min (α / 2) (α * β / 4))
        (α * min β 1 / (4 * ((2 * max (Fintype.card J) r : ℕ) : ℝ))) * Fintype.card H⌉₊ : ℕ∞) ≤
      (beCode H t h s).toStabCode.distance := by
  intro α β
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hJR : (0 : ℝ) < Fintype.card J := by exact_mod_cast hJ
  set Δ : ℝ := 2 * Fintype.card J with hΔ
  have hΔ0 : 0 < Δ := by positivity
  set μ : ℝ := min (d : ℝ) d' - lam with hμ
  have hμ0 : 0 < μ := by rw [hμ]; exact sub_pos.2 (lt_min hlamd hlamd')
  set M : ℝ := max (Δ ^ 2 / d) (Δ * r) with hM
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hα : α = μ / (2 * M) := rfl
  have hαpos : 0 < α := by rw [hα]; positivity
  have h1 : α * Δ ^ 2 / d ≤ μ / 2 := by
    rw [mul_div_assoc, hα, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [le_max_left (Δ ^ 2 / d) (Δ * r)]
  have h2 : α * Δ * r ≤ μ / 2 := by
    rw [mul_assoc, hα, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [le_max_right (Δ ^ 2 / d) (Δ * r)]
  have hmd : μ ≤ d - lam := by rw [hμ]; linarith [min_le_left (d : ℝ) d']
  have hmd' : μ ≤ d' - lam := by rw [hμ]; linarith [min_le_right (d : ℝ) d']
  exact le_distance_beCode_of_isSpectralBound H t h hs hlam hspec hd hloc hdual hr hαpos
    (by linarith) (by linarith)

end Distance

end BalancedProductCodes
