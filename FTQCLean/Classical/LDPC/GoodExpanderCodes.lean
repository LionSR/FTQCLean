/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.Tanner
import FTQCLean.Classical.Bounds.Varshamov

/-!
# Good LDPC codes from expanders

The Tanner code of a `Δ`-regular spectral expander with local codes `[Δ, k_B, d_B]` has a
parity-check matrix assembled from the local parity-check matrices: one block of `Δ - k_B`
rows per vertex. Every row has weight at most `Δ` and every column at most `2 (Δ - k_B)`. A
subfamily of linearly independent rows checks the same code, and keeps these weights. With the
rate bound `r ≥ 2 r_B - 1` and the distance bound `ε ≥ ε_B (ε_B - λ / Δ)` this is the good
LDPC code of the notes. With local codes from the Varshamov bound, it exists as soon as the
graph exists; the existence of Ramanujan graphs, `λ ≤ 2 √(Δ - 1)`, is quoted in the notes
without proof (Lemma 3.1) and is a hypothesis here, through the graph.

Source: R. Trivedi, NAT7038 *High-rate codes*, notes "Recap of Quantum Error Correction",
Section 2 (the remark after Definition 2.1, Lemma 2.3) and Section 3 (the paragraph "Existence
of good classical LDPC codes"); the same material is NAT3045 (2026), Part 2, Section 6.3
(remark after Definition 6.8, Theorem 6.10) and Section 6.4, item (1).

## Main definitions

* `LinearCode.tannerCheck H`: the parity-check matrix of a Tanner code assembled from local
  parity-check matrices `H v`.

## Main statements

* `LinearCode.ofCheck_tannerCheck`, `LinearCode.hammingNorm_row_tannerCheck_le`,
  `LinearCode.hammingNorm_col_tannerCheck_le`: the assembled matrix checks the Tanner code,
  with rows of weight at most the degree and columns of weight at most twice the number of
  local checks.
* `LinearCode.exists_linearIndependent_rows`: a subfamily of linearly independent rows of a
  parity-check matrix checks the same code.
* `LinearCode.exists_check_tannerCode`: the good LDPC code of the notes, packaged: a
  parity-check matrix with independent rows of bounded weight, rate at least `2 r_B - 1` and
  relative distance at least `ε_B (ε_B - λ / Δ)`.
* `LinearCode.exists_good_tannerCode`: the same with local codes supplied by the Varshamov
  bound.
-/

open Finset Module Matrix

namespace LinearCode

variable {K : Type*} [Field K]

/-! ### Independent rows of a parity-check matrix -/

section Rows

variable {κ ι : Type*} [Fintype ι]

/-- A word satisfies the checks of `H` exactly when it is orthogonal to the span of the rows
of `H`. -/
theorem mem_ofCheck_iff_forall_mem_span {H : Matrix κ ι K} {x : ι → K} :
    x ∈ ofCheck H ↔ ∀ w ∈ Submodule.span K (Set.range H.row), w ⬝ᵥ x = 0 := by
  rw [mem_ofCheck]
  constructor
  · intro hx w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      exact congrFun hx j
    | zero => exact zero_dotProduct x
    | add u w _ _ hu hw => rw [add_dotProduct, hu, hw, add_zero]
    | smul a w _ hw => rw [smul_dotProduct, hw, smul_zero]
  · intro h
    funext j
    exact h _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Removing redundant checks** (Trivedi, NAT3045 (2026), Part 2, Section 6.4, item (1)):
a parity-check matrix has a subfamily of linearly independent rows that checks the same code.
Its columns have weight at most the weight of the corresponding columns of `H`. -/
theorem exists_linearIndependent_rows [Fintype κ] [DecidableEq K] (H : Matrix κ ι K) :
    ∃ (r : ℕ) (H' : Matrix (Fin r) ι K), LinearIndependent K H'.row ∧ ofCheck H' = ofCheck H ∧
      (∀ i, ∃ j, H'.row i = H.row j) ∧ ∀ c, hammingNorm (H'.col c) ≤ hammingNorm (H.col c) := by
  classical
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' K H.row
  have : Finite κ' := Finite.of_injective a ha
  have := Fintype.ofFinite κ'
  let e := Fintype.equivFin κ'
  refine ⟨Fintype.card κ', Matrix.of fun i ↦ H.row (a (e.symm i)), ?_, ?_, ?_, ?_⟩
  · exact hli.comp _ e.symm.injective
  · have hrange : Set.range (Matrix.of fun i ↦ H.row (a (e.symm i))).row =
        Set.range (H.row ∘ a) := by
      ext w
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨e.symm i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨e i, by funext j; simp [Matrix.row]; rfl⟩
    ext x
    rw [mem_ofCheck_iff_forall_mem_span, mem_ofCheck_iff_forall_mem_span, hrange, hspan]
  · exact fun i ↦ ⟨a (e.symm i), rfl⟩
  · intro c
    simp only [hammingNorm]
    refine card_le_card_of_injOn (fun i ↦ a (e.symm i)) (fun i hi ↦ ?_) ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      simpa [Matrix.col, Matrix.row] using hi
    · intro i _ j _ hij
      exact e.symm.injective (ha hij)

end Rows

/-! ### The parity-check matrix of a Tanner code -/

variable {V : Type*} {G : SimpleGraph V}

/-- The edges at the vertex `v`, as edges of `G` containing `v`, are the elements of the
incidence set of `v` (the `Δ` bits seen by `v` in Trivedi, NAT7038 Recap, Definition 2.1). -/
def incidenceEquiv (v : V) : {e : G.edgeSet // v ∈ (e : Sym2 V)} ≃ G.incidenceSet v where
  toFun e := ⟨e.val.val, e.val.property, e.property⟩
  invFun f := ⟨⟨f.val, f.property.1⟩, f.property.2⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The parity-check matrix of the Tanner code assembled from local parity-check matrices: the
row `(v, i)` is the `i`-th local check at `v`, read on the edges at `v` (Trivedi, NAT7038
Recap, remark after Definition 2.1; NAT3045 (2026), Part 2, remark after Definition 6.8). -/
def tannerCheck {r : ℕ} (H : ∀ v, Matrix (Fin r) (G.incidenceSet v) K) :
    Matrix (V × Fin r) G.edgeSet K :=
  Matrix.of fun p e ↦ if h : p.1 ∈ (e : Sym2 V) then H p.1 p.2 ⟨e.val, e.property, h⟩ else 0

/-- The syndrome of the assembled check at `(v, i)` is the local syndrome at `v`. -/
theorem tannerCheck_mulVec {r : ℕ} (H : ∀ v, Matrix (Fin r) (G.incidenceSet v) K)
    (x : G.edgeSet → K) (v : V) (i : Fin r) :
    (tannerCheck H *ᵥ x) (v, i) = (H v *ᵥ localView G v x) i := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : G.edgeSet → K,
      g = fun e : G.edgeSet ↦
        if h : v ∈ (e : Sym2 V) then H v i ⟨e.val, e.property, h⟩ * x e else 0 := ⟨_, rfl⟩
  have hL : (tannerCheck H *ᵥ x) (v, i) = ∑ e, g e := by
    simp only [hg, mulVec, dotProduct, tannerCheck, Matrix.of_apply, dite_mul, zero_mul]
  rw [hL, ← Fintype.sum_subtype_add_sum_subtype (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) g,
    Fintype.sum_eq_zero (fun e : {e : G.edgeSet // ¬ v ∈ (e : Sym2 V)} ↦ g e)
      (fun e ↦ by rw [hg]; exact dite_eq_right_iff.2 fun h ↦ absurd h e.property), add_zero]
  refine Fintype.sum_equiv (incidenceEquiv v) _ _ fun e ↦ ?_
  rw [hg]
  exact dite_eq_left_of_eq_true (eq_true e.property)

/-- The assembled matrix checks the Tanner code (Trivedi, NAT7038 Recap, remark after
Definition 2.1). -/
theorem ofCheck_tannerCheck {r : ℕ} {H : ∀ v, Matrix (Fin r) (G.incidenceSet v) K}
    {B : ∀ v, LinearCode K (G.incidenceSet v)} (hH : ∀ v, ofCheck (H v) = B v) :
    ofCheck (tannerCheck H) = tannerCode G B := by
  ext x
  rw [mem_ofCheck, mem_tannerCode]
  constructor
  · intro hx v
    rw [← hH v, mem_ofCheck]
    funext i
    rw [← tannerCheck_mulVec, hx, Pi.zero_apply, Pi.zero_apply]
  · intro hx
    funext p
    rw [tannerCheck_mulVec, mem_ofCheck.1 ((hH p.1).symm ▸ hx p.1)]
    rfl

/-- Every assembled check has weight at most the degree of its vertex. -/
theorem hammingNorm_row_tannerCheck_le [DecidableEq K] {r : ℕ}
    (H : ∀ v, Matrix (Fin r) (G.incidenceSet v) K) (p : V × Fin r) :
    hammingNorm ((tannerCheck H).row p) ≤ G.degree p.1 := by
  classical
  have hcard : #{e : G.edgeSet | p.1 ∈ (e : Sym2 V)} = G.degree p.1 := by
    rw [← Fintype.card_subtype, Fintype.card_congr (incidenceEquiv p.1),
      SimpleGraph.card_incidenceSet_eq_degree]
  rw [← hcard, hammingNorm]
  refine card_le_card fun e he ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  by_contra h
  exact he (by simp [tannerCheck, Matrix.row, h])

/-- Every edge has at most two endpoints (Trivedi, NAT3045 (2026), Part 2, Section 6.4,
item (2)). -/
theorem card_filter_mem_sym2_le (z : Sym2 V) : #{v | v ∈ z} ≤ 2 := by
  induction z using Sym2.ind with
  | mk a b =>
    refine (card_le_card fun v hv ↦ ?_).trans (card_le_two (a := a) (b := b))
    simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> simp

omit [DecidableRel G.Adj] in
/-- Every column of the assembled matrix has weight at most twice the number of local checks
(Trivedi, NAT3045 (2026), Part 2, Section 6.4, item (2): each bit takes part in the checks of
its two endpoints). -/
theorem hammingNorm_col_tannerCheck_le [DecidableEq K] {r : ℕ}
    (H : ∀ v, Matrix (Fin r) (G.incidenceSet v) K) (e : G.edgeSet) :
    hammingNorm ((tannerCheck H).col e) ≤ 2 * r := by
  classical
  rw [hammingNorm]
  calc #{p | (tannerCheck H).col e p ≠ 0}
      ≤ #(({v | v ∈ (e : Sym2 V)} : Finset V) ×ˢ (univ : Finset (Fin r))) := by
        refine card_le_card fun p hp ↦ ?_
        simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hp ⊢
        by_contra h
        exact hp (by simp [tannerCheck, Matrix.col, h])
    _ ≤ 2 * r := by
        rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (card_filter_mem_sym2_le _)

/-! ### Good LDPC codes -/

omit [DecidableEq V] in
/-- The number of edges of a `Δ`-regular graph is `Δ |V| / 2` (Trivedi, NAT7038 Recap,
remark after Definition 2.1). -/
theorem two_mul_card_edgeFinset {Δ : ℕ} (hG : G.IsRegularOfDegree Δ) :
    2 * #G.edgeFinset = Δ * Fintype.card V := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simp [hG.degree_eq, mul_comm]

omit [DecidableEq V] in
/-- **Good LDPC codes from expanders** (Trivedi, NAT7038 Recap, remark after Definition 2.1,
Lemma 2.3 and the paragraph "Existence of good classical LDPC codes"; NAT3045 (2026), Part 2,
Theorem 6.10 and Section 6.4, item (1)). Let `G` be a `Δ`-regular `λ`-spectral expander and let
every local code be a `[Δ, k_B, ≥ d_B]` code. Then the Tanner code has a parity-check matrix
with linearly independent rows, each of weight at most `Δ`, each column of weight at most
`2 (Δ - k_B)`; its rate is at least `2 r_B - 1` and its relative distance at least
`ε_B (ε_B - λ / Δ)`, where `r_B = k_B / Δ` and `ε_B = d_B / Δ`. The rate and distance are
stated multiplied by the length `n = |E|`. -/
theorem exists_check_tannerCode [DecidableEq K] {Δ kB dB : ℕ} {lam : ℝ}
    (hG : G.IsRegularOfDegree Δ) (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {B : ∀ v, LinearCode K (G.incidenceSet v)} (hBdim : ∀ v, finrank K (B v) = kB)
    (hBdist : ∀ v, ∀ y ∈ B v, y ≠ 0 → dB ≤ hammingNorm y) :
    ∃ (r : ℕ) (H : Matrix (Fin r) G.edgeSet K),
      ofCheck H = tannerCode G B ∧ LinearIndependent K H.row ∧
      (∀ i, hammingNorm (H.row i) ≤ Δ) ∧ (∀ e, hammingNorm (H.col e) ≤ 2 * (Δ - kB)) ∧
      (2 * ((kB : ℝ) / Δ) - 1) * #G.edgeFinset ≤ finrank K (tannerCode G B) ∧
      ∀ x ∈ tannerCode G B, x ≠ 0 →
        (dB : ℝ) / Δ * ((dB : ℝ) / Δ - lam / Δ) * #G.edgeFinset ≤ hammingNorm x := by
  classical
  -- local parity-check matrices with `Δ - k_B` rows
  have hloc : ∀ v, ∃ Hv : Matrix (Fin (Δ - kB)) (G.incidenceSet v) K, ofCheck Hv = B v := by
    intro v
    have hcard : Fintype.card (G.incidenceSet v) = Δ := by
      rw [SimpleGraph.card_incidenceSet_eq_degree, hG.degree_eq]
    have hle : kB ≤ Δ := by
      rw [← hBdim v, ← hcard, ← Module.finrank_fintype_fun_eq_card (R := K)]
      exact Submodule.finrank_le _
    obtain ⟨Hv, -, hHv⟩ := exists_check (B v) (r := Δ - kB) (by rw [hBdim, hcard]; omega)
    exact ⟨Hv, hHv⟩
  choose Hloc hHloc using hloc
  obtain ⟨r, H, hli, hH, hrow, hcol⟩ := exists_linearIndependent_rows (tannerCheck Hloc)
  have hE := two_mul_card_edgeFinset hG
  have hEr : (2 : ℝ) * #G.edgeFinset = Δ * Fintype.card V := by exact_mod_cast hE
  refine ⟨r, H, hH.trans (ofCheck_tannerCheck hHloc), hli, fun i ↦ ?_, fun e ↦ ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hrow i
    rw [hj]
    exact (hammingNorm_row_tannerCheck_le Hloc j).trans (hG.degree_eq j.1).le
  · exact (hcol e).trans (hammingNorm_col_tannerCheck_le Hloc e)
  · -- the rate
    rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
    · have : #G.edgeFinset = 0 := by rw [hΔ, zero_mul] at hE; omega
      rw [this, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    have hdim := card_edgeSet_le_finrank_tannerCode_add B
    simp only [hG.degree_eq, hBdim, sum_const, card_univ, smul_eq_mul] at hdim
    rcases isEmpty_or_nonempty V with hV | hV
    · have : #G.edgeFinset = 0 := by rw [Fintype.card_eq_zero, mul_zero] at hE; omega
      rw [this, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    obtain ⟨v⟩ := hV
    have hle : kB ≤ Δ := by
      rw [← hBdim v, ← hG.degree_eq v, ← SimpleGraph.card_incidenceSet_eq_degree,
        ← Module.finrank_fintype_fun_eq_card (R := K)]
      exact Submodule.finrank_le _
    have hdimr : (#G.edgeFinset : ℝ) ≤
        finrank K (tannerCode G B) + Fintype.card V * ((Δ : ℝ) - kB) := by
      rw [← Nat.cast_sub hle]
      exact_mod_cast hdim
    have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    have : (2 * ((kB : ℝ) / Δ) - 1) * #G.edgeFinset = kB * Fintype.card V - #G.edgeFinset := by
      field_simp
      linear_combination (kB : ℝ) * hEr
    rw [this]
    linarith
  · -- the relative distance
    intro x hx hx0
    have hd := le_hammingNorm_of_mem_tannerCode hG hexp hlam hBdist hx hx0
    rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
    · simp [hΔ]
    have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    have : (dB : ℝ) / Δ * ((dB : ℝ) / Δ - lam / Δ) * #G.edgeFinset =
        Fintype.card V * dB * (dB - lam) / (2 * Δ) := by
      field_simp
      linear_combination (dB : ℝ) * (dB - lam) * hEr
    rw [this]
    exact hd

omit [DecidableEq V] in
/-- **Existence of good classical LDPC codes** (Trivedi, NAT7038 Recap, Section 3, paragraph
"Existence of good classical LDPC codes"; NAT3045 (2026), Part 2, remark after Theorem 6.10).
Given a `Δ`-regular `λ`-spectral expander (by Lemma 3.1 of the notes, quoted there without
proof, Ramanujan graphs with `λ ≤ 2 √(Δ - 1)` exist; the graph is a hypothesis here) and
numbers `k_B ≤ Δ`, `d_B` with `Vol_q(Δ - 1, d_B - 2) < q ^ (Δ - k_B)` (the Varshamov
condition), there are local `[Δ, k_B, ≥ d_B]` codes whose Tanner code has a parity-check matrix
with independent rows of weight at most `Δ`, columns of weight at most `2 (Δ - k_B)`, rate at
least `2 r_B - 1` and relative distance at least `ε_B (ε_B - λ / Δ)`. -/
theorem exists_good_tannerCode [Fintype K] [DecidableEq K] {Δ kB dB : ℕ} {lam : ℝ}
    (hG : G.IsRegularOfDegree Δ) (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    (hk : kB ≤ Δ)
    (hGV : hammingBallCard (Fintype.card K) (Δ - 1) (dB - 2) < Fintype.card K ^ (Δ - kB)) :
    ∃ B : ∀ v, LinearCode K (G.incidenceSet v),
      (∀ v, finrank K (B v) = kB) ∧ (∀ v, ∀ y ∈ B v, y ≠ 0 → dB ≤ hammingNorm y) ∧
      ∃ (r : ℕ) (H : Matrix (Fin r) G.edgeSet K),
        ofCheck H = tannerCode G B ∧ LinearIndependent K H.row ∧
        (∀ i, hammingNorm (H.row i) ≤ Δ) ∧ (∀ e, hammingNorm (H.col e) ≤ 2 * (Δ - kB)) ∧
        (2 * ((kB : ℝ) / Δ) - 1) * #G.edgeFinset ≤ finrank K (tannerCode G B) ∧
        ∀ x ∈ tannerCode G B, x ≠ 0 →
          (dB : ℝ) / Δ * ((dB : ℝ) / Δ - lam / Δ) * #G.edgeFinset ≤ hammingNorm x := by
  have hloc : ∀ v, ∃ C : LinearCode K (G.incidenceSet v), finrank K C = kB ∧
      ∀ y ∈ C, y ≠ 0 → dB ≤ hammingNorm y := by
    intro v
    have hcard : Fintype.card (G.incidenceSet v) = Δ := by
      rw [SimpleGraph.card_incidenceSet_eq_degree, hG.degree_eq]
    obtain ⟨C, hC, hCd⟩ := varshamov K (G.incidenceSet v) (k := kB) (d := dB)
      (by rw [hcard]; exact hk) (by rw [hcard]; exact hGV)
    exact ⟨C, hC, (natCast_le_minDist_iff C).1 hCd⟩
  choose B hBdim hBdist using hloc
  exact ⟨B, hBdim, hBdist, exists_check_tannerCode hG hexp hlam hBdim hBdist⟩

end LinearCode
