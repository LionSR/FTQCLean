/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.RobustCover

/-!
# Random parity-check codes make dual tensor codes robust

Fix a code `C₁ ≤ K^ι₁` of distance at least `D₁`, and let `C₂ = ker H` for a uniformly random
`r × n₂` parity-check matrix `H`. This file proves the counting core of Leverrier–Zémor,
Appendix A: with high probability every light word of `C₁ ⊞ C₂` is covered by few rows and few
columns, hence `C₁ ⊞ C₂` is robust; the same holds for every puncturing of `C₂`.

**Lemma 27** (`LinearCode.card_le_ofCheck`). A subspace `W ≤ K^ι` of dimension `k` lies in
`ker H` for exactly `q^{r (n - k)}` of the `q^{r n}` matrices `H`.

**Lemma 28** (`LinearCode.card_le_puncture_ofCheck_le`). A subspace `W ≤ K^T` of dimension `k`
lies in the puncturing of `ker H` to `T` for at most `q^{|Tᶜ| k} q^{r (n - k)}` matrices. The
proof is a union bound over the values off `T` of lifts of a basis of `W`, which avoids the
distributional claim about punctured codes left unproved in the source.

**Union bound** (`LinearCode.card_exists_mem_dualTensor_le`). If a family `C₂(ω)` puts each
subspace of dimension `k` inside `C₂(ω)` with probability at most `θ^k`, and `B` is a set of
words `x` whose row combinations `x^T C₁^⊥` have dimension at least `q`, then
`C₁ ⊞ C₂(ω)` meets `B` with probability at most `|B| θ^q`.

**Light words** (`LinearCode.isRobust_of_forall_not_bad`). A word with fewer than `m` rows meeting
its columns of weight at most `ℓ` is covered by those rows and at most `|x| / (ℓ + 1)` heavy
columns. So if no word of weight at most `w` with at least `m` such rows lies in `C₁ ⊞ C₂`, the
code is `w`-robust with parameters `D₁ - (m - 1)` and `D₂ - w / (ℓ + 1)`. Words with `m` such
rows have `x^T C₁^⊥` of dimension at least `q` when `m = (q - 1) ℓ + 1` and `q ℓ < D₁`
(`LinearCode.le_finrank_map_rowComb_dual`), which feeds the union bound.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Appendix A
  (Lemmas 27–29, Theorem 30). The statements here are the counting and deterministic steps of those
  results, for a fixed number of rows and weights, not their asymptotic form.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

variable {K ι ι₁ ι₂ κ : Type*} [Field K]

/-! ### Lemma 27: a fixed subspace in a random kernel -/

section Kernel

variable [Fintype K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype K] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- A subspace lies in `ker H` iff every row of `H` lies in its dual. -/
theorem le_ofCheck_iff {W : Submodule K (ι → K)} {H : Matrix κ ι K} :
    W ≤ ofCheck H ↔ ∀ r, H r ∈ dual W := by
  constructor
  · intro h r
    refine mem_dual.2 fun x hx => ?_
    have := congrFun (mem_ofCheck.1 (h hx)) r
    rw [Matrix.mulVec, Pi.zero_apply] at this
    rw [dotProduct_comm]
    exact this
  · intro h x hx
    refine mem_ofCheck.2 (funext fun r => ?_)
    rw [Matrix.mulVec, Pi.zero_apply, dotProduct_comm]
    exact mem_dual.1 (h r) x hx

open scoped Classical in
/-- **Lemma 27** (Leverrier–Zémor). A subspace `W ≤ K^ι` lies in `ker H` for exactly
`(q ^ (n - dim W)) ^ r` of the matrices `H` with `r` rows. -/
theorem card_le_ofCheck (W : Submodule K (ι → K)) :
    #{H : Matrix κ ι K | W ≤ ofCheck H} =
      (Fintype.card K ^ (Fintype.card ι - finrank K W)) ^ Fintype.card κ := by
  have e : {H : Matrix κ ι K // W ≤ ofCheck H} ≃ (κ → dual W) :=
    (Equiv.subtypeEquivRight fun H => le_ofCheck_iff).trans
      (Equiv.subtypePiEquivPi (p := fun _ y => y ∈ dual W))
  rw [← Fintype.card_subtype (p := fun H : Matrix κ ι K => W ≤ ofCheck H), Fintype.card_congr e,
    Fintype.card_fun, card_eq_pow_finrank (K := K) (V := dual W)]
  congr 2
  have := finrank_dual_add_finrank W
  omega

end Kernel

/-! ### Lemma 28: a fixed subspace in a random punctured kernel -/

section Puncture

variable [Fintype K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Extend a word on `T` by a word on `Tᶜ`. -/
def glue (T : Finset ι) (y : T → K) (z : (Tᶜ : Finset ι) → K) : ι → K := fun j =>
  if h : j ∈ T then y ⟨j, h⟩ else z ⟨j, by simpa using h⟩

omit [Fintype K] [Fintype κ] [DecidableEq κ] in
theorem restrictWord_glue (T : Finset ι) (y : T → K) (z : (Tᶜ : Finset ι) → K) :
    restrictWord T (glue T y z) = y := by
  funext j
  simp [glue, j.property]

open scoped Classical in
/-- **Lemma 28** (Leverrier–Zémor). A subspace `W ≤ K^T` of dimension `k` lies in the puncturing
to `T` of `ker H` for at most `(q ^ |Tᶜ|) ^ k (q ^ (n - k)) ^ r` matrices `H` with `r` rows. -/
theorem card_le_puncture_ofCheck_le (T : Finset ι) (W : Submodule K (T → K)) :
    #{H : Matrix κ ι K | W ≤ (ofCheck H).puncture T} ≤
      (Fintype.card K ^ Tᶜ.card) ^ finrank K W *
        (Fintype.card K ^ (Fintype.card ι - finrank K W)) ^ Fintype.card κ := by
  set k := finrank K W
  set b := Module.finBasis K W
  -- lifts of the basis vectors, with values `z` off `T`
  let v : (Fin k → (Tᶜ : Finset ι) → K) → Fin k → ι → K := fun z i => glue T (b i) (z i)
  have hli : ∀ z, LinearIndependent K (v z) := by
    intro z
    refine LinearIndependent.of_comp (restrictWord T) ?_
    have : restrictWord T ∘ v z = fun i => (b i : T → K) := by
      funext i
      exact restrictWord_glue T _ _
    rw [this]
    exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hrank : ∀ z, finrank K (Submodule.span K (Set.range (v z))) = k := by
    intro z
    rw [finrank_span_eq_card (hli z), Fintype.card_fin]
  -- every bad `H` contains one of the spans
  have hsub : ({H : Matrix κ ι K | W ≤ (ofCheck H).puncture T} : Finset _) ⊆
      univ.biUnion fun z =>
        {H : Matrix κ ι K | Submodule.span K (Set.range (v z)) ≤ ofCheck H} := by
    intro H hH
    simp only [mem_filter, mem_univ, true_and] at hH
    have hlift : ∀ i, ∃ y ∈ ofCheck H, restrictWord T y = (b i : T → K) := fun i =>
      Submodule.mem_map.1 (hH (b i).property)
    choose y hy hyr using hlift
    refine mem_biUnion.2 ⟨fun i j => y i j, mem_univ _, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have : v (fun i j => y i j) i = y i := by
      funext j
      by_cases hj : j ∈ T
      · have := congrFun (hyr i) ⟨j, hj⟩
        simp only [restrictWord_apply] at this
        simp [v, glue, hj, this]
      · simp [v, glue, hj]
    rw [this]
    exact hy i
  calc #{H : Matrix κ ι K | W ≤ (ofCheck H).puncture T}
      ≤ ∑ z : Fin k → (Tᶜ : Finset ι) → K,
          #{H : Matrix κ ι K | Submodule.span K (Set.range (v z)) ≤ ofCheck H} :=
        (card_le_card hsub).trans card_biUnion_le
    _ = ∑ _z : Fin k → (Tᶜ : Finset ι) → K,
          (Fintype.card K ^ (Fintype.card ι - k)) ^ Fintype.card κ := by
        refine sum_congr rfl fun z _ => ?_
        have := card_le_ofCheck (κ := κ) (Submodule.span K (Set.range (v z)))
        rw [hrank] at this
        convert this
    _ = _ := by
        rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe]

end Puncture

/-! ### The union bound over light words -/

section Union

variable [DecidableEq K] [Fintype ι₁] [Fintype ι₂]

omit [DecidableEq K] [Fintype ι₂] in
open scoped Classical in
/-- **Union bound** (the counting step of Leverrier–Zémor, Lemma 29, for an abstract family
`C₂(ω)`; Lemma 29 itself bounds the probability for one class of matrices). Suppose each
subspace `W` lies in `C₂(ω)` for at most `|Ω| θ ^ dim W` parameters `ω`, with `0 ≤ θ ≤ 1`, and
every word of `B` has row combinations `x^T C₁^⊥` of dimension at least `q`. Then `C₁ ⊞ C₂(ω)`
meets `B` for at most `|B| |Ω| θ ^ q` parameters. -/
theorem card_exists_mem_dualTensor_le {Ω : Type*} [Fintype Ω] (C₁ : LinearCode K ι₁)
    (C₂ : Ω → LinearCode K ι₂) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hW : ∀ W : Submodule K (ι₂ → K), (#{ω | W ≤ C₂ ω} : ℝ) ≤ Fintype.card Ω * θ ^ finrank K W)
    (B : Finset (ι₁ × ι₂ → K)) {q : ℕ}
    (hB : ∀ x ∈ B, q ≤ finrank K (C₁.dual.map (rowComb x))) :
    (#{ω | ∃ x ∈ B, x ∈ dualTensor C₁ (C₂ ω)} : ℝ) ≤ #B * (Fintype.card Ω * θ ^ q) := by
  have hsub : ({ω | ∃ x ∈ B, x ∈ dualTensor C₁ (C₂ ω)} : Finset Ω) ⊆
      B.biUnion fun x => {ω | C₁.dual.map (rowComb x) ≤ C₂ ω} := by
    intro ω hω
    obtain ⟨x, hxB, hx⟩ := (mem_filter.1 hω).2
    exact mem_biUnion.2 ⟨x, hxB, mem_filter.2 ⟨mem_univ _, map_rowComb_dual_le hx⟩⟩
  calc (#{ω | ∃ x ∈ B, x ∈ dualTensor C₁ (C₂ ω)} : ℝ)
      ≤ ∑ x ∈ B, (#{ω | C₁.dual.map (rowComb x) ≤ C₂ ω} : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _x ∈ B, (Fintype.card Ω * θ ^ q : ℝ) := by
        refine sum_le_sum fun x hx => (hW _).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1 (hB x hx))
          (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The columns of `x` of weight at most `ℓ`. -/
def lightCols (x : ι₁ × ι₂ → K) (ℓ : ℕ) : Finset ι₂ := {j | hammingNorm (col x j) ≤ ℓ}

/-- The rows of `x` that meet its columns of weight at most `ℓ`. -/
def lightRows (x : ι₁ × ι₂ → K) (ℓ : ℕ) : Finset ι₁ :=
  {i | ∃ j ∈ lightCols x ℓ, x (i, j) ≠ 0}

/-- The columns of `x` of weight more than `ℓ`. -/
def heavyCols (x : ι₁ × ι₂ → K) (ℓ : ℕ) : Finset ι₂ := {j | ℓ < hammingNorm (col x j)}

/-- A word has at most `|x| / (ℓ + 1)` columns of weight more than `ℓ`. -/
theorem card_heavyCols_mul_le (x : ι₁ × ι₂ → K) (ℓ : ℕ) :
    (heavyCols x ℓ).card * (ℓ + 1) ≤ hammingNorm x := by
  calc (heavyCols x ℓ).card * (ℓ + 1) = ∑ _j ∈ heavyCols x ℓ, (ℓ + 1) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ heavyCols x ℓ, hammingNorm (col x j) := by
        refine sum_le_sum fun j hj => ?_
        simp only [heavyCols, mem_filter, mem_univ, true_and] at hj
        exact hj
    _ ≤ ∑ j, hammingNorm (col x j) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = hammingNorm x := (hammingNorm_eq_sum_cols x).symm

/-- A word vanishes off its light rows and heavy columns. -/
theorem eq_zero_of_not_mem_lightRows {x : ι₁ × ι₂ → K} {ℓ : ℕ} {i : ι₁} {j : ι₂}
    (hi : i ∉ lightRows x ℓ) (hj : j ∉ heavyCols x ℓ) : x (i, j) = 0 := by
  have hj' : j ∈ lightCols x ℓ := by
    simp only [heavyCols, mem_filter, mem_univ, true_and, not_lt] at hj
    exact mem_filter.2 ⟨mem_univ _, hj⟩
  by_contra h
  exact hi (mem_filter.2 ⟨mem_univ _, j, hj', h⟩)

/-- **Robustness from the absence of bad light words** (the deterministic step of the proof of
Leverrier–Zémor, Theorem 30; the probability bound of Theorem 30 is
`LinearCode.card_not_noBadLight_le`, in `FTQCLean.Classical.TensorCodes.RandomRobustPuncture`). If
no word of `C₁ ⊞ C₂` of weight at most `w` has `m` or more light rows, then `C₁ ⊞ C₂` is `w`-robust
with parameters `D₁ - (m - 1)` and `D₂ - w / (ℓ + 1)`. -/
theorem isRobust_of_forall_not_bad {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {D₁ D₂ ℓ m w : ℕ} (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a)
    (h₂ : ∀ b ∈ C₂, b ≠ 0 → D₂ ≤ hammingNorm b) (hm : m - 1 < D₁) (hw : w / (ℓ + 1) < D₂)
    (hbad : ∀ x ∈ dualTensor C₁ C₂, hammingNorm x ≤ w → (lightRows x ℓ).card < m) :
    IsRobust C₁ C₂ (D₁ - (m - 1)) (D₂ - w / (ℓ + 1)) w := by
  refine isRobust_of_cover h₁ h₂ hm hw fun x hx hxw => ?_
  refine ⟨lightRows x ℓ, heavyCols x ℓ, by have := hbad x hx hxw; omega, ?_,
    fun i j hi hj => eq_zero_of_not_mem_lightRows hi hj⟩
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos ℓ)]
  exact (card_heavyCols_mul_le x ℓ).trans hxw

open scoped Classical in
/-- **Bad light words have large row-combination rank.** If `q ℓ < D₁`, every word with more
than `(q - 1) ℓ` light rows has `x^T C₁^⊥` of dimension at least `q`. -/
theorem le_finrank_of_lightRows {C₁ : LinearCode K ι₁} {D₁ : ℕ}
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a) {x : ι₁ × ι₂ → K} {ℓ q : ℕ}
    (hq : (q - 1) * ℓ < (lightRows x ℓ).card) (hqD : q * ℓ < D₁) :
    q ≤ finrank K (C₁.dual.map (rowComb x)) := by
  refine le_finrank_map_rowComb_dual h₁ x (lightCols x ℓ) (fun j hj => ?_) ?_ hqD
  · simp only [lightCols, mem_filter, mem_univ, true_and] at hj
    exact hj
  · exact hq

end Union

end LinearCode
