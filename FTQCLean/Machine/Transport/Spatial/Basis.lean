/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Scaling

/-!
# Independent subfamilies of sparse checks

Keep a basis of the listed rows in each sector. This preserves locality and degree bounds.
The resulting
physical instrument measures a basis of the original stabilizer on exactly `2n − k` atoms.
-/

open Matrix ConstantOverheadCSS

namespace AtomArray.Transport

variable {Q X Z : Type}

/-- Pick rows from the original matrix without increasing any column or row weight. -/
theorem basis_rows [Finite Q] [Finite X] (H : Matrix X Q F2) :
    ∃ f : Fin H.rank ↪ X, LinearCode.ofGenerator (H.submatrix f id) =
      LinearCode.ofGenerator H := by
  classical
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' F2 H.row
  let := Fintype.ofFinite X
  let : Fintype κ := Fintype.ofInjective a ha
  have hk : Fintype.card κ = H.rank := by
    have h : LinearIndependent F2 (H.submatrix a id).row := hlin
    rw [← h.rank_matrix, ← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row,
      ← hspan]
    rfl
  let e := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨e.toEmbedding.trans ⟨a, ha⟩, ?_⟩
  rw [LinearCode.ofGenerator, LinearCode.ofGenerator, ← hspan]
  congr 1
  exact e.surjective.range_comp (H.row ∘ a)

variable [Fintype Q] [Fintype X] [Fintype Z] {HX : Matrix X Q F2} {HZ : Matrix Z Q F2}

/-- Exactly one ancillary atom per independent check, in addition to the data. -/
theorem basis_atoms (hXZ : HX * HZᵀ = 0) :
    Fintype.card (Wire Q (Fin HX.rank) (Fin HZ.rank)) +
      (CSSCode.ofCheck HX HZ hXZ).toStabCode.numLogical = 2 * Fintype.card Q := by
  simp only [Wire, Fintype.card_sum, Fintype.card_fin]
  have := CSSCode.numLogical_ofCheck_add HX HZ hXZ
  omega

variable [DecidableEq Q] {params : Params} {u v e s Δ : ℕ}

/-- **Syndrome extraction with a linear number of atoms, independent of redundancies.**
The retained checks are a subset of the listed checks. Syndrome bits are indexed by
the independent subset. -/
theorem Zoned.basis (h : Zoned params) (he : 0 < e) (hs : params.tMove ≤ s)
    (hr : 6 * u * 2 ^ (e - 1) ≤ v * s ^ e)
    (hn : 0 < Fintype.card Q) (hXZ : HX * HZᵀ = 0) (hΔ : 0 < Δ)
    (hX : ∀ i, hammingNorm (HX.row i) ≤ Δ) (hZ : ∀ j, hammingNorm (HZ.row j) ≤ Δ)
    (hx : ∀ q, hammingNorm (HX.col q) ≤ Δ) (hz : ∀ q, hammingNorm (HZ.col q) ≤ Δ) :
    ∃ (f : Fin HX.rank ↪ X) (g : Fin HZ.rank ↪ Z),
      (CSSCode.ofCheck HX HZ hXZ).toStabCode.IsBasis
        (CSSCode.checkGenerators (HX.submatrix f id) (HZ.submatrix g id)) ∧
      Realized params u v e s (2 * Δ) (HX.submatrix f id) (HZ.submatrix g id) := by
  obtain ⟨f, hf⟩ := basis_rows HX
  obtain ⟨g, hg⟩ := basis_rows HZ
  have hfg : HX.submatrix f id * (HZ.submatrix g id)ᵀ = 0 := by
    ext i j
    exact congrFun (congrFun hXZ (f i)) (g j)
  have heq : CSSCode.ofCheck (HX.submatrix f id) (HZ.submatrix g id) hfg =
      CSSCode.ofCheck HX HZ hXZ := CSSCode.ext hf hg
  refine ⟨f, g, ?_, ?_⟩
  · have hgen := CSSCode.ofCheck_isGeneratedBy _ _ hfg
    rw [heq] at hgen
    apply hgen.isBasis_of_card_eq
    simp [CSSCode.rank_ofCheck]
  · refine h.ldpc he hs hr ?_ hfg hΔ (fun i ↦ hX (f i)) (fun j ↦ hZ (g j))
      (fun q ↦ (hammingNorm_comp_embedding_le f (HX.col q)).trans (hx q))
      (fun q ↦ (hammingNorm_comp_embedding_le g (HZ.col q)).trans (hz q))
    simp only [Wire, Fintype.card_sum]
    omega

end AtomArray.Transport
