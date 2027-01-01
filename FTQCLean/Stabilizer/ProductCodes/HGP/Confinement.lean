/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.CSSConfinement
import FTQCLean.Stabilizer.ProductCodes.HGP.SmallSetFlipRobust

/-!
# Confinement for the self-hypergraph product

Use Leverrier–Tillich–Zémor (arXiv:1504.00822, Corollary 9)
in the form proved by `robust_of_uniq23_ham`. Swapping the two
copies of the seed transports a short syndrome lift between the
two sectors. This establishes the component criterion for a
general Pauli error on the full data register.
-/

open CSSCode Matrix Finset StabCode

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {H : Matrix κ ι F2} {WA WB cA cB r : ℕ}

/-- The full generating family, keeping all check dependencies. -/
abbrev checks (H : Matrix κ ι F2) : (κ × ι) ⊕ (ι × κ) → Pauli (Qb κ ι) :=
  checkGenerators (hgpHX H H) (hgpHZ H H)

/-- Sparse seeds give sparse checks even for nonuniform degrees. -/
theorem checks_sparse (hA : ∀ a, #(FlipDecoder.nbr H a) ≤ cA) (hB : ∀ b, #(rn H b) ≤ cB) :
    (∀ i, (checks H i).weight ≤ cB + cA) ∧
    ∀ q, #{i | q ∈ (checks H i).support} ≤ 2 * max cA cB := by
  have hr (i) : hammingNorm (H.row i) ≤ cB := hB i
  have hc (j) : hammingNorm (H.col j) ≤ cA := hA j
  constructor
  · rintro (⟨i, j⟩ | ⟨j, i⟩)
    · rw [checks, checkGenerators_inl, GenPauli.weight_ofX, hammingNorm_row_hgpHX]
      exact Nat.add_le_add (hr _) (hc _)
    · rw [checks, checkGenerators_inr, GenPauli.weight_ofZ, hammingNorm_row_hgpHZ]
      exact Nat.add_le_add (hr _) (hc _)
  · intro q
    rw [checks, degree_checkGenerators, two_mul]
    rcases q with ⟨i, j⟩ | ⟨i, j⟩
    · rw [hammingNorm_col_hgpHX_inl, hammingNorm_col_hgpHZ_inl]
      exact Nat.add_le_add ((hc _).trans (le_max_left _ _)) ((hc _).trans (le_max_left _ _))
    · rw [hammingNorm_col_hgpHX_inr, hammingNorm_col_hgpHZ_inr]
      exact Nat.add_le_add ((hr _).trans (le_max_right _ _)) ((hr _).trans (le_max_right _ _))

/-- A light lift for the `X` checks suffices for both sectors. -/
theorem confine_of_lift {α : ℝ} (hα : 0 ≤ α)
    (hf : ∀ x : Qb κ ι → F2, hammingNorm x ≤ r →
      ∃ y, hgpHX H H *ᵥ y = hgpHX H H *ᵥ x ∧
        α * hammingNorm y ≤ hammingNorm (hgpHX H H *ᵥ x)) :
    ConfinesComponents (checks H) r 0 α := by
  refine confine_of_syndrome_lifts hα hf ?_
  intro x hx
  let σ := hgpSwapEquiv κ ι κ ι
  obtain ⟨y, hy, hle⟩ := hf (x ∘ σ.symm) (by rwa [hammingNorm_comp_equiv])
  refine ⟨y ∘ σ, ?_, ?_⟩
  · rw [hgpHZ_mulVec_eq_comp, hgpHZ_mulVec_eq_comp]
    have he : (y ∘ σ) ∘ σ.symm = y := by ext; simp
    rw [he, hy]
  · rw [hammingNorm_comp_equiv, hgpHZ_mulVec_eq_comp, hammingNorm_comp_equiv]
    exact hle

/-- A radius valid for both sectors with unequal degrees. -/
theorem confine_of_uniq23 (hA : UniqA23 H WA) (hB : UniqB23 H WB)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA)
    (hmA : max cA cB * (r + 1) ≤ cA * WA) (hmB : max cA cB * (r + 1) ≤ cB * WB) :
    ConfinesComponents (checks H) r 0 (1/3) := by
  apply confine_of_lift (by norm_num)
  intro x hx
  obtain ⟨z, hz, hle⟩ := robust_of_uniq23_ham hA hB hdegA hdegB hcA hmA hmB x
    ⟨0, (stab H).zero_mem, by rwa [add_zero, Nat.lt_succ_iff]⟩
  refine ⟨x + z, by rw [mulVec_add, hgpHX_mulVec_of_mem_stab hz, add_zero], ?_⟩
  have : (hammingNorm (x + z) : ℝ) ≤ 3 * hammingNorm (hgpHX H H *ᵥ x) := by
    exact_mod_cast hle
  linarith

end HGPSSF
