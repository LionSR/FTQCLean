/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP
import FTQCLean.Classical.LDPC.GallagerCode
import FTQCLean.Classical.LDPC.FullRank

/-!
# Hypergraph products of Gallager codes

The hypergraph product `CSSCode.hgp H H` of a parity-check matrix with independent rows has
`k²` logical qubits, `k = dim ker H`, and distance at least the minimum distance of `ker H`
(Tillich–Zémor, Theorem 15 and Proposition 14; `ker Hᵀ = 0` removes the transposed terms).
Applied to a Gallager code with redundant checks removed this gives
`exists_hgp_gallager`: **for `c ≥ 4`, `r > 0`, `16 D⁷ r⁴ ≤ n = b r` there is a quantum LDPC code
on `n² + m²` qubits, `m ≤ c b`, with at least `(n - c b)²` logical qubits, checks of weight at
most `r + c`, every qubit in at most `r + c` checks, and `X`- and `Z`-distance greater than
`D`.** With `c = 4`, `r = 8` the rate is at least `1/5` and the distance of order `N^{1/14}` in
the number `N` of qubits.

Sources: J.-P. Tillich and G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
proportional to n^{1/2}*, arXiv:0903.0566, Theorem 15 and Proposition 14; R. G. Gallager,
*Low-Density Parity-Check Codes* (1963), Chapter 2.
-/

open Matrix

namespace HGPGallager

/-- The minimum distance of the zero code is infinite. -/
theorem minDist_bot {ι : Type*} [Fintype ι] {κ : Type*} {H : Matrix κ ι F2}
    (h : ∀ y, H *ᵥ y = 0 → y = 0) :
    ClassicalCode.minDist (LinearCode.ofCheck H : Set (ι → F2)) = ⊤ := by
  refine top_le_iff.1 (ClassicalCode.le_minDist_iff.2 fun x hx y hy hxy => ?_)
  have hx0 := h x (LinearCode.mem_ofCheck.1 hx)
  have hy0 := h y (LinearCode.mem_ofCheck.1 hy)
  exact absurd (hx0.trans hy0.symm) hxy

/-- A code with no nonzero word of weight at most `D` has minimum distance greater than `D`. -/
theorem le_minDist_of {ι κ : Type*} [Fintype ι] {H : Matrix κ ι F2} {D : ℕ}
    (h : ∀ x, x ≠ 0 → H *ᵥ x = 0 → D < hammingNorm x) :
    ((D + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck H : Set (ι → F2)) := by
  refine ClassicalCode.le_minDist_iff.2 fun x hx y hy hxy => ?_
  rw [hammingDist_eq_hammingNorm, neg_add_eq_sub]
  have hsub : H *ᵥ (y - x) = 0 := by
    rw [mulVec_sub, LinearCode.mem_ofCheck.1 hx, LinearCode.mem_ofCheck.1 hy, sub_zero]
  have := h (y - x) (sub_ne_zero.2 (Ne.symm hxy)) hsub
  exact_mod_cast this

/-- **Quantum LDPC codes from Gallager codes.** -/
theorem exists_hgp_gallager {b r c D : ℕ} (hr : 0 < r) (hc : 4 ≤ c)
    (hD : 16 * D ^ 7 * r ^ 4 ≤ b * r) :
    ∃ (m : ℕ) (H : Matrix (Fin m) (Fin b × Fin r) F2), m ≤ c * b ∧
      (∀ j i, hammingNorm ((hgpHZ H H).row (j, i)) ≤ r + c) ∧
      (∀ v, hammingNorm ((hgpHZ H H).col v) ≤ r + c) ∧
      (∀ i j, hammingNorm ((hgpHX H H).row (i, j)) ≤ r + c) ∧
      (∀ v, hammingNorm ((hgpHX H H).col v) ≤ r + c) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (D + 1) ∧ (CSSCode.hgp H H).ZDistGE (D + 1) := by
  obtain ⟨H0, hrow0, hcol0, hdim0, hdist0⟩ := Gallager.exists_ldpc_code (c := c) hr hc hD
  obtain ⟨m, e, he, hker, hkerT⟩ := LDPC.exists_independent_rows H0
  set H := H0.submatrix e id
  have hm : m ≤ c * b := by
    have := Fintype.card_le_of_injective e he
    simpa using this
  have hrow : ∀ i, hammingNorm (H.row i) ≤ r := fun i => (hrow0 (e i)).le
  have hcol : ∀ q, hammingNorm (H.col q) ≤ c := by
    intro q
    rw [← hcol0 q]
    unfold hammingNorm
    refine Finset.card_le_card_of_injOn e (fun i hi => ?_) he.injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact hi
  have hcode : LinearCode.ofCheck H = LinearCode.ofCheck H0 := by
    ext x; simp only [LinearCode.mem_ofCheck]; exact hker x
  have hdistH : ((D + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (LinearCode.ofCheck H : Set (Fin b × Fin r → F2)) :=
    le_minDist_of fun x hx hHx => hdist0 x hx ((hker x).1 hHx)
  have hT : ClassicalCode.minDist (LinearCode.ofCheck Hᵀ : Set (Fin m → F2)) = ⊤ :=
    minDist_bot hkerT
  have hTdim : Module.finrank F2 (LinearCode.ofCheck Hᵀ) = 0 := by
    rw [Submodule.finrank_eq_zero]
    ext y
    simp only [LinearCode.mem_ofCheck, Submodule.mem_bot]
    exact ⟨hkerT y, fun h => h ▸ mulVec_zero _⟩
  refine ⟨m, H, hm, fun j i => ?_, fun v => ?_, fun i j => ?_, fun v => ?_, ?_, ?_, ?_⟩
  · rw [hammingNorm_row_hgpHZ]; exact Nat.add_le_add (hrow i) ((hcol j).trans (by omega))
  · rcases v with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
    · rw [hammingNorm_col_hgpHZ_inl]; exact (hcol j₂).trans (by omega)
    · rw [hammingNorm_col_hgpHZ_inr]; exact (hrow i₁).trans (by omega)
  · rw [hammingNorm_row_hgpHX]; exact Nat.add_le_add (hrow i) ((hcol j).trans (by omega))
  · rcases v with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
    · rw [hammingNorm_col_hgpHX_inl]; exact (hcol j₁).trans (by omega)
    · rw [hammingNorm_col_hgpHX_inr]; exact (hrow i₂).trans (by omega)
  · rw [CSSCode.numLogical_hgp, hTdim, mul_zero, add_zero, hcode, ← pow_two]
    exact Nat.pow_le_pow_left (by
      have : b * r ≤ Module.finrank F2 (LinearMap.ker H0.mulVecLin) + c * b := hdim0
      change b * r - c * b ≤ Module.finrank F2 (LinearMap.ker H0.mulVecLin)
      omega) 2
  · rw [← CSSCode.le_xDistance_iff]
    refine le_trans ?_ (CSSCode.min_minDist_le_xDistance_hgp H H)
    rw [hT, min_top_right]; exact hdistH
  · rw [← CSSCode.le_zDistance_iff]
    refine le_trans ?_ (CSSCode.min_minDist_le_zDistance_hgp H H)
    rw [hT, min_top_right]; exact hdistH

end HGPGallager
