/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle

/-!
# Abelian two-block codes never encode exactly two qubits

Postema and Kokkelmans (arXiv:2502.17052, Lemma 3.6) prove that every non-trivial bivariate bicycle
code built from two trinomials has `k ≥ 4`. This file proves the same for every additive abelian
two-block code `CSSCode.abelianTwoBlock a b` over any finite abelian group, as soon as `a` (or `b`)
has odd weight (`numLogical_ne_two`, `four_le_numLogical`). With `k = 2 dim (ker A ∩ ker B)`
(`CSSCode.numLogical_abelianTwoBlock`, Bravyi et al. Lemma 1) it suffices that
`ker A ∩ ker B` is never one-dimensional: a one-dimensional space invariant under all translations
is spanned by the all-ones vector, and `A 1 = |a| · 1 ≠ 0`.
-/

open Matrix Finset

namespace AbelianTwoBlockDimension

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Translation of a vector. -/
def tr (g : G) (x : G → F2) : G → F2 := fun h => x (h + g)

theorem circMatrix_mulVec_tr (a : G → F2) (g : G) (x : G → F2) :
    circMatrix a *ᵥ tr g x = tr g (circMatrix a *ᵥ x) := by
  funext h
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, tr]
  exact Fintype.sum_equiv (Equiv.addRight g) _ _ fun k => by simp [add_sub_add_right_eq_sub]

theorem circMatrix_mulVec_one (a : G → F2) :
    circMatrix a *ᵥ (1 : G → F2) = fun _ => ∑ g, a g := by
  funext h
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, Pi.one_apply, mul_one]
  exact Fintype.sum_equiv (Equiv.subLeft h) _ _ fun k => rfl

/-- The common kernel of the two blocks. -/
def W (a b : G → F2) : Submodule F2 (G → F2) :=
  LinearCode.ofCheck (circMatrix a) ⊓ LinearCode.ofCheck (circMatrix b)

theorem tr_mem {a b : G → F2} {x : G → F2} (hx : x ∈ W a b) (g : G) : tr g x ∈ W a b := by
  simp only [W, Submodule.mem_inf, LinearCode.mem_ofCheck] at hx ⊢
  rw [circMatrix_mulVec_tr, circMatrix_mulVec_tr, hx.1, hx.2]
  exact ⟨rfl, rfl⟩

/-- **The common kernel is never one-dimensional** when `a` has odd weight. -/
theorem finrank_W_ne_one {a b : G → F2} (ha : ∑ g, a g = 1) :
    Module.finrank F2 (W a b) ≠ 1 := by
  intro h1
  obtain ⟨w, hw0, hspan⟩ := finrank_eq_one_iff'.1 h1
  -- every translate of `w` is a multiple of `w`, hence equal to `w`
  have htr : ∀ g : G, tr g (w : G → F2) = w := by
    intro g
    obtain ⟨c, hc⟩ := hspan ⟨tr g w, tr_mem w.property g⟩
    have hc' : c • (w : G → F2) = tr g w := congrArg Subtype.val hc
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · exfalso
      rw [zero_smul] at hc'
      apply hw0
      ext h
      have := congrFun hc' (h - g)
      simp only [tr, sub_add_cancel, Pi.zero_apply] at this
      exact this.symm
    · rw [one_smul] at hc'
      exact hc'.symm
  have hconst : (w : G → F2) = 1 := by
    obtain ⟨h0, hh0⟩ : ∃ h0, (w : G → F2) h0 ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hw0 (Subtype.ext (funext hne))
    funext h
    have := congrFun (htr (h0 - h)) h
    simp only [tr, add_sub_cancel] at this
    rw [← this, F2.eq_one_of_ne_zero hh0]
    rfl
  have hmem := w.property
  rw [hconst] at hmem
  simp only [W, Submodule.mem_inf, LinearCode.mem_ofCheck, circMatrix_mulVec_one, ha] at hmem
  exact one_ne_zero (congrFun hmem.1 0)

/-- **An abelian two-block code with an odd-weight block polynomial never has `k = 2`.** -/
theorem numLogical_ne_two {a b : G → F2} (ha : ∑ g, a g = 1) :
    (CSSCode.abelianTwoBlock a b).toStabCode.numLogical ≠ 2 := by
  rw [CSSCode.numLogical_abelianTwoBlock]
  intro h
  exact finrank_W_ne_one (b := b) ha (by change 2 * Module.finrank F2 (W a b) = 2 at h; omega)

/-- **`k` is `0` or at least `4`** (strengthening Postema–Kokkelmans, arXiv:2502.17052, Lemma 3.6,
from trinomial bivariate bicycle codes to all abelian two-block codes with an odd-weight block). -/
theorem numLogical_eq_zero_or_four_le {a b : G → F2} (ha : ∑ g, a g = 1) :
    (CSSCode.abelianTwoBlock a b).toStabCode.numLogical = 0 ∨
      4 ≤ (CSSCode.abelianTwoBlock a b).toStabCode.numLogical := by
  have h2 := numLogical_ne_two (b := b) ha
  rw [CSSCode.numLogical_abelianTwoBlock] at h2 ⊢
  change 2 * Module.finrank F2 (W a b) = 0 ∨ 4 ≤ 2 * Module.finrank F2 (W a b)
  change 2 * Module.finrank F2 (W a b) ≠ 2 at h2
  omega

end AbelianTwoBlockDimension
