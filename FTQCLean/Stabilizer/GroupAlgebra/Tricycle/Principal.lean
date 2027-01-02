/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Principal.RingStructure

/-!
# Principal triples and the reduction from `X`-logicals to `Z`-logicals

Menon et al., *Magic tricycles*, arXiv:2508.10714v2, Thm. `thm::dzdx`, asserts `d_Z ≤ d_X`. A
triple `(a, b, c)` is principal if the ideal it generates is principal. The ring `R` has
characteristic two.

## Main statements

* `Tricycle.zDistance_le_xDistance_of_isPrincipalTriple`,
  `Tricycle.numLogical_groupCode_of_isPrincipalTriple`,
  `Tricycle.finrank_ker_hMeta_of_isPrincipalTriple`: `d_Z ≤ d_X`,
  `k = 3 · dim (ker A ∩ ker B ∩ ker C)` and the metacheck count for principal triples.
* `Tricycle.isPrincipalIdealRing_addMonoidAlgebra_iff_twoTorsion_le_two`: `𝔽₂[G]` is a principal
  ideal ring iff `G` has at most two elements of order dividing two.
* `Tricycle.exists_zOfX_nontrivial_iff_twoTorsion_le_two`: the maps `zOfX` always produce a
  nontrivial `Z`-logical iff the same condition holds.
* `Tricycle.Counterexample.commuting_not_zDistance_le_xDistance`: `d_Z ≤ d_X` fails for general
  commuting matrices.
* `Tricycle.Counterexample.nonprincipal_numLogical_ne_three_mul_commonKer`: the dimension formula
  fails on `ℤ₂³`.
-/

open Finset Matrix Module

namespace Tricycle

/-! ### Part 5: `ℤ₂ × ℤ₂` obstruction lift and exact equivalences -/

namespace Counterexample

/-- Pushforward of a `V4`-vector along an injective homomorphism `ι : V4 →+ G`. -/
def liftV4 {G : Type*} [AddCommGroup G] [DecidableEq G] (ι : V4 →+ G) (v : V4 → F2) : G → F2 :=
  fun g => ∑ p : V4, if ι p = g then v p else 0

private theorem liftV4_apply_hom {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : V4 →+ G}
    (hι : Function.Injective ι) (v : V4 → F2) (p : V4) : liftV4 ι v (ι p) = v p := by
  unfold liftV4
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    have : ι q ≠ ι p := fun h => hqp (hι h)
    simp [this]
  · simp

private theorem liftV4_apply_not_mem {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : V4 →+ G}
    (v : V4 → F2) {g : G} (hg : g ∉ Set.range ι) : liftV4 ι v g = 0 := by
  unfold liftV4
  refine Finset.sum_eq_zero fun p _ => ?_
  have : ι p ≠ g := fun h => hg ⟨p, h⟩
  simp [this]

private theorem liftV4_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (ι : V4 →+ G) :
    liftV4 ι 0 = 0 := by
  funext g; simp [liftV4]

private theorem liftV4_add {G : Type*} [AddCommGroup G] [DecidableEq G] (ι : V4 →+ G)
    (u v : V4 → F2) : liftV4 ι (u + v) = liftV4 ι u + liftV4 ι v := by
  funext g
  simp only [liftV4, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

private theorem liftV4_rev {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : V4 →+ G}
    (v : V4 → F2) : rev (liftV4 ι v) = liftV4 ι (rev v) := by
  funext g
  simp only [rev_apply, liftV4]
  rw [← Equiv.sum_comp (Equiv.neg V4)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hneg : (ι (-p) = -g) ↔ (ι p = g) := by
    rw [map_neg, neg_inj]
  simp only [Equiv.neg_apply, hneg]

private theorem circMatrix_liftV4_mulVec_comp {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ι : V4 →+ G} (hι : Function.Injective ι) (a : V4 → F2) (u : G → F2)
    (p : V4) : (circMatrix (liftV4 ι a) *ᵥ u) (ι p) = (circMatrix a *ᵥ (u ∘ ι)) p := by
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, Function.comp_apply]
  have hsum_range :
      ∑ h : G, liftV4 ι a (ι p - h) * u h =
        ∑ q : V4, liftV4 ι a (ι p - ι q) * u (ι q) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
    · rw [Finset.sum_image (fun x _ y _ h => hι h)]
    · intro h _ hnot
      have hnot' : ι p - h ∉ Set.range ι := by
        rintro ⟨r, hr⟩
        apply hnot
        rw [Finset.mem_image]
        refine ⟨p - r, Finset.mem_univ _, ?_⟩
        rw [map_sub, hr]; abel
      rw [liftV4_apply_not_mem a hnot', zero_mul]
  rw [hsum_range]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← map_sub, liftV4_apply_hom hι]

private theorem circMatrix_liftV4_mulVec_liftV4 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ι : V4 →+ G} (hι : Function.Injective ι) (a v : V4 → F2) :
    circMatrix (liftV4 ι a) *ᵥ liftV4 ι v = liftV4 ι (circMatrix a *ᵥ v) := by
  funext g
  by_cases hg : g ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := hg
    rw [circMatrix_liftV4_mulVec_comp hι, liftV4_apply_hom hι]
    have hcomp : liftV4 ι v ∘ ι = v := funext (liftV4_apply_hom hι v)
    rw [hcomp]
  · rw [liftV4_apply_not_mem _ hg]
    simp only [Matrix.mulVec, dotProduct, circMatrix_apply]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_cases hh : h ∈ Set.range ι
    · obtain ⟨q, rfl⟩ := hh
      have hnot : g - ι q ∉ Set.range ι := by
        rintro ⟨r, hr⟩
        apply hg
        exact ⟨r + q, by rw [map_add, hr]; abel⟩
      rw [liftV4_apply_not_mem a hnot, zero_mul]
    · rw [liftV4_apply_not_mem v hh, mul_zero]

private theorem circMatrix_liftV4_transpose_mulVec_liftV4 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ι : V4 →+ G} (hι : Function.Injective ι) (a v : V4 → F2) :
    (circMatrix (liftV4 ι a))ᵀ *ᵥ liftV4 ι v = liftV4 ι ((circMatrix a)ᵀ *ᵥ v) := by
  calc
    (circMatrix (liftV4 ι a))ᵀ *ᵥ liftV4 ι v
        = (circMatrix (liftV4 ι a))ᵀ *ᵥ rev (rev (liftV4 ι v)) := by rw [rev_rev]
    _ = rev (circMatrix (liftV4 ι a) *ᵥ rev (liftV4 ι v)) := circMatrix_transpose_mulVec_rev _ _
    _ = rev (circMatrix (liftV4 ι a) *ᵥ liftV4 ι (rev v)) := by rw [liftV4_rev]
    _ = rev (liftV4 ι (circMatrix a *ᵥ rev v)) := by rw [circMatrix_liftV4_mulVec_liftV4 hι]
    _ = liftV4 ι (rev (circMatrix a *ᵥ rev v)) := liftV4_rev _
    _ = liftV4 ι ((circMatrix a)ᵀ *ᵥ v) := by rw [← circMatrix_transpose_mulVec_rev, rev_rev]

/-- Lift of the `ℤ₂ × ℤ₂` obstruction: for every finite abelian group `G` with
`2 < Fintype.card {g : G // g + g = 0}`, there exist `a, b, c : G → F2` and a nontrivial
`X`-logical `x ∈ C_Z.dual \ C_X` whose three induced `Z`-candidates `zOfX x 0, zOfX x 1, zOfX x 2`
all lie in `C_Z`. -/
theorem exists_all_zOfX_trivial_of_two_lt_twoTorsion {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (h2 : 2 < Fintype.card {g : G // g + g = 0}) :
    ∃ (a b c : G → F2) (x : Fin 3 × G → F2),
      x ∈ (groupCode a b c).C_Z.dual ∧
      x ∉ (groupCode a b c).C_X ∧
      ∀ j : Fin 3, zOfX x j ∈ (groupCode a b c).C_Z := by
  -- Extract two distinct nonzero 2-torsion elements `g₁, g₂ : G`.
  let t0 : {g : G // g + g = 0} := ⟨0, add_zero 0⟩
  have hcard_erase : 1 < (Finset.univ.erase t0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ]; omega
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.1 hcard_erase
  let g₁ : G := t1.val
  let g₂ : G := t2.val
  have hg1 : g₁ + g₁ = 0 := t1.property
  have hg2 : g₂ + g₂ = 0 := t2.property
  have hg1_ne : g₁ ≠ 0 := fun h => (Finset.mem_erase.1 ht1).1 (Subtype.ext h)
  have hg2_ne : g₂ ≠ 0 := fun h => (Finset.mem_erase.1 ht2).1 (Subtype.ext h)
  have hg12 : g₁ ≠ g₂ := fun h => ht12 (Subtype.ext h)
  have hg12_sum : g₁ + g₂ ≠ 0 := fun h => hg12 (by
    calc
      g₁ = g₁ + (g₂ + g₂) := by rw [hg2, add_zero]
      _ = (g₁ + g₂) + g₂ := by abel
      _ = g₂ := by rw [h, zero_add])
  have hz2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · left; rfl
    · right; rfl
  let ι : V4 →+ G :=
    { toFun := fun p => p.1.val • g₁ + p.2.val • g₂
      map_zero' := by simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        have hsmul : ∀ (x y : ZMod 2) (g : G), g + g = 0 →
            (x + y).val • g = x.val • g + y.val • g := fun x y g hg => by
          rcases hz2_cases x with rfl | rfl <;> rcases hz2_cases y with rfl | rfl
          · simp
          · simp
          · simp
          · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
            rw [h11, ZMod.val_zero, ZMod.val_one, zero_nsmul, one_nsmul, hg]
        change (a₁ + a₂).val • g₁ + (b₁ + b₂).val • g₂ =
          (a₁.val • g₁ + b₁.val • g₂) + (a₂.val • g₁ + b₂.val • g₂)
        rw [hsmul a₁ a₂ g₁ hg1, hsmul b₁ b₂ g₂ hg2]; abel }
  have hι : Function.Injective ι := by
    intro p q hpq
    have hdiff : ι (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hker : ∀ r : V4, ι r = 0 → r = 0 := fun ⟨a, b⟩ hr => by
      rcases hz2_cases a with rfl | rfl <;> rcases hz2_cases b with rfl | rfl
      · rfl
      · exfalso; apply hg2_ne; simpa [ι, ZMod.val_one] using hr
      · exfalso; apply hg1_ne; simpa [ι, ZMod.val_one] using hr
      · exfalso; apply hg12_sum; simpa [ι, ZMod.val_one] using hr
    exact sub_eq_zero.1 (hker (p - q) hdiff)
  let aG := liftV4 ι aV4
  let bG := liftV4 ι bV4
  let cG := liftV4 ι cV4
  let xG : Fin 3 × G → F2 := ofBlks aG bG 0
  obtain ⟨hxV4, hxV4_not, hzV4⟩ := nonsemisimple_xLogical_all_zOfX_trivial
  refine ⟨aG, bG, cG, xG, ?_, ?_, ?_⟩
  · rw [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck, hZ_mulVec_eq_zero_iff] at hxV4 ⊢
    obtain ⟨h0, h1, h2'⟩ := hxV4
    refine ⟨?_, ?_, ?_⟩
    · simp only [xG, blk_ofBlks_zero, blk_ofBlks_two, Matrix.mulVec_zero, add_zero, aG, cG]
      rw [circMatrix_liftV4_mulVec_liftV4 hι]
      simpa [xV4, liftV4_zero] using congrArg (liftV4 ι) h0
    · simp only [xG, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero, add_zero, bG, cG]
      rw [circMatrix_liftV4_mulVec_liftV4 hι]
      simpa [xV4, liftV4_zero] using congrArg (liftV4 ι) h1
    · simp only [xG, blk_ofBlks_zero, blk_ofBlks_one, aG, bG]
      rw [circMatrix_liftV4_mulVec_liftV4 hι, circMatrix_liftV4_mulVec_liftV4 hι, ← liftV4_add]
      simpa [xV4, liftV4_zero] using congrArg (liftV4 ι) h2'
  · intro hxG
    rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff] at hxG
    obtain ⟨u, h0, h1, h2'⟩ := hxG
    apply hxV4_not
    rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    refine ⟨u ∘ ι, funext fun p => ?_, funext fun p => ?_, funext fun p => ?_⟩
    · have := congrFun h0 (ι p)
      simpa [xV4, xG, aG, liftV4_apply_hom hι, circMatrix_liftV4_mulVec_comp hι] using this
    · have := congrFun h1 (ι p)
      simpa [xV4, xG, bG, liftV4_apply_hom hι, circMatrix_liftV4_mulVec_comp hι] using this
    · have := congrFun h2' (ι p)
      simpa [xV4, xG, cG, circMatrix_liftV4_mulVec_comp hι] using this
  · intro j
    have hj := hzV4 j
    rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hj ⊢
    obtain ⟨u, v, w, h0, h1, h2'⟩ := hj
    refine ⟨liftV4 ι u, liftV4 ι v, liftV4 ι w, ?_, ?_, ?_⟩
    · rw [circMatrix_liftV4_transpose_mulVec_liftV4 hι,
        circMatrix_liftV4_transpose_mulVec_liftV4 hι, ← liftV4_add, ← h0]
      fin_cases j <;> simp [zOfX, xG, xV4, aG, bG, liftV4_zero, liftV4_rev]
    · rw [circMatrix_liftV4_transpose_mulVec_liftV4 hι,
        circMatrix_liftV4_transpose_mulVec_liftV4 hι, ← liftV4_add, ← h1]
      fin_cases j <;> simp [zOfX, xG, xV4, aG, bG, liftV4_zero, liftV4_rev]
    · rw [circMatrix_liftV4_transpose_mulVec_liftV4 hι,
        circMatrix_liftV4_transpose_mulVec_liftV4 hι, ← liftV4_add, ← h2']
      fin_cases j <;> simp [zOfX, xG, xV4, aG, bG, liftV4_zero, liftV4_rev]

end Counterexample

/-- PIR characterization of `𝔽₂[G]` across all finite abelian groups:
`AddMonoidAlgebra F2 G` is a principal ideal ring if and only if the 2-torsion subgroup of `G`
has size at most `2` (equivalently, `G` has cyclic Sylow 2-subgroup). -/
theorem isPrincipalIdealRing_addMonoidAlgebra_iff_twoTorsion_le_two {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] :
    IsPrincipalIdealRing (AddMonoidAlgebra F2 G) ↔ Fintype.card {g : G // g + g = 0} ≤ 2 := by
  constructor
  · intro hPIR
    by_contra hnot
    have hgt : 2 < Fintype.card {g : G // g + g = 0} := by omega
    obtain ⟨a, b, c, x, hx, hnotX, hallZ⟩ :=
      Counterexample.exists_all_zOfX_trivial_of_two_lt_twoTorsion hgt
    obtain ⟨j, -, hjnot, -⟩ := exists_zLogical_of_xLogical_of_isPrincipalTriple
      (isPrincipalTriple_of_isPrincipalIdealRing (toAlg a) (toAlg b) (toAlg c)) hx hnotX
    exact hjnot (hallZ j)
  · exact isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two

/-- Dichotomy for the direct `zOfX` reduction across all finite abelian groups:
every nontrivial `X`-logical of every tricycle code `groupCode a b c` over `G` induces a
nontrivial `Z`-logical among `{zOfX x 0, zOfX x 1, zOfX x 2}` if and only if
`Fintype.card {g : G // g + g = 0} ≤ 2`. -/
theorem exists_zOfX_nontrivial_iff_twoTorsion_le_two {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    (∀ (a b c : G → F2) (x : Fin 3 × G → F2),
      x ∈ (groupCode a b c).C_Z.dual → x ∉ (groupCode a b c).C_X →
      ∃ j : Fin 3, zOfX x j ∉ (groupCode a b c).C_Z) ↔
      Fintype.card {g : G // g + g = 0} ≤ 2 := by
  constructor
  · intro hall
    by_contra hnot
    have hgt : 2 < Fintype.card {g : G // g + g = 0} := by omega
    obtain ⟨a, b, c, x, hx, hnotX, hallZ⟩ :=
      Counterexample.exists_all_zOfX_trivial_of_two_lt_twoTorsion hgt
    obtain ⟨j, hj⟩ := hall a b c x hx hnotX
    exact hj (hallZ j)
  · intro h2 a b c x hx hnotX
    have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
    obtain ⟨j, -, hjnot, -⟩ := exists_zLogical_of_xLogical_of_isPrincipalTriple
      (isPrincipalTriple_of_isPrincipalIdealRing (toAlg a) (toAlg b) (toAlg c)) hx hnotX
    exact ⟨j, hjnot⟩

/-! ### Part 6: Concrete refutations outside the principal-ideal abelian regime -/

namespace Counterexample

/-! #### 6.1 General commuting binary matrices: `d_X = 1 < 2 = d_Z` -/

/-- First `4 × 4` nilpotent binary matrix in the `d_Z > d_X` commuting-matrix refutation. -/
def matA4 : Matrix (Fin 4) (Fin 4) F2 :=
  ![![0, 0, 1, 1], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Second `4 × 4` nilpotent binary matrix in the `d_Z > d_X` commuting-matrix refutation. -/
def matB4 : Matrix (Fin 4) (Fin 4) F2 :=
  ![![0, 0, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Third `4 × 4` nilpotent binary matrix in the `d_Z > d_X` commuting-matrix refutation. -/
def matC4 : Matrix (Fin 4) (Fin 4) F2 :=
  ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem matA4_mul_matB4_comm : matA4 * matB4 = matB4 * matA4 := by decide
theorem matA4_mul_matC4_comm : matA4 * matC4 = matC4 * matA4 := by decide
theorem matB4_mul_matC4_comm : matB4 * matC4 = matC4 * matB4 := by decide

/-- The 12-qubit commuting-matrix tricycle code of `matA4, matB4, matC4`. -/
def commutingCode4 : CSSCode (Fin 3 × Fin 4) :=
  code matA4 matB4 matC4 matA4_mul_matB4_comm matA4_mul_matC4_comm matB4_mul_matC4_comm

/-- Weight-1 nontrivial `X`-logical `e_{(0, 0)}` of `commutingCode4`. -/
def xLog4 : Fin 3 × Fin 4 → F2 := fun q => if q = (0, 0) then 1 else 0

/-- Weight-2 nontrivial `Z`-logical `e_{(0, 0)} + e_{(1, 0)}` of `commutingCode4`. -/
def zLog4 : Fin 3 × Fin 4 → F2 := fun q => if q = (0, 0) ∨ q = (1, 0) then 1 else 0

/-- `commutingCode4` has `xDistance = 1`. -/
theorem commutingCode4_xDistance : commutingCode4.xDistance = 1 := by
  have hge : commutingCode4.XDistGE 1 := fun x _ hlt => by
    have hx0 : x = 0 := hammingNorm_eq_zero.1 (by omega)
    rw [hx0]; exact commutingCode4.C_X.zero_mem
  have hxZ : xLog4 ∈ commutingCode4.C_Z.dual := by
    rw [commutingCode4, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    decide
  have hxNot : xLog4 ∉ commutingCode4.C_X := by
    rw [commutingCode4, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    rintro ⟨u, h0, h1, -⟩
    have ha0 := congrFun h0 0
    have hb0 := congrFun h1 0
    have hA : (matA4 *ᵥ u) 0 = u 2 + u 3 := by
      simp [matA4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hB : (matB4 *ᵥ u) 0 = u 2 + u 3 := by
      simp [matB4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hx0 : blk xLog4 0 0 = 1 := by decide
    have hx1 : blk xLog4 1 0 = 0 := by decide
    rw [hx0, hA] at ha0
    rw [hx1, hB] at hb0
    exact one_ne_zero (ha0.trans hb0.symm)
  have hw : hammingNorm xLog4 = 1 := by decide
  exact hge.xDistance_eq hxZ hxNot hw

/-- `commutingCode4` has `zDistance = 2`. -/
theorem commutingCode4_zDistance : commutingCode4.zDistance = 2 := by
  have hge : commutingCode4.ZDistGE 2 := fun z hz hlt => by
    by_cases hw0 : hammingNorm z = 0
    · rw [hammingNorm_eq_zero.1 hw0]; exact commutingCode4.C_Z.zero_mem
    · have hw1 : hammingNorm z = 1 := by omega
      have hcard1 : (Finset.univ.filter (fun q : Fin 3 × Fin 4 => z q ≠ 0)).card = 1 := hw1
      obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.1 hcard1
      have hz_eq : z = fun q => if q = q₀ then 1 else 0 := by
        funext q
        by_cases hqq : q = q₀
        · subst hqq
          have hm : q ∈ Finset.univ.filter (fun p => z p ≠ 0) := by rw [hq₀]; simp
          have hne : z q ≠ 0 := (Finset.mem_filter.1 hm).2
          have h1 : z q = 1 := by
            generalize hb : z q = b at hne ⊢
            fin_cases b
            · exact absurd rfl hne
            · rfl
          simp [h1]
        · have hnm : q ∉ Finset.univ.filter (fun p => z p ≠ 0) := by
            rw [hq₀]; simp [hqq]
          have h0 : z q = 0 := by
            by_contra hne; exact hnm (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
          simp [hqq, h0]
      rw [hz_eq] at hz ⊢
      rw [commutingCode4, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] at hz
      rw [commutingCode4, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff]
      rcases q₀ with ⟨j, i⟩
      fin_cases j <;> fin_cases i
      · exact absurd hz (by decide)
      · exact absurd hz (by decide)
      · exact ⟨![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 0], by decide, by decide, by decide⟩
      · exact absurd hz (by decide)
      · exact absurd hz (by decide)
      · exact ⟨![0, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], by decide, by decide, by decide⟩
      · exact ⟨![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], by decide, by decide, by decide⟩
      · exact absurd hz (by decide)
      · exact absurd hz (by decide)
      · exact ⟨![1, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], by decide, by decide, by decide⟩
      · exact ⟨![0, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 0], by decide, by decide, by decide⟩
  have hzX : zLog4 ∈ commutingCode4.C_X.dual := by
    rw [commutingCode4, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    decide
  have hzNot : zLog4 ∉ commutingCode4.C_Z := by
    rw [commutingCode4, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff]
    rintro ⟨u, v, w, h0, -, -⟩
    have hc0 := congrFun h0 0
    have hz0 : blk zLog4 0 0 = 1 := by decide
    have hC0 : ∀ i : Fin 4, matC4 i 0 = 0 := by decide
    have hB0 : ∀ i : Fin 4, matB4 i 0 = 0 := by decide
    have hCB : (matC4ᵀ *ᵥ u + matB4ᵀ *ᵥ w) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hC0, hB0]
    rw [hz0, hCB] at hc0
    exact one_ne_zero hc0
  have hw : hammingNorm zLog4 = 2 := by decide
  exact hge.zDistance_eq hzX hzNot hw

/-- Refutation of `d_Z ≤ d_X` for general commuting-matrix tricycle codes:
`commutingCode4 = Tricycle.code matA4 matB4 matC4 ...` has pairwise-commuting binary matrices
(all pairwise products vanish), yet `d_X = 1 < 2 = d_Z`, so `¬ d_Z ≤ d_X`. -/
theorem commuting_not_zDistance_le_xDistance :
    commutingCode4.xDistance < commutingCode4.zDistance ∧
    ¬ commutingCode4.zDistance ≤ commutingCode4.xDistance := by
  rw [commutingCode4_xDistance, commutingCode4_zDistance]
  exact ⟨by decide, by decide⟩

/-! #### 6.2 Non-principal `ℤ₂³` refutation of `k = 3 · dim(ker A ∩ ker B ∩ ker C)` -/

/-- The elementary abelian 2-group `ℤ₂³` (order `8`, non-cyclic Sylow 2-subgroup). -/
abbrev V8 := ZMod 2 × ZMod 2 × ZMod 2

/-- `a = (1 + g₁)(1 + g₂)` in `𝔽₂[ℤ₂³]`: indicator of the `z = 0` plane. -/
def aV8 : V8 → F2 := fun p => if p.2.2 = 0 then 1 else 0

/-- `b = (1 + g₂)(1 + g₃)` in `𝔽₂[ℤ₂³]`: indicator of the `x = 0` plane. -/
def bV8 : V8 → F2 := fun p => if p.1 = 0 then 1 else 0

/-- `c = (1 + g₁)(1 + g₃)` in `𝔽₂[ℤ₂³]`: indicator of the `y = 0` plane. -/
def cV8 : V8 → F2 := fun p => if p.2.1 = 0 then 1 else 0

private def sliceA (v : V8 → F2) (z : ZMod 2) : F2 :=
  ∑ x : ZMod 2, ∑ y : ZMod 2, v (x, y, z)

private def sliceB (v : V8 → F2) (x : ZMod 2) : F2 :=
  ∑ y : ZMod 2, ∑ z : ZMod 2, v (x, y, z)

private def sliceC (v : V8 → F2) (y : ZMod 2) : F2 :=
  ∑ x : ZMod 2, ∑ z : ZMod 2, v (x, y, z)

private theorem sum_zmod2 (f : ZMod 2 → F2) : (∑ t : ZMod 2, f t) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private theorem circMatrix_aV8_mulVec (v : V8 → F2) (x y z : ZMod 2) :
    (circMatrix aV8 *ᵥ v) (x, y, z) = sliceA v z := by
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, aV8, sliceA, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [sum_zmod2]
  fin_cases z
  · change (if (0 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (x', y', 0) +
      (if (0 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (x', y', 1) = v (x', y', 0)
    simp
  · change (if (1 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (x', y', 0) +
      (if (1 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (x', y', 1) = v (x', y', 1)
    simp

private theorem circMatrix_bV8_mulVec (v : V8 → F2) (x y z : ZMod 2) :
    (circMatrix bV8 *ᵥ v) (x, y, z) = sliceB v x := by
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, bV8, sliceB, Fintype.sum_prod_type]
  rw [sum_zmod2]
  fin_cases x
  · change (∑ y', ∑ z', (if (0 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (0, y', z')) +
      (∑ y', ∑ z', (if (0 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (1, y', z')) =
      ∑ y', ∑ z', v (0, y', z')
    simp
  · change (∑ y', ∑ z', (if (1 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (0, y', z')) +
      (∑ y', ∑ z', (if (1 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (1, y', z')) =
      ∑ y', ∑ z', v (1, y', z')
    simp

private theorem circMatrix_cV8_mulVec (v : V8 → F2) (x y z : ZMod 2) :
    (circMatrix cV8 *ᵥ v) (x, y, z) = sliceC v y := by
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, cV8, sliceC, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [sum_zmod2]
  fin_cases y
  · change (∑ z', (if (0 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (x', 0, z')) +
      (∑ z', (if (0 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (x', 1, z')) =
      ∑ z', v (x', 0, z')
    simp
  · change (∑ z', (if (1 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (x', 0, z')) +
      (∑ z', (if (1 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (x', 1, z')) =
      ∑ z', v (x', 1, z')
    simp

private theorem circMatrix_aV8_transpose : (circMatrix aV8)ᵀ = circMatrix aV8 := by decide
private theorem circMatrix_bV8_transpose : (circMatrix bV8)ᵀ = circMatrix bV8 := by decide
private theorem circMatrix_cV8_transpose : (circMatrix cV8)ᵀ = circMatrix cV8 := by decide

private theorem slice_total_ab (v : V8 → F2) :
    sliceA v 0 + sliceA v 1 = sliceB v 0 + sliceB v 1 := by
  simp only [sliceA, sliceB, sum_zmod2]
  ring

private theorem slice_total_ac (v : V8 → F2) :
    sliceA v 0 + sliceA v 1 = sliceC v 0 + sliceC v 1 := by
  simp only [sliceA, sliceC, sum_zmod2]
  ring

private theorem finrank_commonKer_V8 :
    Module.finrank F2 (commonKer aV8 bV8 cV8) = 4 := by
  let L : (V8 → F2) →ₗ[F2] (Fin 4 → F2) :=
    { toFun := fun v => ![sliceA v 0, sliceA v 1, sliceB v 0, sliceC v 0]
      map_add' := fun u v => by
        funext i
        fin_cases i <;> simp [sliceA, sliceB, sliceC, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        funext i
        fin_cases i <;> simp [sliceA, sliceB, sliceC, smul_eq_mul, Finset.mul_sum] }
  have hker : LinearMap.ker L = commonKer aV8 bV8 cV8 := by
    ext v
    simp only [LinearMap.mem_ker, commonKer, Submodule.mem_inf, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have ha0 : sliceA v 0 = 0 := congrFun hv 0
      have ha1 : sliceA v 1 = 0 := congrFun hv 1
      have hb0 : sliceB v 0 = 0 := congrFun hv 2
      have hc0 : sliceC v 0 = 0 := congrFun hv 3
      have hb1 : sliceB v 1 = 0 := by
        have h := slice_total_ab v; rw [ha0, ha1, hb0, zero_add, zero_add] at h; exact h.symm
      have hc1 : sliceC v 1 = 0 := by
        have h := slice_total_ac v; rw [ha0, ha1, hc0, zero_add, zero_add] at h; exact h.symm
      refine ⟨⟨funext fun ⟨x, y, z⟩ => ?_, funext fun ⟨x, y, z⟩ => ?_⟩, funext fun ⟨x, y, z⟩ => ?_⟩
      · rw [circMatrix_aV8_mulVec]; fin_cases z <;> assumption
      · rw [circMatrix_bV8_mulVec]; fin_cases x <;> assumption
      · rw [circMatrix_cV8_mulVec]; fin_cases y <;> assumption
    · rintro ⟨⟨ha, hb⟩, hc⟩
      funext i
      fin_cases i
      · simpa [L, circMatrix_aV8_mulVec] using congrFun ha (0, 0, 0)
      · simpa [L, circMatrix_aV8_mulVec] using congrFun ha (0, 0, 1)
      · simpa [L, circMatrix_bV8_mulVec] using congrFun hb (0, 0, 0)
      · simpa [L, circMatrix_cV8_mulVec] using congrFun hc (0, 0, 0)
  have hsurj : Function.Surjective L := fun w => by
    let e0 : V8 → F2 := fun p => if p = (1, 1, 0) then 1 else 0
    let e1 : V8 → F2 := fun p => if p = (1, 1, 1) then 1 else 0
    let e2 : V8 → F2 := fun p => if p = (0, 1, 0) ∨ p = (1, 1, 0) then 1 else 0
    let e3 : V8 → F2 := fun p => if p = (1, 0, 0) ∨ p = (1, 1, 0) then 1 else 0
    have h0 : L e0 = ![1, 0, 0, 0] := by decide
    have h1 : L e1 = ![0, 1, 0, 0] := by decide
    have h2 : L e2 = ![0, 0, 1, 0] := by decide
    have h3 : L e3 = ![0, 0, 0, 1] := by decide
    refine ⟨w 0 • e0 + w 1 • e1 + w 2 • e2 + w 3 • e3, ?_⟩
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1, h2, h3]
    funext i; fin_cases i <;> simp
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hrn
  have hcard8 : Fintype.card V8 = 8 := by decide
  rw [hcard8, Fintype.card_fin] at hrn
  omega

private theorem finrank_C_X_V8 :
    Module.finrank F2 (groupCode aV8 bV8 cV8).C_X = 4 := by
  let T : (V8 → F2) →ₗ[F2] (Fin 3 × V8 → F2) :=
    { toFun := fun y => ofBlks (circMatrix aV8 *ᵥ y) (circMatrix bV8 *ᵥ y) (circMatrix cV8 *ᵥ y)
      map_add' := fun y₁ y₂ => by
        funext ⟨j, x⟩
        fin_cases j <;> simp [ofBlks, Matrix.mulVec_add]
      map_smul' := fun r y => by
        funext ⟨j, x⟩
        fin_cases j <;> simp [ofBlks, Matrix.mulVec_smul] }
  have hrange : LinearMap.range T = (groupCode aV8 bV8 cV8).C_X := by
    ext x
    rw [LinearMap.mem_range, groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl, rfl, rfl⟩
    · rintro ⟨y, h0, h1, h2⟩
      refine ⟨y, funext fun ⟨j, k⟩ => ?_⟩
      fin_cases j
      · exact (congrFun h0 k).symm
      · exact (congrFun h1 k).symm
      · exact (congrFun h2 k).symm
  have hker : LinearMap.ker T = commonKer aV8 bV8 cV8 := by
    ext y
    simp only [LinearMap.mem_ker, commonKer, Submodule.mem_inf, Matrix.mulVecLin_apply]
    constructor
    · intro hy
      exact ⟨⟨funext fun k => congrFun hy (0, k), funext fun k => congrFun hy (1, k)⟩,
        funext fun k => congrFun hy (2, k)⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      funext ⟨j, k⟩
      fin_cases j
      · exact congrFun h0 k
      · exact congrFun h1 k
      · exact congrFun h2 k
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, hker, finrank_commonKer_V8, Module.finrank_fintype_fun_eq_card] at hrn
  have hcard8 : Fintype.card V8 = 8 := by decide
  rw [hcard8] at hrn
  omega

private theorem finrank_C_Z_V8 :
    Module.finrank F2 (groupCode aV8 bV8 cV8).C_Z = 6 := by
  let bit : ZMod 2 → F2 := fun t => if t = 0 then 0 else 1
  let Ψ : (Fin 6 → F2) →ₗ[F2] (Fin 3 × V8 → F2) :=
    { toFun := fun p ⟨j, x, y, z⟩ =>
        match j with
        | ⟨0, _⟩ => p 0 + bit y * p 1 + bit x * p 2
        | ⟨1, _⟩ => p 3 + bit y * p 4 + bit z * p 2
        | ⟨2, _⟩ => p 5 + bit z * p 1 + bit x * p 4
      map_add' := fun p q => by
        funext ⟨j, x, y, z⟩
        fin_cases j <;> simp only [Pi.add_apply] <;> ring
      map_smul' := fun r p => by
        funext ⟨j, x, y, z⟩
        fin_cases j <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : p 0 = 0 := by simpa [Ψ, bit] using congrFun hp (0, (0, 0, 0))
    have h1 : p 0 + p 1 = 0 := by simpa [Ψ, bit] using congrFun hp (0, (0, 1, 0))
    have h2 : p 0 + p 2 = 0 := by simpa [Ψ, bit] using congrFun hp (0, (1, 0, 0))
    have h3 : p 3 = 0 := by simpa [Ψ, bit] using congrFun hp (1, (0, 0, 0))
    have h4 : p 3 + p 4 = 0 := by simpa [Ψ, bit] using congrFun hp (1, (0, 1, 0))
    have h5 : p 5 = 0 := by simpa [Ψ, bit] using congrFun hp (2, (0, 0, 0))
    rw [h0, zero_add] at h1 h2
    rw [h3, zero_add] at h4
    funext i
    fin_cases i <;> assumption
  have hΨ_range : LinearMap.range Ψ = (groupCode aV8 bV8 cV8).C_Z := by
    apply le_antisymm
    · rw [LinearMap.range_le_iff_comap, eq_top_iff]
      intro p _
      have hp_decomp : p =
          p 0 • ![1, 0, 0, 0, 0, 0] + p 1 • ![0, 1, 0, 0, 0, 0] +
          p 2 • ![0, 0, 1, 0, 0, 0] + p 3 • ![0, 0, 0, 1, 0, 0] +
          p 4 • ![0, 0, 0, 0, 1, 0] + p 5 • ![0, 0, 0, 0, 0, 1] := by
        funext i; fin_cases i <;> simp
      change Ψ p ∈ (groupCode aV8 bV8 cV8).C_Z
      rw [hp_decomp]
      simp only [map_add, map_smul]
      have hbasis : ∀ (q : Fin 6 → F2) (u v w : V8 → F2),
          (∀ x y z, Ψ q (0, (x, y, z)) = (circMatrix cV8 *ᵥ u + circMatrix bV8 *ᵥ w) (x, y, z)) →
          (∀ x y z, Ψ q (1, (x, y, z)) = (circMatrix cV8 *ᵥ v + circMatrix aV8 *ᵥ w) (x, y, z)) →
          (∀ x y z, Ψ q (2, (x, y, z)) = (circMatrix aV8 *ᵥ u + circMatrix bV8 *ᵥ v) (x, y, z)) →
          Ψ q ∈ (groupCode aV8 bV8 cV8).C_Z := fun q u v w hb0 hb1 hb2 => by
        rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff,
          circMatrix_aV8_transpose, circMatrix_bV8_transpose, circMatrix_cV8_transpose]
        exact ⟨u, v, w, funext fun ⟨x, y, z⟩ => hb0 x y z,
          funext fun ⟨x, y, z⟩ => hb1 x y z, funext fun ⟨x, y, z⟩ => hb2 x y z⟩
      have hm0 : Ψ ![1, 0, 0, 0, 0, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ (fun t => if t = (0, 0, 0) ∨ t = (0, 1, 0) then 1 else 0) 0 0
          (by decide) (by decide) (by decide)
      have hm1 : Ψ ![0, 1, 0, 0, 0, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ (fun t => if t = (0, 1, 1) then 1 else 0) 0 0
          (by decide) (by decide) (by decide)
      have hm2 : Ψ ![0, 0, 1, 0, 0, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ 0 0 (fun t => if t = (1, 0, 1) then 1 else 0)
          (by decide) (by decide) (by decide)
      have hm3 : Ψ ![0, 0, 0, 1, 0, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ 0 (fun t => if t = (0, 0, 0) ∨ t = (0, 1, 0) then 1 else 0) 0
          (by decide) (by decide) (by decide)
      have hm4 : Ψ ![0, 0, 0, 0, 1, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ 0 (fun t => if t = (1, 1, 0) then 1 else 0) 0
          (by decide) (by decide) (by decide)
      have hm5 : Ψ ![0, 0, 0, 0, 0, 1] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ (fun t => if t = (0, 0, 0) ∨ t = (0, 0, 1) then 1 else 0) 0 0
          (by decide) (by decide) (by decide)
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hm0)
          (Submodule.smul_mem _ _ hm1)) (Submodule.smul_mem _ _ hm2))
        (Submodule.smul_mem _ _ hm3)) (Submodule.smul_mem _ _ hm4))
        (Submodule.smul_mem _ _ hm5)
    · intro z hz
      rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff,
        circMatrix_aV8_transpose, circMatrix_bV8_transpose, circMatrix_cV8_transpose] at hz
      obtain ⟨u, v, w, h0, h1, h2⟩ := hz
      let p : Fin 6 → F2 := ![
        sliceC u 0 + sliceB w 0,
        sliceC u 0 + sliceC u 1,
        sliceB w 0 + sliceB w 1,
        sliceC v 0 + sliceA w 0,
        sliceC v 0 + sliceC v 1,
        sliceA u 0 + sliceB v 0]
      refine ⟨p, funext fun ⟨j, x, y, z'⟩ => ?_⟩
      have hu := slice_total_ac u
      have hv_ab := slice_total_ab v
      have hv_ac := slice_total_ac v
      have hw := slice_total_ab w
      have hchar : ∀ a b : F2, a + a + b = b := fun a b => by rw [F2.add_self, zero_add]
      have hbit0 : bit 0 = 0 := rfl
      have hbit1 : bit 1 = 1 := by decide
      fin_cases j
      · dsimp only
        have heval := congrFun h0 (x, y, z')
        simp only [blk, Pi.add_apply, circMatrix_cV8_mulVec, circMatrix_bV8_mulVec] at heval
        change p 0 + bit y * p 1 + bit x * p 2 = z (0, (x, y, z'))
        rw [heval]
        fin_cases x <;> fin_cases y
        · change p 0 + bit 0 * p 1 + bit 0 * p 2 = sliceC u 0 + sliceB w 0
          simp [p, hbit0]
        · change p 0 + bit 1 * p 1 + bit 0 * p 2 = sliceC u 1 + sliceB w 0
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          calc
            sliceC u 0 + sliceB w 0 + (sliceC u 0 + sliceC u 1)
                = (sliceC u 0 + sliceC u 0) + (sliceC u 1 + sliceB w 0) := by ring
            _ = sliceC u 1 + sliceB w 0 := by rw [F2.add_self, zero_add]
        · change p 0 + bit 0 * p 1 + bit 1 * p 2 = sliceC u 0 + sliceB w 1
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          calc
            sliceC u 0 + sliceB w 0 + (sliceB w 0 + sliceB w 1)
                = (sliceB w 0 + sliceB w 0) + (sliceC u 0 + sliceB w 1) := by ring
            _ = sliceC u 0 + sliceB w 1 := by rw [F2.add_self, zero_add]
        · change p 0 + bit 1 * p 1 + bit 1 * p 2 = sliceC u 1 + sliceB w 1
          simp only [p, hbit1, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc
            sliceC u 0 + sliceB w 0 + (sliceC u 0 + sliceC u 1) + (sliceB w 0 + sliceB w 1)
                = (sliceC u 0 + sliceC u 0) + (sliceB w 0 + sliceB w 0) +
                    (sliceC u 1 + sliceB w 1) := by ring
            _ = sliceC u 1 + sliceB w 1 := by rw [F2.add_self, F2.add_self, zero_add, zero_add]
      · dsimp only
        have heval := congrFun h1 (x, y, z')
        simp only [blk, Pi.add_apply, circMatrix_cV8_mulVec, circMatrix_aV8_mulVec] at heval
        change p 3 + bit y * p 4 + bit z' * p 2 = z (1, (x, y, z'))
        rw [heval]
        fin_cases y <;> fin_cases z'
        · change p 3 + bit 0 * p 4 + bit 0 * p 2 = sliceC v 0 + sliceA w 0
          simp [p, hbit0]
        · change p 3 + bit 0 * p 4 + bit 1 * p 2 = sliceC v 0 + sliceA w 1
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val]
          calc
            sliceC v 0 + sliceA w 0 + (sliceB w 0 + sliceB w 1)
                = sliceC v 0 + sliceA w 0 + (sliceA w 0 + sliceA w 1) := by rw [← hw]
            _ = (sliceA w 0 + sliceA w 0) + (sliceC v 0 + sliceA w 1) := by ring
            _ = sliceC v 0 + sliceA w 1 := by rw [F2.add_self, zero_add]
        · change p 3 + bit 1 * p 4 + bit 0 * p 2 = sliceC v 1 + sliceA w 0
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val]
          calc
            sliceC v 0 + sliceA w 0 + (sliceC v 0 + sliceC v 1)
                = (sliceC v 0 + sliceC v 0) + (sliceC v 1 + sliceA w 0) := by ring
            _ = sliceC v 1 + sliceA w 0 := by rw [F2.add_self, zero_add]
        · change p 3 + bit 1 * p 4 + bit 1 * p 2 = sliceC v 1 + sliceA w 1
          simp only [p, hbit1, one_mul, Matrix.cons_val]
          calc
            sliceC v 0 + sliceA w 0 + (sliceC v 0 + sliceC v 1) + (sliceB w 0 + sliceB w 1)
                = sliceC v 0 + sliceA w 0 + (sliceC v 0 + sliceC v 1) +
                    (sliceA w 0 + sliceA w 1) := by rw [← hw]
            _ = (sliceC v 0 + sliceC v 0) + (sliceA w 0 + sliceA w 0) +
                    (sliceC v 1 + sliceA w 1) := by ring
            _ = sliceC v 1 + sliceA w 1 := by rw [F2.add_self, F2.add_self, zero_add, zero_add]
      · dsimp only
        have heval := congrFun h2 (x, y, z')
        simp only [blk, Pi.add_apply, circMatrix_aV8_mulVec, circMatrix_bV8_mulVec] at heval
        change p 5 + bit z' * p 1 + bit x * p 4 = z (2, (x, y, z'))
        rw [heval]
        fin_cases x <;> fin_cases z'
        · change p 5 + bit 0 * p 1 + bit 0 * p 4 = sliceA u 0 + sliceB v 0
          simp [p, hbit0]
        · change p 5 + bit 1 * p 1 + bit 0 * p 4 = sliceA u 1 + sliceB v 0
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val]
          calc
            sliceA u 0 + sliceB v 0 + (sliceC u 0 + sliceC u 1)
                = sliceA u 0 + sliceB v 0 + (sliceA u 0 + sliceA u 1) := by rw [← hu]
            _ = (sliceA u 0 + sliceA u 0) + (sliceA u 1 + sliceB v 0) := by ring
            _ = sliceA u 1 + sliceB v 0 := by rw [F2.add_self, zero_add]
        · change p 5 + bit 0 * p 1 + bit 1 * p 4 = sliceA u 0 + sliceB v 1
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val]
          calc
            sliceA u 0 + sliceB v 0 + (sliceC v 0 + sliceC v 1)
                = sliceA u 0 + sliceB v 0 + (sliceB v 0 + sliceB v 1) := by rw [← hv_ac, hv_ab]
            _ = (sliceB v 0 + sliceB v 0) + (sliceA u 0 + sliceB v 1) := by ring
            _ = sliceA u 0 + sliceB v 1 := by rw [F2.add_self, zero_add]
        · change p 5 + bit 1 * p 1 + bit 1 * p 4 = sliceA u 1 + sliceB v 1
          simp only [p, hbit1, one_mul, Matrix.cons_val]
          calc
            sliceA u 0 + sliceB v 0 + (sliceC u 0 + sliceC u 1) + (sliceC v 0 + sliceC v 1)
                = sliceA u 0 + sliceB v 0 + (sliceA u 0 + sliceA u 1) +
                    (sliceB v 0 + sliceB v 1) := by rw [← hu, ← hv_ac, hv_ab]
            _ = (sliceA u 0 + sliceA u 0) + (sliceB v 0 + sliceB v 0) +
                    (sliceA u 1 + sliceB v 1) := by ring
            _ = sliceA u 1 + sliceB v 1 := by rw [F2.add_self, F2.add_self, zero_add, zero_add]
  rw [← hΨ_range, LinearMap.finrank_range_of_inj hΨ_inj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- Refutation of `k = 3 · dim(ker A ∩ ker B ∩ ker C)` outside the principal-ideal regime:
over `G = ℤ₂³` with `a = (1 + g₁)(1 + g₂)`, `b = (1 + g₂)(1 + g₃)`, `c = (1 + g₁)(1 + g₃)`,
the tricycle code has `dim(ker A ∩ ker B ∩ ker C) = 4` yet `k = 14 ≠ 12 = 3 · 4` (not even
divisible by `3`). -/
theorem nonprincipal_numLogical_ne_three_mul_commonKer :
    (groupCode aV8 bV8 cV8).toStabCode.numLogical = 14 ∧
    Module.finrank F2 (commonKer aV8 bV8 cV8) = 4 ∧
    (groupCode aV8 bV8 cV8).toStabCode.numLogical ≠
      3 * Module.finrank F2 (commonKer aV8 bV8 cV8) := by
  have hk_add := (groupCode aV8 bV8 cV8).numLogical_toStabCode_add
  have hcard : Fintype.card (Fin 3 × V8) = 24 := by decide
  rw [hcard, finrank_C_X_V8, finrank_C_Z_V8] at hk_add
  have hck := finrank_commonKer_V8
  exact ⟨by omega, hck, by omega⟩

end Counterexample

end Tricycle
