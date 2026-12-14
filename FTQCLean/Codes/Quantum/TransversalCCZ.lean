/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ReedMuller
import FTQCLean.FT.Transversal

/-!
# Transversal `CCZ` gates and the trilinear-form criterion for CSS codes

This file develops the general theory of transversal non-Clifford controlled-controlled-`Z`
(`CCZ`) gates on CSS codes and instantiates it on two canonical fault-tolerant quantum codes:

1. **General 3-block transversal `CCZ` and the trilinear-form criterion**:
   On three CSS code blocks `CSSCode.threeBlock C₀ C₁ C₂` on `Fin 3 × ι`, the transversal gate
   `Clifford.transversalCCZ ι = ∏ i, CCZ_{(0, i), (1, i), (2, i)}` is a unitary involution in the
   third level `C_3` of the Clifford hierarchy, and is fault-tolerant (blockwise
   non-error-spreading: an error supported on `S` maps to an error supported on
   `Finset.univ ×ˢ S.image Prod.snd`).
   Using the symmetric binary trilinear overlap form `trilinearForm u v w = ∑ i, u i * v i * w i`,
   we prove the full if-and-only-if **trilinear-form criterion** (`CSSCode.SatisfiesTrilinear`):
   transversal `CCZ` preserves the three-block code space if and only if it acts diagonally on every
   coset state `|u + C₀.C_X⟩ ⊗ |v + C₁.C_X⟩ ⊗ |w + C₂.C_X⟩` (`u ∈ C₀.C_Z⊥`, `v ∈ C₁.C_Z⊥`,
   `w ∈ C₂.C_Z⊥`), if and only if `trilinearForm` vanishes whenever at least one of its three
   arguments is an `X`-stabilizer and the other two lie in `C_k.C_Z⊥`, in which case its exact
   eigenvalue on the coset state `(u, v, w)` is `(-1)^(trilinearForm u v w)`.

2. **3-block transversal logical `CCZ` on `QRM15` (`[[15, 1, 3]]`)**:
   From the triorthogonality and weight-divisibility properties of the punctured quantum Reed-Muller
   code `QRM15` (`8 ∣ wt(x)`, `4 ∣ wt(xy)`, `2 ∣ wt(xyz)` for `x, y, z ∈ QRM15.C_X`), we prove
   `QRM15.satisfiesTrilinear` and `trilinearForm (a • 1) (b • 1) (c • 1) = a * b * c` (since
   `15 ≡ 1 (mod 2)`). Consequently, `Clifford.transversalCCZ` preserves the three-block code space
   and acts as exact transversal logical `CCZ` on the 8 logical basis states `|a, b, c⟩`.

3. **Intra-block transversal logical `CCZ` on the `[[8, 3, 2]]` 3D cube code (`Cube832`)**:
   On the 3D cube code `quantumReedMuller_0_1_3 = QRM(0, 1, 3)` (`[[8, 3, 2]]`, used in
   neutral-atom fault-tolerant demonstrations by Bluvstein et al., Nature 2023/2025), applying `T`
   (`R_{π/8}`) on the 4 even-parity vertices and `T†` (`R_{-π/8}`) on the 4 odd-parity vertices
   yields a single-block transversal unitary `Cube832.transversalAltT ∈ C_3` whose global phase
   cancels identically (`e^{-4 i π/8} e^{+4 i π/8} = 1`). It preserves the code space and acts on
   the 8 orthogonal logical basis states
   `|a₀, a₁, a₂⟩ = cosetState (fun x => a₀ x₀ + a₁ x₁ + a₂ x₂)` with exact eigenvalue
   `(-1)^(a₀ a₁ a₂)` — implementing intra-block transversal logical `CCZ` with zero global phase
   and zero error spread.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Chapter 13; A. Kubica, B. Yoshida, and F. Pastawski (2015); D. Bluvstein et al.
(Nature 2023/2025); general CSS trilinear criterion (arXiv:2508.10714).

## Main definitions

* `pack3`: packs three binary vectors `u, v, w : ι → F2` into a three-block vector `Fin 3 × ι → F2`.
* `CSSCode.threeBlock`: three independent CSS code blocks `C₀, C₁, C₂` on `Fin 3 × ι`.
* `Clifford.transversalCCZ`: transversal `CCZ` across three blocks `Fin 3 × ι`.
* `trilinearForm`: the symmetric `F2`-valued trilinear overlap form `∑ i, u i * v i * w i`.
* `CSSCode.SatisfiesTrilinear`: the general trilinear vanishing condition for transversal `CCZ`.
* `Cube832.transversalAltT`: alternating `T / T†` transversal gate on the 8 vertices of the 3-cube.
* `Cube832.linWord`, `Cube832.logicalBasis`: the 8 logical basis states of `[[8, 3, 2]]`.

## Main statements

* `Clifford.transversalCCZ_mem_unitaryGroup`, `Clifford.transversalCCZ_eq_prod`,
  `Clifford.transversalCCZ_mem_hierarchy_three`: unitarity, product factorization, and `C_3`
  membership of transversal `CCZ`.
* `FT.isSupportedOn_conj_transversalCCZ`, `FT.card_filter_block_conj_transversalCCZ_le`:
  blockwise non-error-spreading (fault tolerance) of transversal `CCZ`.
* `trilinearForm_add_left`, `trilinearForm_add_mid`, `trilinearForm_add_right`,
  `trilinearForm_comm_left`, `trilinearForm_comm_right`: trilinearity and symmetry of
  `trilinearForm`.
* `CSSCode.SatisfiesTrilinear.transversalCCZ_mulVec_cosetState`,
  `CSSCode.transversalCCZ_mulVec_cosetState_iff`,
  `CSSCode.satisfiesTrilinear_iff_forall_exists_smul`,
  `CSSCode.SatisfiesTrilinear.map_codeSpace_transversalCCZ`,
  `CSSCode.map_codeSpace_transversalCCZ_iff`: the full if-and-only-if trilinear-form criterion for
  transversal `CCZ` on arbitrary CSS codes.
* `QRM15.satisfiesTrilinear`, `QRM15.trilinearForm_logical`, `QRM15.transversalCCZ_logical`,
  `QRM15.map_codeSpace_transversalCCZ`: exact 3-block transversal logical `CCZ` on `QRM15`.
* `Cube832.transversalAltT_mem_unitaryGroup`, `Cube832.transversalAltT_mem_hierarchy_three`,
  `Cube832.star_logicalBasis_dotProduct_eq_zero`, `Cube832.span_logicalBasis_eq_codeSpace`,
  `Cube832.transversalAltT_mulVec_logicalBasis`, `Cube832.map_codeSpace_transversalAltT`:
  exact intra-block transversal logical `CCZ` on the `[[8, 3, 2]]` 3D cube code.
-/

open Finset Matrix

/-! ### Part 1: Three-block CSS codes and `pack3` -/

/-- Pack three binary vectors `u, v, w : ι → F2` into a three-block vector on `Fin 3 × ι`. -/
def pack3 {ι : Type*} (u v w : ι → F2) : Fin 3 × ι → F2 :=
  fun p => ![u, v, w] p.1 p.2

@[simp] theorem pack3_zero_fst {ι : Type*} (u v w : ι → F2) (i : ι) :
    pack3 u v w (0, i) = u i :=
  rfl

@[simp] theorem pack3_one_fst {ι : Type*} (u v w : ι → F2) (i : ι) :
    pack3 u v w (1, i) = v i :=
  rfl

@[simp] theorem pack3_two_fst {ι : Type*} (u v w : ι → F2) (i : ι) :
    pack3 u v w (2, i) = w i :=
  rfl

theorem pack3_zero {ι : Type*} : pack3 (0 : ι → F2) 0 0 = 0 := by
  funext ⟨k, i⟩
  fin_cases k <;> rfl

theorem pack3_add {ι : Type*} (u u' v v' w w' : ι → F2) :
    pack3 (u + u') (v + v') (w + w') = pack3 u v w + pack3 u' v' w' := by
  funext ⟨k, i⟩
  fin_cases k <;> rfl

theorem pack3_sub {ι : Type*} (u u' v v' w w' : ι → F2) :
    pack3 (u - u') (v - v') (w - w') = pack3 u v w - pack3 u' v' w' := by
  funext ⟨k, i⟩
  fin_cases k <;> rfl

theorem pack3_eta {ι : Type*} (s : Fin 3 × ι → F2) :
    pack3 (fun i => s (0, i)) (fun i => s (1, i)) (fun i => s (2, i)) = s := by
  funext ⟨k, i⟩
  fin_cases k <;> rfl

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- Three independent CSS code blocks `C₀`, `C₁`, `C₂` on the register `Fin 3 × ι`, where the
`X`-stabilizers (resp. `Z`-stabilizers) are the vectors whose slices on blocks `0, 1, 2` lie in
`C₀.C_X, C₁.C_X, C₂.C_X` (resp. `C₀.C_Z, C₁.C_Z, C₂.C_Z`). -/
def threeBlock (C₀ C₁ C₂ : CSSCode ι) : CSSCode (Fin 3 × ι) where
  C_X :=
    { carrier := {x | (fun i => x (0, i)) ∈ C₀.C_X ∧
                      (fun i => x (1, i)) ∈ C₁.C_X ∧
                      (fun i => x (2, i)) ∈ C₂.C_X}
      add_mem' := fun hx hy =>
        ⟨C₀.C_X.add_mem hx.1 hy.1, C₁.C_X.add_mem hx.2.1 hy.2.1, C₂.C_X.add_mem hx.2.2 hy.2.2⟩
      zero_mem' := ⟨C₀.C_X.zero_mem, C₁.C_X.zero_mem, C₂.C_X.zero_mem⟩
      smul_mem' := fun c _ hx =>
        ⟨C₀.C_X.smul_mem c hx.1, C₁.C_X.smul_mem c hx.2.1, C₂.C_X.smul_mem c hx.2.2⟩ }
  C_Z :=
    { carrier := {z | (fun i => z (0, i)) ∈ C₀.C_Z ∧
                      (fun i => z (1, i)) ∈ C₁.C_Z ∧
                      (fun i => z (2, i)) ∈ C₂.C_Z}
      add_mem' := fun hz hw =>
        ⟨C₀.C_Z.add_mem hz.1 hw.1, C₁.C_Z.add_mem hz.2.1 hw.2.1, C₂.C_Z.add_mem hz.2.2 hw.2.2⟩
      zero_mem' := ⟨C₀.C_Z.zero_mem, C₁.C_Z.zero_mem, C₂.C_Z.zero_mem⟩
      smul_mem' := fun c _ hz =>
        ⟨C₀.C_Z.smul_mem c hz.1, C₁.C_Z.smul_mem c hz.2.1, C₂.C_Z.smul_mem c hz.2.2⟩ }
  orth := by
    intro x hx
    rw [LinearCode.mem_dual]
    intro z hz
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    change (fun i => z (0, i)) ⬝ᵥ (fun i => x (0, i)) +
        (fun i => z (1, i)) ⬝ᵥ (fun i => x (1, i)) +
        (fun i => z (2, i)) ⬝ᵥ (fun i => x (2, i)) = 0
    rw [C₀.dotProduct_eq_zero' hx.1 hz.1, C₁.dotProduct_eq_zero' hx.2.1 hz.2.1,
      C₂.dotProduct_eq_zero' hx.2.2 hz.2.2, add_zero, add_zero]

@[simp] theorem mem_threeBlock_C_X {C₀ C₁ C₂ : CSSCode ι} {x : Fin 3 × ι → F2} :
    x ∈ (threeBlock C₀ C₁ C₂).C_X ↔
      (fun i => x (0, i)) ∈ C₀.C_X ∧
      (fun i => x (1, i)) ∈ C₁.C_X ∧
      (fun i => x (2, i)) ∈ C₂.C_X :=
  Iff.rfl

@[simp] theorem mem_threeBlock_C_Z {C₀ C₁ C₂ : CSSCode ι} {z : Fin 3 × ι → F2} :
    z ∈ (threeBlock C₀ C₁ C₂).C_Z ↔
      (fun i => z (0, i)) ∈ C₀.C_Z ∧
      (fun i => z (1, i)) ∈ C₁.C_Z ∧
      (fun i => z (2, i)) ∈ C₂.C_Z :=
  Iff.rfl

@[simp] theorem pack3_mem_threeBlock_C_X {C₀ C₁ C₂ : CSSCode ι} {u v w : ι → F2} :
    pack3 u v w ∈ (threeBlock C₀ C₁ C₂).C_X ↔ u ∈ C₀.C_X ∧ v ∈ C₁.C_X ∧ w ∈ C₂.C_X :=
  Iff.rfl

@[simp] theorem pack3_mem_threeBlock_C_Z {C₀ C₁ C₂ : CSSCode ι} {u v w : ι → F2} :
    pack3 u v w ∈ (threeBlock C₀ C₁ C₂).C_Z ↔ u ∈ C₀.C_Z ∧ v ∈ C₁.C_Z ∧ w ∈ C₂.C_Z :=
  Iff.rfl

/-- Membership in the dual of `(threeBlock C₀ C₁ C₂).C_Z` decouples blockwise. -/
theorem mem_threeBlock_dual_C_Z {C₀ C₁ C₂ : CSSCode ι} {y : Fin 3 × ι → F2} :
    y ∈ (threeBlock C₀ C₁ C₂).C_Z.dual ↔
      (fun i => y (0, i)) ∈ C₀.C_Z.dual ∧
      (fun i => y (1, i)) ∈ C₁.C_Z.dual ∧
      (fun i => y (2, i)) ∈ C₂.C_Z.dual := by
  constructor
  · intro hy
    refine ⟨LinearCode.mem_dual.2 fun z hz => ?_,
            LinearCode.mem_dual.2 fun z hz => ?_,
            LinearCode.mem_dual.2 fun z hz => ?_⟩
    · have h := LinearCode.mem_dual.1 hy (pack3 z 0 0)
        ⟨hz, C₁.C_Z.zero_mem, C₂.C_Z.zero_mem⟩
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] at h
      simpa [dotProduct] using h
    · have h := LinearCode.mem_dual.1 hy (pack3 0 z 0)
        ⟨C₀.C_Z.zero_mem, hz, C₂.C_Z.zero_mem⟩
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] at h
      simpa [dotProduct] using h
    · have h := LinearCode.mem_dual.1 hy (pack3 0 0 z)
        ⟨C₀.C_Z.zero_mem, C₁.C_Z.zero_mem, hz⟩
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] at h
      simpa [dotProduct] using h
  · rintro ⟨hy₀, hy₁, hy₂⟩
    rw [LinearCode.mem_dual]
    intro z hz
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    change (fun i => z (0, i)) ⬝ᵥ (fun i => y (0, i)) +
        (fun i => z (1, i)) ⬝ᵥ (fun i => y (1, i)) +
        (fun i => z (2, i)) ⬝ᵥ (fun i => y (2, i)) = 0
    rw [LinearCode.mem_dual.1 hy₀ _ hz.1, LinearCode.mem_dual.1 hy₁ _ hz.2.1,
      LinearCode.mem_dual.1 hy₂ _ hz.2.2, add_zero, add_zero]

@[simp] theorem pack3_mem_threeBlock_dual_C_Z {C₀ C₁ C₂ : CSSCode ι} {u v w : ι → F2} :
    pack3 u v w ∈ (threeBlock C₀ C₁ C₂).C_Z.dual ↔
      u ∈ C₀.C_Z.dual ∧ v ∈ C₁.C_Z.dual ∧ w ∈ C₂.C_Z.dual :=
  mem_threeBlock_dual_C_Z

end CSSCode

/-! ### Part 2: Transversal `CCZ` gate, Clifford hierarchy `C_3`, and non-error-spreading -/

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transversal controlled-controlled-`Z` (`CCZ`) across three qubit blocks `Fin 3 × ι`: the
diagonal unitary applying `CCZ` independently to each triple `((0, i), (1, i), (2, i))`
(Gottesman, Chapter 13). -/
def transversalCCZ (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ :=
  Matrix.diagonal fun s =>
    (-1 : ℂ) ^ (∑ i : ι, (s (0, i)).val * (s (1, i)).val * (s (2, i)).val)

/-- Transversal `CCZ` expressed as a diagonal matrix whose entries are products of per-site `CCZ`
phases. -/
theorem transversalCCZ_eq_diagonal_prod :
    transversalCCZ ι = Matrix.diagonal fun s =>
      ∏ i : ι, (-1 : ℂ) ^ ((s (0, i)).val * (s (1, i)).val * (s (2, i)).val) := by
  unfold transversalCCZ
  congr 1
  funext s
  rw [Finset.prod_pow_eq_pow_sum]

/-- Transversal `CCZ` is Hermitian. -/
theorem transversalCCZ_conjTranspose : (transversalCCZ ι)ᴴ = transversalCCZ ι := by
  rw [transversalCCZ, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

/-- Transversal `CCZ` is an involution. -/
theorem transversalCCZ_mul_self : transversalCCZ ι * transversalCCZ ι = 1 := by
  rw [transversalCCZ, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with s
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- Transversal `CCZ` is unitary. -/
theorem transversalCCZ_mem_unitaryGroup :
    transversalCCZ ι ∈ Matrix.unitaryGroup (Fin 3 × ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, transversalCCZ_conjTranspose,
    transversalCCZ_mul_self]

/-- Per-site `CCZ` gates on distinct qubit indices commute pairwise. -/
theorem pairwise_commute_ccz_block :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (ccz ((0 : Fin 3), i) ((1 : Fin 3), i) ((2 : Fin 3), i))
        (ccz ((0 : Fin 3), j) ((1 : Fin 3), j) ((2 : Fin 3), j)) := by
  intro i _ j _ _
  change ccz ((0 : Fin 3), i) ((1 : Fin 3), i) ((2 : Fin 3), i) *
      ccz ((0 : Fin 3), j) ((1 : Fin 3), j) ((2 : Fin 3), j) =
    ccz ((0 : Fin 3), j) ((1 : Fin 3), j) ((2 : Fin 3), j) *
      ccz ((0 : Fin 3), i) ((1 : Fin 3), i) ((2 : Fin 3), i)
  rw [ccz, ccz, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

private theorem noncommProd_ccz_block (S : Finset ι)
    (hcomm : (S : Set ι).Pairwise fun i j =>
      Commute (ccz ((0 : Fin 3), i) ((1 : Fin 3), i) ((2 : Fin 3), i))
        (ccz ((0 : Fin 3), j) ((1 : Fin 3), j) ((2 : Fin 3), j))) :
    S.noncommProd (fun i : ι => ccz ((0 : Fin 3), i) ((1 : Fin 3), i) ((2 : Fin 3), i)) hcomm =
      Matrix.diagonal fun s : Fin 3 × ι → F2 =>
        (-1 : ℂ) ^ (∑ i ∈ S, (s (0, i)).val * (s (1, i)).val * (s (2, i)).val) := by
  induction S using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty]
    symm
    convert Matrix.diagonal_one with s
    simp
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a _ _ ha, ih, ccz, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    rw [← pow_add, Finset.sum_insert ha]

/-- Transversal `CCZ` equals the commuting product of `Clifford.ccz (0, i) (1, i) (2, i)` over all
qubit indices `i : ι`. -/
theorem transversalCCZ_eq_prod :
    transversalCCZ ι =
      Finset.univ.noncommProd
        (fun i : ι => ccz ((0 : Fin 3), i) ((1 : Fin 3), i) ((2 : Fin 3), i))
        pairwise_commute_ccz_block := by
  rw [transversalCCZ, noncommProd_ccz_block]

/-- Transversal `CCZ` commutes with every Pauli `Z` operator. -/
theorem transversalCCZ_mul_toMatrix_Z (p : Fin 3 × ι) :
    transversalCCZ ι * toMatrix (Z p) = toMatrix (Z p) * transversalCCZ ι := by
  ext t s
  rw [transversalCCZ, Matrix.diagonal_mul, Matrix.mul_diagonal, toMatrix_Z_apply]
  split_ifs with hts
  · subst hts; exact mul_comm _ _
  · simp

private theorem transversalCCZ_eq_ccz_mul_erase (j : ι) :
    transversalCCZ ι = ccz ((0 : Fin 3), j) ((1 : Fin 3), j) ((2 : Fin 3), j) *
      Matrix.diagonal (fun s : Fin 3 × ι → F2 =>
        (-1 : ℂ) ^ (∑ i ∈ Finset.univ.erase j,
          (s (0, i)).val * (s (1, i)).val * (s (2, i)).val)) := by
  rw [transversalCCZ, ccz, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  rw [← pow_add,
    Finset.add_sum_erase Finset.univ
      (fun i : ι => (s (0, i)).val * (s (1, i)).val * (s (2, i)).val) (Finset.mem_univ j)]

private theorem diagonal_erase_mul_toMatrix_X (k : Fin 3) (j : ι) :
    Matrix.diagonal (fun s : Fin 3 × ι → F2 =>
        (-1 : ℂ) ^ (∑ i ∈ Finset.univ.erase j,
          (s (0, i)).val * (s (1, i)).val * (s (2, i)).val)) *
        toMatrix (X (k, j)) =
      toMatrix (X (k, j)) *
        Matrix.diagonal (fun s : Fin 3 × ι → F2 =>
          (-1 : ℂ) ^ (∑ i ∈ Finset.univ.erase j,
            (s (0, i)).val * (s (1, i)).val * (s (2, i)).val)) := by
  ext t s
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, toMatrix_X_apply]
  split_ifs with hts
  · subst hts
    simp only [mul_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have h0 : (0, i) ≠ (k, j) := fun h => hij (Prod.mk.inj h).2
    have h1 : (1, i) ≠ (k, j) := fun h => hij (Prod.mk.inj h).2
    have h2 : (2, i) ≠ (k, j) := fun h => hij (Prod.mk.inj h).2
    simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  · simp

omit [Fintype ι] [DecidableEq ι] in
private theorem block_pair_ne {a b : Fin 3} (h : a ≠ b) (j : ι) : (a, j) ≠ (b, j) :=
  fun heq => h (Prod.mk.inj heq).1

/-- Conjugating `X (0, j)` by transversal `CCZ` yields `X (0, j) * CZ (1, j) (2, j)`. -/
theorem transversalCCZ_mul_toMatrix_X_zero (j : ι) :
    transversalCCZ ι * toMatrix (X (0, j)) =
      (toMatrix (X (0, j)) * cz (1, j) (2, j)) * transversalCCZ ι := by
  rw [transversalCCZ_eq_ccz_mul_erase j, Matrix.mul_assoc, diagonal_erase_mul_toMatrix_X 0 j,
    ← Matrix.mul_assoc,
    ccz_mul_toMatrix_X (block_pair_ne (by decide) j) (block_pair_ne (by decide) j),
    Matrix.mul_assoc]

/-- Conjugating `X (1, j)` by transversal `CCZ` yields `X (1, j) * CZ (0, j) (2, j)`. -/
theorem transversalCCZ_mul_toMatrix_X_one (j : ι) :
    transversalCCZ ι * toMatrix (X (1, j)) =
      (toMatrix (X (1, j)) * cz (0, j) (2, j)) * transversalCCZ ι := by
  rw [transversalCCZ_eq_ccz_mul_erase j, Matrix.mul_assoc, diagonal_erase_mul_toMatrix_X 1 j,
    ← Matrix.mul_assoc, ccz_comm_left,
    ccz_mul_toMatrix_X (block_pair_ne (by decide) j) (block_pair_ne (by decide) j),
    ← ccz_comm_left, Matrix.mul_assoc]

/-- Conjugating `X (2, j)` by transversal `CCZ` yields `X (2, j) * CZ (0, j) (1, j)`. -/
theorem transversalCCZ_mul_toMatrix_X_two (j : ι) :
    transversalCCZ ι * toMatrix (X (2, j)) =
      (toMatrix (X (2, j)) * cz (0, j) (1, j)) * transversalCCZ ι := by
  rw [transversalCCZ_eq_ccz_mul_erase j, Matrix.mul_assoc, diagonal_erase_mul_toMatrix_X 2 j,
    ← Matrix.mul_assoc, ccz_comm_right, ccz_comm_left,
    ccz_mul_toMatrix_X (block_pair_ne (by decide) j) (block_pair_ne (by decide) j),
    ← ccz_comm_left, ← ccz_comm_right, Matrix.mul_assoc]

/-- Transversal `CCZ` belongs to the third level `C_3` of the Clifford hierarchy (Gottesman,
Section 13.2). -/
theorem transversalCCZ_mem_hierarchy_three :
    (⟨transversalCCZ ι, transversalCCZ_mem_unitaryGroup⟩ :
      Matrix.unitaryGroup (Fin 3 × ι → F2) ℂ) ∈ hierarchy (Fin 3 × ι) 3 := by
  rw [mem_hierarchy_three_iff_generators]
  let G : Matrix.unitaryGroup (Fin 3 × ι → F2) ℂ :=
    ⟨transversalCCZ ι, transversalCCZ_mem_unitaryGroup⟩
  refine ⟨fun ⟨k, j⟩ => ?_, fun p => ?_⟩
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · let CZ : Matrix.unitaryGroup (Fin 3 × ι → F2) ℂ :=
        ⟨cz (1, j) (2, j), cz_mem_unitaryGroup (1, j) (2, j)⟩
      have hconj : G * Pauli.toUnitary (X (0, j)) * G⁻¹ = Pauli.toUnitary (X (0, j)) * CZ := by
        apply Subtype.ext
        change transversalCCZ ι * toMatrix (X (0, j)) * (transversalCCZ ι)ᴴ =
          toMatrix (X (0, j)) * cz (1, j) (2, j)
        rw [transversalCCZ_mul_toMatrix_X_zero j, Matrix.mul_assoc, transversalCCZ_conjTranspose,
          transversalCCZ_mul_self, Matrix.mul_one]
      change G * Pauli.toUnitary (X (0, j)) * G⁻¹ ∈ Clifford (Fin 3 × ι)
      rw [hconj]
      exact mul_mem (ofPauli (X (0, j))).property (cz_mem_clifford (block_pair_ne (by decide) j))
    · let CZ : Matrix.unitaryGroup (Fin 3 × ι → F2) ℂ :=
        ⟨cz (0, j) (2, j), cz_mem_unitaryGroup (0, j) (2, j)⟩
      have hconj : G * Pauli.toUnitary (X (1, j)) * G⁻¹ = Pauli.toUnitary (X (1, j)) * CZ := by
        apply Subtype.ext
        change transversalCCZ ι * toMatrix (X (1, j)) * (transversalCCZ ι)ᴴ =
          toMatrix (X (1, j)) * cz (0, j) (2, j)
        rw [transversalCCZ_mul_toMatrix_X_one j, Matrix.mul_assoc, transversalCCZ_conjTranspose,
          transversalCCZ_mul_self, Matrix.mul_one]
      change G * Pauli.toUnitary (X (1, j)) * G⁻¹ ∈ Clifford (Fin 3 × ι)
      rw [hconj]
      exact mul_mem (ofPauli (X (1, j))).property (cz_mem_clifford (block_pair_ne (by decide) j))
    · let CZ : Matrix.unitaryGroup (Fin 3 × ι → F2) ℂ :=
        ⟨cz (0, j) (1, j), cz_mem_unitaryGroup (0, j) (1, j)⟩
      have hconj : G * Pauli.toUnitary (X (2, j)) * G⁻¹ = Pauli.toUnitary (X (2, j)) * CZ := by
        apply Subtype.ext
        change transversalCCZ ι * toMatrix (X (2, j)) * (transversalCCZ ι)ᴴ =
          toMatrix (X (2, j)) * cz (0, j) (1, j)
        rw [transversalCCZ_mul_toMatrix_X_two j, Matrix.mul_assoc, transversalCCZ_conjTranspose,
          transversalCCZ_mul_self, Matrix.mul_one]
      change G * Pauli.toUnitary (X (2, j)) * G⁻¹ ∈ Clifford (Fin 3 × ι)
      rw [hconj]
      exact mul_mem (ofPauli (X (2, j))).property (cz_mem_clifford (block_pair_ne (by decide) j))
  · have hconj : G * Pauli.toUnitary (Z p) * G⁻¹ = Pauli.toUnitary (Z p) := by
      apply Subtype.ext
      change transversalCCZ ι * toMatrix (Z p) * (transversalCCZ ι)ᴴ = toMatrix (Z p)
      rw [transversalCCZ_mul_toMatrix_Z p, Matrix.mul_assoc, transversalCCZ_conjTranspose,
        transversalCCZ_mul_self, Matrix.mul_one]
    change G * Pauli.toUnitary (Z p) * G⁻¹ ∈ Clifford (Fin 3 × ι)
    rw [hconj]
    exact (ofPauli (Z p)).property

end Clifford

namespace FT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Fault tolerance (blockwise non-error-spreading) of transversal `CCZ`** (Gottesman,
Definition 10.4): if an operator `E` on three blocks `Fin 3 × ι` is supported on `S`, then after
conjugation by `Clifford.transversalCCZ ι` it is supported on
`Finset.univ ×ˢ S.image Prod.snd`. Consequently, within each of the three blocks, errors remain
confined to `S.image Prod.snd` and never propagate between distinct qubit indices. -/
theorem isSupportedOn_conj_transversalCCZ {E : Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    {S : Finset (Fin 3 × ι)} (hE : ManyBody.IsSupportedOn E S) :
    ManyBody.IsSupportedOn (Clifford.transversalCCZ ι * E * (Clifford.transversalCCZ ι)ᴴ)
      ((Finset.univ : Finset (Fin 3)) ×ˢ (S.image Prod.snd)) := by
  set T : Finset (Fin 3 × ι) := (Finset.univ : Finset (Fin 3)) ×ˢ (S.image Prod.snd)
  let d : (Fin 3 × ι → F2) → ℂ := fun s =>
    ∏ i : ι, (-1 : ℂ) ^ ((s (0, i)).val * (s (1, i)).val * (s (2, i)).val)
  have hS_sub : S ⊆ T := by
    rintro ⟨k, i⟩ hp
    exact Finset.mem_product.2 ⟨Finset.mem_univ k, Finset.mem_image.2 ⟨(k, i), hp, rfl⟩⟩
  have hentry : ∀ σ τ : Fin 3 × ι → F2,
      (Clifford.transversalCCZ ι * E * (Clifford.transversalCCZ ι)ᴴ) σ τ =
        (d σ * d τ) * E σ τ := by
    intro σ τ
    rw [Clifford.transversalCCZ_conjTranspose, Clifford.transversalCCZ_eq_diagonal_prod,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  refine ⟨fun σ τ ⟨p, hpT, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [hentry, hE.1 σ τ ⟨p, fun hpS => hpT (hS_sub hpS), hne⟩, mul_zero]
  · rw [hentry, hentry]
    have hEeq : E σ τ = E σ' τ' := by
      refine hE.apply_eq (fun p hpS => h1 p (hS_sub hpS)) (fun p hpS => h2 p (hS_sub hpS))
        fun p _ => ?_
      by_cases hpT : p ∈ T
      · rw [h1 p hpT, h2 p hpT]
      · exact iff_of_true (h3 p hpT) (h4 p hpT)
    have hdeq : d σ * d τ = d σ' * d τ' := by
      dsimp only [d]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S.image Prod.snd
      · have h0 : (0, i) ∈ T := Finset.mem_product.2 ⟨Finset.mem_univ 0, hi⟩
        have h1' : (1, i) ∈ T := Finset.mem_product.2 ⟨Finset.mem_univ 1, hi⟩
        have h2' : (2, i) ∈ T := Finset.mem_product.2 ⟨Finset.mem_univ 2, hi⟩
        rw [h1 _ h0, h1 _ h1', h1 _ h2', h2 _ h0, h2 _ h1', h2 _ h2']
      · have h0 : (0, i) ∉ T := fun h => hi (Finset.mem_product.1 h).2
        have h1' : (1, i) ∉ T := fun h => hi (Finset.mem_product.1 h).2
        have h2' : (2, i) ∉ T := fun h => hi (Finset.mem_product.1 h).2
        rw [h3 _ h0, h3 _ h1', h3 _ h2', h4 _ h0, h4 _ h1', h4 _ h2',
          ← mul_pow, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_pow]
    rw [hEeq, hdeq]

/-- Within each of the three blocks `k : Fin 3`, the number of sites touched by an error after
transversal `CCZ` is at most `(S.image Prod.snd).card` (hence at most `#S`). -/
theorem card_filter_block_conj_transversalCCZ_le
    {E : Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ} {S : Finset (Fin 3 × ι)}
    (hE : ManyBody.IsSupportedOn E S) (k : Fin 3) :
    ((Clifford.transversalCCZ ι * E * (Clifford.transversalCCZ ι)ᴴ).opSupport.filter
      (fun p => p.1 = k)).card ≤ (S.image Prod.snd).card := by
  have hsub := Matrix.opSupport_subset_iff.2 (isSupportedOn_conj_transversalCCZ hE)
  have hfilt :
      ((Clifford.transversalCCZ ι * E * (Clifford.transversalCCZ ι)ᴴ).opSupport.filter
        (fun p => p.1 = k)) ⊆ (S.image Prod.snd).image (fun i => (k, i)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpT := Finset.mem_product.1 (hsub hp.1)
    exact Finset.mem_image.2 ⟨p.2, hpT.2, Prod.ext hp.2.symm rfl⟩
  exact (Finset.card_le_card hfilt).trans Finset.card_image_le

end FT

/-! ### Part 3: Trilinear overlap form and the general trilinear-form criterion -/

/-- The binary trilinear overlap form `∑ i, u i * v i * w i` on `ι → F2`. -/
def trilinearForm {ι : Type*} [Fintype ι] (u v w : ι → F2) : F2 :=
  ∑ i : ι, u i * v i * w i

section TrilinearForm

variable {ι : Type*} [Fintype ι]

/-- Additivity of `trilinearForm` in its first argument. -/
theorem trilinearForm_add_left (u₁ u₂ v w : ι → F2) :
    trilinearForm (u₁ + u₂) v w = trilinearForm u₁ v w + trilinearForm u₂ v w := by
  simp only [trilinearForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Additivity of `trilinearForm` in its second argument. -/
theorem trilinearForm_add_mid (u v₁ v₂ w : ι → F2) :
    trilinearForm u (v₁ + v₂) w = trilinearForm u v₁ w + trilinearForm u v₂ w := by
  simp only [trilinearForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Additivity of `trilinearForm` in its third argument. -/
theorem trilinearForm_add_right (u v w₁ w₂ : ι → F2) :
    trilinearForm u v (w₁ + w₂) = trilinearForm u v w₁ + trilinearForm u v w₂ := by
  simp only [trilinearForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Scalar homogeneity of `trilinearForm` in its first argument. -/
theorem trilinearForm_smul_left (c : F2) (u v w : ι → F2) :
    trilinearForm (c • u) v w = c * trilinearForm u v w := by
  simp only [trilinearForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Scalar homogeneity of `trilinearForm` in its second argument. -/
theorem trilinearForm_smul_mid (c : F2) (u v w : ι → F2) :
    trilinearForm u (c • v) w = c * trilinearForm u v w := by
  simp only [trilinearForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Scalar homogeneity of `trilinearForm` in its third argument. -/
theorem trilinearForm_smul_right (c : F2) (u v w : ι → F2) :
    trilinearForm u v (c • w) = c * trilinearForm u v w := by
  simp only [trilinearForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

@[simp] theorem trilinearForm_zero_left (v w : ι → F2) : trilinearForm 0 v w = 0 := by
  simp [trilinearForm]

@[simp] theorem trilinearForm_zero_mid (u w : ι → F2) : trilinearForm u 0 w = 0 := by
  simp [trilinearForm]

@[simp] theorem trilinearForm_zero_right (u v : ι → F2) : trilinearForm u v 0 = 0 := by
  simp [trilinearForm]

/-- Symmetry of `trilinearForm` in its first two arguments. -/
theorem trilinearForm_comm_left (u v w : ι → F2) :
    trilinearForm u v w = trilinearForm v u w := by
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Symmetry of `trilinearForm` in its last two arguments. -/
theorem trilinearForm_comm_right (u v w : ι → F2) :
    trilinearForm u v w = trilinearForm u w v := by
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Symmetry of `trilinearForm` in its first and third arguments. -/
theorem trilinearForm_comm_outer (u v w : ι → F2) :
    trilinearForm u v w = trilinearForm w v u := by
  refine Finset.sum_congr rfl fun i _ => by ring

/-- `trilinearForm u v w` equals the Hamming weight of the triple entrywise product modulo `2`. -/
theorem trilinearForm_eq_hammingNorm (u v w : ι → F2) :
    trilinearForm u v w = (hammingNorm (fun i => u i * v i * w i) : F2) :=
  sum_zmod_two_eq_hammingNorm (fun i => u i * v i * w i)

/-- The integer phase `(-1)^(∑ i, (u i).val * (v i).val * (w i).val)` equals
`(-1)^(trilinearForm u v w).val`. -/
theorem neg_one_pow_sum_mul_eq_trilinearForm (u v w : ι → F2) :
    (-1 : ℂ) ^ (∑ i : ι, (u i).val * (v i).val * (w i).val) =
      (-1 : ℂ) ^ (trilinearForm u v w).val := by
  set N : ℕ := ∑ i : ι, (u i).val * (v i).val * (w i).val
  have hcast : (N : F2) = trilinearForm u v w := by
    simp only [N, trilinearForm, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hval : (trilinearForm u v w).val = N % 2 := by
    rw [← hcast, ZMod.val_natCast]
  rw [hval]
  conv_lhs => rw [← Nat.div_add_mod N 2]
  rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]

/-- Transversal `CCZ` expressed directly via the binary trilinear overlap form. -/
theorem Clifford.transversalCCZ_eq_diagonal_trilinearForm [DecidableEq ι] :
    Clifford.transversalCCZ ι = Matrix.diagonal fun s : Fin 3 × ι → F2 =>
      (-1 : ℂ) ^ (trilinearForm (fun i => s (0, i)) (fun i => s (1, i)) (fun i => s (2, i))).val :=
  by
  unfold Clifford.transversalCCZ
  congr 1
  funext s
  exact neg_one_pow_sum_mul_eq_trilinearForm _ _ _

end TrilinearForm

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- **The general trilinear-form criterion for transversal `CCZ` on three CSS codes** (Gottesman,
Chapter 13; arXiv:2508.10714): the trilinear overlap form vanishes whenever at least one of its
three arguments is an `X`-stabilizer and the remaining two lie in the corresponding `C_Z.dual`
(`X`-normalizer) spaces. -/
def SatisfiesTrilinear (C₀ C₁ C₂ : CSSCode ι) : Prop :=
  (∀ x ∈ C₀.C_X, ∀ v ∈ C₁.C_Z.dual, ∀ w ∈ C₂.C_Z.dual, trilinearForm x v w = 0) ∧
  (∀ u ∈ C₀.C_Z.dual, ∀ y ∈ C₁.C_X, ∀ w ∈ C₂.C_Z.dual, trilinearForm u y w = 0) ∧
  (∀ u ∈ C₀.C_Z.dual, ∀ v ∈ C₁.C_Z.dual, ∀ z ∈ C₂.C_X, trilinearForm u v z = 0)

/-- Under `SatisfiesTrilinear C₀ C₁ C₂`, the trilinear form is invariant under shifting each
argument in `C_k.C_Z.dual` by an `X`-stabilizer in `C_k.C_X`. -/
theorem SatisfiesTrilinear.trilinearForm_add {C₀ C₁ C₂ : CSSCode ι}
    (h : SatisfiesTrilinear C₀ C₁ C₂) {u v w x y z : ι → F2}
    (hu : u ∈ C₀.C_Z.dual) (hv : v ∈ C₁.C_Z.dual) (hw : w ∈ C₂.C_Z.dual)
    (hx : x ∈ C₀.C_X) (hy : y ∈ C₁.C_X) (hz : z ∈ C₂.C_X) :
    trilinearForm (u + x) (v + y) (w + z) = trilinearForm u v w := by
  have hvy : v + y ∈ C₁.C_Z.dual := C₁.C_Z.dual.add_mem hv (C₁.orth hy)
  have hwz : w + z ∈ C₂.C_Z.dual := C₂.C_Z.dual.add_mem hw (C₂.orth hz)
  rw [trilinearForm_add_left, h.1 x hx (v + y) hvy (w + z) hwz, add_zero,
    trilinearForm_add_mid, h.2.1 u hu y hy (w + z) hwz, add_zero,
    trilinearForm_add_right, h.2.2 u hu v hv z hz, add_zero]

variable [DecidableEq ι]

/-- **Sufficiency of the trilinear-form criterion**: if `SatisfiesTrilinear C₀ C₁ C₂`, then
`Clifford.transversalCCZ ι` acts diagonally on every three-block coset state `pack3 u v w`
(`u ∈ C₀.C_Z.dual`, `v ∈ C₁.C_Z.dual`, `w ∈ C₂.C_Z.dual`) with exact eigenvalue
`(-1)^(trilinearForm u v w)`. -/
theorem SatisfiesTrilinear.transversalCCZ_mulVec_cosetState {C₀ C₁ C₂ : CSSCode ι}
    (h : SatisfiesTrilinear C₀ C₁ C₂) {u v w : ι → F2}
    (hu : u ∈ C₀.C_Z.dual) (hv : v ∈ C₁.C_Z.dual) (hw : w ∈ C₂.C_Z.dual) :
    Clifford.transversalCCZ ι *ᵥ (threeBlock C₀ C₁ C₂).cosetState (pack3 u v w) =
      (-1 : ℂ) ^ (trilinearForm u v w).val •
        (threeBlock C₀ C₁ C₂).cosetState (pack3 u v w) := by
  classical
  rw [Clifford.transversalCCZ_eq_diagonal_trilinearForm]
  ext s
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  simp only [cosetState]
  by_cases hs : s - pack3 u v w ∈ (threeBlock C₀ C₁ C₂).C_X
  · simp only [hs, ↓reduceIte, mul_one]
    have hx : (fun i => s (0, i) - u i) ∈ C₀.C_X := hs.1
    have hy : (fun i => s (1, i) - v i) ∈ C₁.C_X := hs.2.1
    have hz : (fun i => s (2, i) - w i) ∈ C₂.C_X := hs.2.2
    have hs0 : (fun i => s (0, i)) = u + (fun i => s (0, i) - u i) := by
      ext i; simp only [Pi.add_apply]; abel
    have hs1 : (fun i => s (1, i)) = v + (fun i => s (1, i) - v i) := by
      ext i; simp only [Pi.add_apply]; abel
    have hs2 : (fun i => s (2, i)) = w + (fun i => s (2, i) - w i) := by
      ext i; simp only [Pi.add_apply]; abel
    rw [hs0, hs1, hs2, h.trilinearForm_add hu hv hw hx hy hz]
  · simp [hs]

private theorem f2_eq_zero_of_neg_one_pow_eq_one {a : F2} (h : (-1 : ℂ) ^ a.val = 1) :
    a = 0 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rfl
  · exfalso
    rw [show (1 : F2).val = 1 from rfl, pow_one] at h
    norm_num at h

/-- **Necessity of the trilinear-form criterion (scalar action on coset states)**: if
`Clifford.transversalCCZ ι` acts as a scalar on every three-block coset state `pack3 u v w` with
`u ∈ C₀.C_Z.dual`, `v ∈ C₁.C_Z.dual`, `w ∈ C₂.C_Z.dual`, then `SatisfiesTrilinear C₀ C₁ C₂`
holds. -/
theorem satisfiesTrilinear_of_forall_exists_smul {C₀ C₁ C₂ : CSSCode ι}
    (h : ∀ u ∈ C₀.C_Z.dual, ∀ v ∈ C₁.C_Z.dual, ∀ w ∈ C₂.C_Z.dual,
      ∃ c : ℂ, Clifford.transversalCCZ ι *ᵥ (threeBlock C₀ C₁ C₂).cosetState (pack3 u v w) =
        c • (threeBlock C₀ C₁ C₂).cosetState (pack3 u v w)) :
    SatisfiesTrilinear C₀ C₁ C₂ := by
  classical
  refine ⟨fun x hx v hv w hw => ?_, fun u hu y hy w hw => ?_, fun u hu v hv z hz => ?_⟩
  · obtain ⟨c, hc⟩ := h 0 C₀.C_Z.dual.zero_mem v hv w hw
    rw [Clifford.transversalCCZ_eq_diagonal_trilinearForm] at hc
    have h1 := congrFun hc (pack3 0 v w)
    have h2 := congrFun hc (pack3 x v w)
    have hmem1 : pack3 0 v w - pack3 0 v w ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [sub_self]; exact (threeBlock C₀ C₁ C₂).C_X.zero_mem
    have hmem2 : pack3 x v w - pack3 0 v w ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [← pack3_sub, sub_zero, sub_self, sub_self, pack3_mem_threeBlock_C_X]
      exact ⟨hx, C₁.C_X.zero_mem, C₂.C_X.zero_mem⟩
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, cosetState, hmem1, hmem2,
      ↓reduceIte, mul_one, pack3_zero_fst, pack3_one_fst, pack3_two_fst,
      trilinearForm_zero_left, show (0 : F2).val = 0 from rfl, pow_zero] at h1 h2
    exact f2_eq_zero_of_neg_one_pow_eq_one (h2.trans h1.symm)
  · obtain ⟨c, hc⟩ := h u hu 0 C₁.C_Z.dual.zero_mem w hw
    rw [Clifford.transversalCCZ_eq_diagonal_trilinearForm] at hc
    have h1 := congrFun hc (pack3 u 0 w)
    have h2 := congrFun hc (pack3 u y w)
    have hmem1 : pack3 u 0 w - pack3 u 0 w ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [sub_self]; exact (threeBlock C₀ C₁ C₂).C_X.zero_mem
    have hmem2 : pack3 u y w - pack3 u 0 w ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [← pack3_sub, sub_self, sub_zero, sub_self, pack3_mem_threeBlock_C_X]
      exact ⟨C₀.C_X.zero_mem, hy, C₂.C_X.zero_mem⟩
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, cosetState, hmem1, hmem2,
      ↓reduceIte, mul_one, pack3_zero_fst, pack3_one_fst, pack3_two_fst,
      trilinearForm_zero_mid, show (0 : F2).val = 0 from rfl, pow_zero] at h1 h2
    exact f2_eq_zero_of_neg_one_pow_eq_one (h2.trans h1.symm)
  · obtain ⟨c, hc⟩ := h u hu v hv 0 C₂.C_Z.dual.zero_mem
    rw [Clifford.transversalCCZ_eq_diagonal_trilinearForm] at hc
    have h1 := congrFun hc (pack3 u v 0)
    have h2 := congrFun hc (pack3 u v z)
    have hmem1 : pack3 u v 0 - pack3 u v 0 ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [sub_self]; exact (threeBlock C₀ C₁ C₂).C_X.zero_mem
    have hmem2 : pack3 u v z - pack3 u v 0 ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [← pack3_sub, sub_self, sub_self, sub_zero, pack3_mem_threeBlock_C_X]
      exact ⟨C₀.C_X.zero_mem, C₁.C_X.zero_mem, hz⟩
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, cosetState, hmem1, hmem2,
      ↓reduceIte, mul_one, pack3_zero_fst, pack3_one_fst, pack3_two_fst,
      trilinearForm_zero_right, show (0 : F2).val = 0 from rfl, pow_zero] at h1 h2
    exact f2_eq_zero_of_neg_one_pow_eq_one (h2.trans h1.symm)

/-- **Full if-and-only-if trilinear-form criterion (explicit coset-state action)**:
`SatisfiesTrilinear C₀ C₁ C₂` holds if and only if `Clifford.transversalCCZ ι` acts on every
three-block coset state `pack3 u v w` (`u ∈ C₀.C_Z.dual`, `v ∈ C₁.C_Z.dual`, `w ∈ C₂.C_Z.dual`)
by the exact trilinear sign `(-1)^(trilinearForm u v w)`. -/
theorem transversalCCZ_mulVec_cosetState_iff (C₀ C₁ C₂ : CSSCode ι) :
    SatisfiesTrilinear C₀ C₁ C₂ ↔
      ∀ u ∈ C₀.C_Z.dual, ∀ v ∈ C₁.C_Z.dual, ∀ w ∈ C₂.C_Z.dual,
        Clifford.transversalCCZ ι *ᵥ (threeBlock C₀ C₁ C₂).cosetState (pack3 u v w) =
          (-1 : ℂ) ^ (trilinearForm u v w).val •
            (threeBlock C₀ C₁ C₂).cosetState (pack3 u v w) :=
  ⟨fun h _ hu _ hv _ hw => h.transversalCCZ_mulVec_cosetState hu hv hw,
   fun h => satisfiesTrilinear_of_forall_exists_smul fun u hu v hv w hw => ⟨_, h u hu v hv w hw⟩⟩

/-- **Full if-and-only-if trilinear-form criterion (scalar action on coset states)**:
`SatisfiesTrilinear C₀ C₁ C₂` holds if and only if `Clifford.transversalCCZ ι` acts as a scalar on
every three-block coset state `pack3 u v w` (`u ∈ C₀.C_Z.dual`, `v ∈ C₁.C_Z.dual`,
`w ∈ C₂.C_Z.dual`). -/
theorem satisfiesTrilinear_iff_forall_exists_smul (C₀ C₁ C₂ : CSSCode ι) :
    SatisfiesTrilinear C₀ C₁ C₂ ↔
      ∀ u ∈ C₀.C_Z.dual, ∀ v ∈ C₁.C_Z.dual, ∀ w ∈ C₂.C_Z.dual,
        ∃ c : ℂ, Clifford.transversalCCZ ι *ᵥ (threeBlock C₀ C₁ C₂).cosetState (pack3 u v w) =
          c • (threeBlock C₀ C₁ C₂).cosetState (pack3 u v w) :=
  ⟨fun h _ hu _ hv _ hw => ⟨_, h.transversalCCZ_mulVec_cosetState hu hv hw⟩,
   satisfiesTrilinear_of_forall_exists_smul⟩

/-- **Code-space preservation under transversal `CCZ`**: if `SatisfiesTrilinear C₀ C₁ C₂`, then
`Clifford.transversalCCZ ι` maps the three-block code space
`(threeBlock C₀ C₁ C₂).toStabCode.codeSpace` onto itself. -/
theorem SatisfiesTrilinear.map_codeSpace_transversalCCZ {C₀ C₁ C₂ : CSSCode ι}
    (h : SatisfiesTrilinear C₀ C₁ C₂) :
    (threeBlock C₀ C₁ C₂).toStabCode.codeSpace.map (Clifford.transversalCCZ ι).mulVecLin =
      (threeBlock C₀ C₁ C₂).toStabCode.codeSpace := by
  rw [← span_cosetState_eq_codeSpace, Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨hs0, hs1, hs2⟩ := mem_threeBlock_dual_C_Z.1 hs
    change Clifford.transversalCCZ ι *ᵥ (threeBlock C₀ C₁ C₂).cosetState s ∈ _
    rw [← pack3_eta s, h.transversalCCZ_mulVec_cosetState hs0 hs1 hs2, pack3_eta s]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hs0, hs1, hs2⟩ := mem_threeBlock_dual_C_Z.1 hs
    set c : ℂ := (-1 : ℂ) ^
      (trilinearForm (fun i => s (0, i)) (fun i => s (1, i)) (fun i => s (2, i))).val
    have hc : c * c = 1 := by
      dsimp only [c]
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have heig : (Clifford.transversalCCZ ι).mulVecLin ((threeBlock C₀ C₁ C₂).cosetState s) =
        c • (threeBlock C₀ C₁ C₂).cosetState s := by
      change Clifford.transversalCCZ ι *ᵥ (threeBlock C₀ C₁ C₂).cosetState s = _
      rw [← pack3_eta s, h.transversalCCZ_mulVec_cosetState hs0 hs1 hs2, pack3_eta s]
    have hmem : c • (threeBlock C₀ C₁ C₂).cosetState s ∈
        Submodule.span ℂ ((Clifford.transversalCCZ ι).mulVecLin ''
          ((threeBlock C₀ C₁ C₂).cosetState '' ((threeBlock C₀ C₁ C₂).C_Z.dual : Set _))) :=
      heig ▸ Submodule.subset_span ⟨(threeBlock C₀ C₁ C₂).cosetState s, ⟨s, hs, rfl⟩, rfl⟩
    have hsmul := Submodule.smul_mem _ c hmem
    rwa [smul_smul, hc, one_smul] at hsmul

private theorem toMatrix_ofX_mulVec_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ → F2) (φ : (κ → F2) → ℂ) (t : κ → F2) :
    (Pauli.toMatrix (Pauli.ofX a) *ᵥ φ) t = φ (t - a) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (t - a)]
  · rw [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase,
      sub_add_cancel, ite_eq_left rfl, zero_dotProduct, show (0 : ZMod 4).val = 0 from rfl,
      show (0 : F2).val = 0 from rfl, pow_zero, pow_zero, mul_one, one_mul]
  · intro s _ hs
    rw [Pauli.toMatrix_apply, GenPauli.ofX_x, ite_eq_right, zero_mul]
    intro hts
    exact hs (eq_sub_of_add_eq hts.symm)
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- **Complete code-space equivalence for the trilinear-form criterion**:
`Clifford.transversalCCZ ι` preserves the three-block code space
`(threeBlock C₀ C₁ C₂).toStabCode.codeSpace` if and only if `SatisfiesTrilinear C₀ C₁ C₂` holds. -/
theorem map_codeSpace_transversalCCZ_iff (C₀ C₁ C₂ : CSSCode ι) :
    (threeBlock C₀ C₁ C₂).toStabCode.codeSpace.map (Clifford.transversalCCZ ι).mulVecLin =
        (threeBlock C₀ C₁ C₂).toStabCode.codeSpace ↔
      SatisfiesTrilinear C₀ C₁ C₂ := by
  classical
  refine ⟨fun hmap => ?_, fun h => h.map_codeSpace_transversalCCZ⟩
  have hmem_code : ∀ {s : Fin 3 × ι → F2}, s ∈ (threeBlock C₀ C₁ C₂).C_Z.dual →
      Clifford.transversalCCZ ι *ᵥ (threeBlock C₀ C₁ C₂).cosetState s ∈
        (threeBlock C₀ C₁ C₂).toStabCode.codeSpace := fun hs => by
    rw [← hmap]
    exact Submodule.mem_map_of_mem (cosetState_mem_codeSpace hs)
  have hshift : ∀ {φ : (Fin 3 × ι → F2) → ℂ},
      φ ∈ (threeBlock C₀ C₁ C₂).toStabCode.codeSpace →
      ∀ {a : Fin 3 × ι → F2}, a ∈ (threeBlock C₀ C₁ C₂).C_X →
      ∀ t : Fin 3 × ι → F2, φ (t - a) = φ t := fun {_} hφ {a} ha t => by
    have hfix := congrFun (hφ (Pauli.ofX a) (ofX_mem_toStabCode ha)) t
    rwa [toMatrix_ofX_mulVec_apply] at hfix
  refine ⟨fun x hx v hv w hw => ?_, fun u hu y hy w hw => ?_, fun u hu v hv z hz => ?_⟩
  · have hφ := hmem_code (pack3_mem_threeBlock_dual_C_Z.2 ⟨C₀.C_Z.dual.zero_mem, hv, hw⟩)
    have hsh := hshift hφ (pack3_mem_threeBlock_C_X.2 ⟨hx, C₁.C_X.zero_mem, C₂.C_X.zero_mem⟩)
      (pack3 x v w)
    rw [← pack3_sub, sub_self, sub_zero, sub_zero,
      Clifford.transversalCCZ_eq_diagonal_trilinearForm] at hsh
    have hmem1 : pack3 0 v w - pack3 0 v w ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [sub_self]; exact (threeBlock C₀ C₁ C₂).C_X.zero_mem
    have hmem2 : pack3 x v w - pack3 0 v w ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [← pack3_sub, sub_zero, sub_self, sub_self, pack3_mem_threeBlock_C_X]
      exact ⟨hx, C₁.C_X.zero_mem, C₂.C_X.zero_mem⟩
    simp only [Matrix.mulVec_diagonal, cosetState, hmem1, hmem2, ↓reduceIte, mul_one,
      pack3_zero_fst, pack3_one_fst, pack3_two_fst, trilinearForm_zero_left,
      show (0 : F2).val = 0 from rfl, pow_zero] at hsh
    exact f2_eq_zero_of_neg_one_pow_eq_one hsh.symm
  · have hφ := hmem_code (pack3_mem_threeBlock_dual_C_Z.2 ⟨hu, C₁.C_Z.dual.zero_mem, hw⟩)
    have hsh := hshift hφ (pack3_mem_threeBlock_C_X.2 ⟨C₀.C_X.zero_mem, hy, C₂.C_X.zero_mem⟩)
      (pack3 u y w)
    rw [← pack3_sub, sub_zero, sub_self, sub_zero,
      Clifford.transversalCCZ_eq_diagonal_trilinearForm] at hsh
    have hmem1 : pack3 u 0 w - pack3 u 0 w ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [sub_self]; exact (threeBlock C₀ C₁ C₂).C_X.zero_mem
    have hmem2 : pack3 u y w - pack3 u 0 w ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [← pack3_sub, sub_self, sub_zero, sub_self, pack3_mem_threeBlock_C_X]
      exact ⟨C₀.C_X.zero_mem, hy, C₂.C_X.zero_mem⟩
    simp only [Matrix.mulVec_diagonal, cosetState, hmem1, hmem2, ↓reduceIte, mul_one,
      pack3_zero_fst, pack3_one_fst, pack3_two_fst, trilinearForm_zero_mid,
      show (0 : F2).val = 0 from rfl, pow_zero] at hsh
    exact f2_eq_zero_of_neg_one_pow_eq_one hsh.symm
  · have hφ := hmem_code (pack3_mem_threeBlock_dual_C_Z.2 ⟨hu, hv, C₂.C_Z.dual.zero_mem⟩)
    have hsh := hshift hφ (pack3_mem_threeBlock_C_X.2 ⟨C₀.C_X.zero_mem, C₁.C_X.zero_mem, hz⟩)
      (pack3 u v z)
    rw [← pack3_sub, sub_zero, sub_zero, sub_self,
      Clifford.transversalCCZ_eq_diagonal_trilinearForm] at hsh
    have hmem1 : pack3 u v 0 - pack3 u v 0 ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [sub_self]; exact (threeBlock C₀ C₁ C₂).C_X.zero_mem
    have hmem2 : pack3 u v z - pack3 u v 0 ∈ (threeBlock C₀ C₁ C₂).C_X := by
      rw [← pack3_sub, sub_self, sub_self, sub_zero, pack3_mem_threeBlock_C_X]
      exact ⟨C₀.C_X.zero_mem, C₁.C_X.zero_mem, hz⟩
    simp only [Matrix.mulVec_diagonal, cosetState, hmem1, hmem2, ↓reduceIte, mul_one,
      pack3_zero_fst, pack3_one_fst, pack3_two_fst, trilinearForm_zero_right,
      show (0 : F2).val = 0 from rfl, pow_zero] at hsh
    exact f2_eq_zero_of_neg_one_pow_eq_one hsh.symm

end CSSCode

/-! ### Part 4: 3-block transversal logical `CCZ` on `QRM15` (`[[15, 1, 3]]`) -/

namespace QRM15

private theorem trilinearForm_C_X_one_one {x : {p : Fin 4 → ZMod 2 // p ≠ 0} → F2}
    (hx : x ∈ QRM15.C_X) : trilinearForm x 1 1 = 0 := by
  have h : trilinearForm x 1 1 = (hammingNorm x : F2) := by
    rw [trilinearForm_eq_hammingNorm]
    congr 2
    funext i
    simp
  rw [h, ZMod.natCast_eq_zero_iff]
  exact dvd_trans (by norm_num : (2 : ℕ) ∣ 8) (eight_dvd_hammingNorm_C_X x hx)

private theorem trilinearForm_C_X_C_X_one {x y : {p : Fin 4 → ZMod 2 // p ≠ 0} → F2}
    (hx : x ∈ QRM15.C_X) (hy : y ∈ QRM15.C_X) : trilinearForm x y 1 = 0 := by
  have h : trilinearForm x y 1 = (hammingNorm (fun i => x i * y i) : F2) := by
    rw [trilinearForm_eq_hammingNorm]
    congr 2
    funext i
    simp
  rw [h, ZMod.natCast_eq_zero_iff]
  exact dvd_trans (by norm_num : (2 : ℕ) ∣ 4) (four_dvd_hammingNorm_mul_C_X x hx y hy)

private theorem trilinearForm_C_X_triple {x y z : {p : Fin 4 → ZMod 2 // p ≠ 0} → F2}
    (hx : x ∈ QRM15.C_X) (hy : y ∈ QRM15.C_X) (hz : z ∈ QRM15.C_X) :
    trilinearForm x y z = 0 := by
  rw [trilinearForm_eq_hammingNorm, ZMod.natCast_eq_zero_iff]
  exact two_dvd_hammingNorm_triple_C_X x hx y hy z hz

private theorem trilinearForm_C_X_dual_dual {x v w : {p : Fin 4 → ZMod 2 // p ≠ 0} → F2}
    (hx : x ∈ QRM15.C_X) (hv : v ∈ QRM15.C_Z.dual) (hw : w ∈ QRM15.C_Z.dual) :
    trilinearForm x v w = 0 := by
  rw [dual_C_Z_eq_puncturedReedMuller_one, mem_puncturedReedMuller_iff_mem_even_or_one_add] at hv hw
  rcases hv with hv | ⟨y, hy, rfl⟩ <;> rcases hw with hw | ⟨z, hz, rfl⟩
  · exact trilinearForm_C_X_triple hx hv hw
  · rw [trilinearForm_add_right, trilinearForm_C_X_C_X_one hx hv,
      trilinearForm_C_X_triple hx hv hz, add_zero]
  · rw [trilinearForm_add_mid, trilinearForm_comm_right x 1 w,
      trilinearForm_C_X_C_X_one hx hw, trilinearForm_C_X_triple hx hy hw, add_zero]
  · rw [trilinearForm_add_mid, trilinearForm_add_right, trilinearForm_add_right,
      trilinearForm_C_X_one_one hx, trilinearForm_comm_right x 1 z,
      trilinearForm_C_X_C_X_one hx hz, trilinearForm_C_X_C_X_one hx hy,
      trilinearForm_C_X_triple hx hy hz]
    simp

/-- Three copies of `QRM15` (`[[15, 1, 3]]`) satisfy the general trilinear-form criterion for
transversal `CCZ`. -/
theorem satisfiesTrilinear : CSSCode.SatisfiesTrilinear QRM15 QRM15 QRM15 := by
  refine ⟨fun x hx v hv w hw => trilinearForm_C_X_dual_dual hx hv hw,
          fun u hu y hy w hw => ?_,
          fun u hu v hv z hz => ?_⟩
  · rw [trilinearForm_comm_left]
    exact trilinearForm_C_X_dual_dual hy hu hw
  · rw [trilinearForm_comm_outer]
    exact trilinearForm_C_X_dual_dual hz hv hu

/-- On the logical `X` representatives `a • 1, b • 1, c • 1` of three `QRM15` blocks, the binary
trilinear overlap form evaluates to `a * b * c` (since `15 ≡ 1 (mod 2)`). -/
theorem trilinearForm_logical (a b c : F2) :
    trilinearForm (a • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2)) (b • 1) (c • 1) = a * b * c := by
  simp only [trilinearForm, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, QRM15.card, nsmul_eq_mul]
  change (15 : F2) * (a * b * c) = a * b * c
  rw [show (15 : F2) = 1 by decide, one_mul]

/-- **3-block transversal logical `CCZ` on `QRM15` (`[[15, 1, 3]]`)** (Gottesman, Chapter 13):
on the 8 logical basis states `|a, b, c⟩ = cosetState (pack3 (a • 1) (b • 1) (c • 1))` of three
`QRM15` blocks, `Clifford.transversalCCZ` acts as exact logical `CCZ` with eigenvalue
`(-1)^(a.val * b.val * c.val)` and no global phase. -/
theorem transversalCCZ_logical (a b c : F2) :
    Clifford.transversalCCZ {x : Fin 4 → ZMod 2 // x ≠ 0} *ᵥ
        (CSSCode.threeBlock QRM15 QRM15 QRM15).cosetState
          (pack3 (a • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2)) (b • 1) (c • 1)) =
      (-1 : ℂ) ^ (a.val * b.val * c.val) •
        (CSSCode.threeBlock QRM15 QRM15 QRM15).cosetState
          (pack3 (a • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2)) (b • 1) (c • 1)) := by
  have hval : (a * b * c).val = a.val * b.val * c.val := by
    revert a b c
    decide
  have ha : a • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) ∈ QRM15.C_Z.dual :=
    QRM15.C_Z.dual.smul_mem a one_mem_dual_C_Z
  have hb : b • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) ∈ QRM15.C_Z.dual :=
    QRM15.C_Z.dual.smul_mem b one_mem_dual_C_Z
  have hc : c • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) ∈ QRM15.C_Z.dual :=
    QRM15.C_Z.dual.smul_mem c one_mem_dual_C_Z
  rw [satisfiesTrilinear.transversalCCZ_mulVec_cosetState ha hb hc, trilinearForm_logical, hval]

/-- Transversal `CCZ` preserves the three-block code space of `QRM15`. -/
theorem map_codeSpace_transversalCCZ :
    (CSSCode.threeBlock QRM15 QRM15 QRM15).toStabCode.codeSpace.map
        (Clifford.transversalCCZ {x : Fin 4 → ZMod 2 // x ≠ 0}).mulVecLin =
      (CSSCode.threeBlock QRM15 QRM15 QRM15).toStabCode.codeSpace :=
  satisfiesTrilinear.map_codeSpace_transversalCCZ

/-- The 8 logical basis states `|a, b, c⟩` span the three-block code space of `QRM15`. -/
theorem threeBlock_span_logicalBasis :
    Submodule.span ℂ
        (Set.range fun t : F2 × F2 × F2 =>
          (CSSCode.threeBlock QRM15 QRM15 QRM15).cosetState
            (pack3 (t.1 • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2)) (t.2.1 • 1) (t.2.2 • 1))) =
      (CSSCode.threeBlock QRM15 QRM15 QRM15).toStabCode.codeSpace := by
  rw [← CSSCode.span_cosetState_eq_codeSpace]
  congr 1
  ext ψ
  simp only [Set.mem_range, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    exact ⟨pack3 (a • 1) (b • 1) (c • 1),
      CSSCode.pack3_mem_threeBlock_dual_C_Z.2
        ⟨QRM15.C_Z.dual.smul_mem a one_mem_dual_C_Z,
         QRM15.C_Z.dual.smul_mem b one_mem_dual_C_Z,
         QRM15.C_Z.dual.smul_mem c one_mem_dual_C_Z⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs0, hs1, hs2⟩ := CSSCode.mem_threeBlock_dual_C_Z.1 hs
    have extract : ∀ {u : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2}, u ∈ QRM15.C_Z.dual →
        ∃ a : F2, a • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) - u ∈ QRM15.C_X := fun hu => by
      rw [dual_C_Z_eq_puncturedReedMuller_one,
        mem_puncturedReedMuller_iff_mem_even_or_one_add] at hu
      rcases hu with hu | ⟨x, hx, rfl⟩
      · exact ⟨0, by simpa using QRM15.C_X.neg_mem hu⟩
      · exact ⟨1, by
          have heq : (1 : F2) • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) - (1 + x) = -x := by
            rw [one_smul]; abel
          rw [heq]
          exact QRM15.C_X.neg_mem hx⟩
    obtain ⟨a, ha⟩ := extract hs0
    obtain ⟨b, hb⟩ := extract hs1
    obtain ⟨c, hc⟩ := extract hs2
    refine ⟨(a, b, c), CSSCode.cosetState_eq_of_sub_mem ?_⟩
    rw [← pack3_eta s, ← pack3_sub, CSSCode.pack3_mem_threeBlock_C_X]
    exact ⟨ha, hb, hc⟩

/-- Distinct triples `(a, b, c) ≠ (a', b', c')` define orthogonal logical basis states of three
`QRM15` blocks. -/
theorem threeBlock_logicalBasis_orthogonal {a b c a' b' c' : F2}
    (hne : (a, b, c) ≠ (a', b', c')) :
    star ((CSSCode.threeBlock QRM15 QRM15 QRM15).cosetState
        (pack3 (a • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2)) (b • 1) (c • 1))) ⬝ᵥ
      (CSSCode.threeBlock QRM15 QRM15 QRM15).cosetState
        (pack3 (a' • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2)) (b' • 1) (c' • 1)) = 0 := by
  refine CSSCode.star_cosetState_dotProduct_eq_zero fun hmem => hne ?_
  rw [← pack3_sub, CSSCode.pack3_mem_threeBlock_C_X] at hmem
  have eq_of_sub : ∀ {r r' : F2},
      r • (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) - r' • 1 ∈ QRM15.C_X → r = r' := by
    intro r r' hr
    rw [← sub_smul] at hr
    rcases F2.eq_zero_or_eq_one (r - r') with h0 | h1
    · exact sub_eq_zero.1 h0
    · rw [h1, one_smul] at hr
      exact absurd hr (one_notMem_puncturedReedMullerEven (r := 1) (m := 4) (by omega))
  exact Prod.ext (eq_of_sub hmem.1) (Prod.ext (eq_of_sub hmem.2.1) (eq_of_sub hmem.2.2))

end QRM15

/-! ### Part 5: Intra-block transversal logical `CCZ` on the `[[8, 3, 2]]` 3D cube code -/

namespace Cube832

/-- Helper: every one-qubit `Z`-rotation `Qubit.rot θ` is unitary. -/
private theorem qubit_rot_mem_unitaryGroup (θ : ℝ) :
    Qubit.rot θ ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Qubit.rot,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  change star (Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) = 1
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

/-- The alternating `T / T†` transversal diagonal gate on the 8 vertices `Fin 3 → ZMod 2` of the
3D cube (`T = R_{π/8}` on the 4 even-parity vertices and `T† = R_{-π/8}` on the 4 odd-parity
vertices), implementing intra-block transversal logical `CCZ` on the `[[8, 3, 2]]` 3D cube code
`quantumReedMuller_0_1_3` (Bluvstein et al., Nature 2023/2025). -/
noncomputable def transversalAltT :
    Matrix ((Fin 3 → ZMod 2) → F2) ((Fin 3 → ZMod 2) → F2) ℂ :=
  Matrix.piKronecker fun x : Fin 3 → ZMod 2 =>
    Qubit.rot (if x 0 + x 1 + x 2 = 0 then Real.pi / 8 else -(Real.pi / 8))

/-- `Cube832.transversalAltT` is unitary. -/
theorem transversalAltT_mem_unitaryGroup :
    transversalAltT ∈ Matrix.unitaryGroup ((Fin 3 → ZMod 2) → F2) ℂ :=
  FT.transversal1_mem_unitaryGroup fun _ => qubit_rot_mem_unitaryGroup _

/-- `Cube832.transversalAltT` is a single-block transversal unitary and therefore preserves the
weight of every error operator (zero error spread). -/
theorem opWeight_conj_transversalAltT
    (E : Matrix ((Fin 3 → ZMod 2) → F2) ((Fin 3 → ZMod 2) → F2) ℂ) :
    Matrix.opWeight (transversalAltT * E * transversalAltTᴴ) = Matrix.opWeight E :=
  FT.opWeight_conj_transversal1 (fun _ => qubit_rot_mem_unitaryGroup _) E

/-- The parity-signed Hamming weight on the 8 vertices of the 3-cube: the number of `1`-bits on
even-parity vertices minus the number of `1`-bits on odd-parity vertices. -/
def signedWeight (f : (Fin 3 → ZMod 2) → F2) : ℤ :=
  ∑ x : Fin 3 → ZMod 2, if x 0 + x 1 + x 2 = 0 then ((f x).val : ℤ) else -((f x).val : ℤ)

private theorem sum_parity_sign_eq_zero :
    (∑ x : Fin 3 → ZMod 2, if x 0 + x 1 + x 2 = 0 then (-1 : ℤ) else 1) = 0 := by
  decide

/-- Explicit diagonal form of `Cube832.transversalAltT`: because there are 4 even-parity and 4
odd-parity vertices, the per-qubit global phases `e^{∓ i π/8}` cancel identically, leaving the
exact phase `e^{i (signedWeight f) π/4}` on each computational basis state `|f⟩`. -/
theorem transversalAltT_eq_diagonal :
    transversalAltT = Matrix.diagonal fun f =>
      Complex.exp ((signedWeight f : ℂ) * (Real.pi / 4) * Complex.I) := by
  ext t s
  rw [transversalAltT, Matrix.piKronecker_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte, Qubit.rot, Matrix.diagonal_apply_eq]
    have hfac : ∀ x : Fin 3 → ZMod 2,
        Complex.exp ((-1 : ℂ) ^ ((t x).val + 1) *
            ((if x 0 + x 1 + x 2 = 0 then Real.pi / 8 else -(Real.pi / 8) : ℝ) : ℂ) *
            Complex.I) =
          Complex.exp (((if x 0 + x 1 + x 2 = 0 then (-1 : ℤ) else 1 : ℤ) : ℂ) *
              ((Real.pi : ℂ) / 8) * Complex.I +
            ((if x 0 + x 1 + x 2 = 0 then ((t x).val : ℤ) else -((t x).val : ℤ) : ℤ) : ℂ) *
              ((Real.pi : ℂ) / 4) * Complex.I) := by
      intro x
      congr 1
      by_cases hp : x 0 + x 1 + x 2 = 0 <;>
        rcases F2.eq_zero_or_eq_one (t x) with ht | ht <;>
        simp only [hp, ht, ↓reduceIte, show (0 : F2).val = 0 from rfl,
          show (1 : F2).val = 1 from rfl, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num] <;>
        push_cast <;> ring
    simp_rw [hfac, ← Complex.exp_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum,
      sum_parity_sign_eq_zero, Int.cast_zero, zero_mul, zero_add]
    rfl
  · simp only [hts, ↓reduceIte]
    have hex : ∃ x : Fin 3 → ZMod 2, t x ≠ s x := by
      by_contra h
      push Not at h
      exact hts (funext h)
    obtain ⟨x, hx⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [Qubit.rot, hx])

private theorem piKron_rot_eq_diagonal {κ : Type*} [Fintype κ] (θ : κ → ℝ) :
    Matrix.piKronecker (fun i => Qubit.rot (θ i)) =
      Matrix.diagonal fun s : κ → F2 =>
        ∏ i : κ, Complex.exp ((-1 : ℂ) ^ ((s i).val + 1) * (θ i : ℂ) * Complex.I) := by
  classical
  ext t s
  rw [Matrix.piKronecker_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp [Qubit.rot]
  · simp only [hts, ↓reduceIte]
    have hex : ∃ i : κ, t i ≠ s i := by
      by_contra h
      push Not at h
      exact hts (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Qubit.rot, hi])

private theorem piKron_rot_mul_toMatrix_Z {κ : Type*} [Fintype κ] [DecidableEq κ]
    (θ : κ → ℝ) (j : κ) :
    Matrix.piKronecker (fun i => Qubit.rot (θ i)) * Pauli.toMatrix (Pauli.Z j) =
      Pauli.toMatrix (Pauli.Z j) * Matrix.piKronecker (fun i => Qubit.rot (θ i)) := by
  ext t s
  rw [piKron_rot_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Pauli.toMatrix_Z_apply]
  split_ifs with hts
  · subst hts; exact mul_comm _ _
  · simp

private theorem piKron_rot_mul_toMatrix_X {κ : Type*} [Fintype κ] [DecidableEq κ]
    (θ : κ → ℝ) (j : κ) :
    Matrix.piKronecker (fun i => Qubit.rot (θ i)) * Pauli.toMatrix (Pauli.X j) =
      (Clifford.rot (2 * θ j) j * Pauli.toMatrix (Pauli.X j)) *
        Matrix.piKronecker (fun i => Qubit.rot (θ i)) := by
  ext t s
  rw [piKron_rot_eq_diagonal, Clifford.rot_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pauli.toMatrix_X_apply]
  split_ifs with hts
  · subst hts
    simp only [mul_one, Pi.add_apply, Pi.single_eq_same]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc]
    simp only [Pi.single_eq_same]
    have hrest :
        ∏ i ∈ Finset.univ.erase j,
            Complex.exp ((-1 : ℂ) ^ ((s i + (Pi.single j 1 : κ → F2) i).val + 1) *
              (θ i : ℂ) * Complex.I) =
          ∏ i ∈ Finset.univ.erase j,
            Complex.exp ((-1 : ℂ) ^ ((s i).val + 1) * (θ i : ℂ) * Complex.I) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    rcases F2.eq_zero_or_eq_one (s j) with hs | hs <;> rw [hs]
    · simp only [zero_add, show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl,
        pow_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
      push_cast; ring
    · simp only [show (1 : F2) + 1 = 0 by decide, show (0 : F2).val = 0 from rfl,
        show (1 : F2).val = 1 from rfl, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
      push_cast; ring
  · simp

private theorem rot_neg_pi_div_four_mem_clifford {κ : Type*} [Fintype κ] [DecidableEq κ] (j : κ) :
    (⟨Clifford.rot (-(Real.pi / 4)) j, Clifford.rot_mem_unitaryGroup (-(Real.pi / 4)) j⟩ :
      Matrix.unitaryGroup (κ → F2) ℂ) ∈ Clifford κ := by
  let S : Matrix.unitaryGroup (κ → F2) ℂ :=
    ⟨Clifford.phaseGate j, Clifford.rot_mem_unitaryGroup (Real.pi / 4) j⟩
  let Sinv : Matrix.unitaryGroup (κ → F2) ℂ :=
    ⟨Clifford.rot (-(Real.pi / 4)) j, Clifford.rot_mem_unitaryGroup (-(Real.pi / 4)) j⟩
  have hmul : Sinv * S = 1 := by
    apply Subtype.ext
    change Clifford.rot (-(Real.pi / 4)) j * Clifford.phaseGate j = 1
    rw [Clifford.phaseGate, Clifford.rot_mul_rot, neg_add_cancel, Clifford.rot_eq_diagonal]
    convert Matrix.diagonal_one with s
    simp
  have heq : Sinv = S⁻¹ := eq_inv_of_mul_eq_one_left hmul
  change Sinv ∈ Clifford κ
  rw [heq]
  exact inv_mem (Clifford.phaseGate_mem_clifford j)

/-- `Cube832.transversalAltT` belongs to the third level `C_3` of the Clifford hierarchy. -/
theorem transversalAltT_mem_hierarchy_three :
    (⟨transversalAltT, transversalAltT_mem_unitaryGroup⟩ :
      Matrix.unitaryGroup ((Fin 3 → ZMod 2) → F2) ℂ) ∈
        Clifford.hierarchy (Fin 3 → ZMod 2) 3 := by
  rw [Clifford.mem_hierarchy_three_iff_generators]
  let θ : (Fin 3 → ZMod 2) → ℝ :=
    fun x => if x 0 + x 1 + x 2 = 0 then Real.pi / 8 else -(Real.pi / 8)
  let U : Matrix.unitaryGroup ((Fin 3 → ZMod 2) → F2) ℂ :=
    ⟨transversalAltT, transversalAltT_mem_unitaryGroup⟩
  refine ⟨fun j => ?_, fun j => ?_⟩
  · let R : Matrix.unitaryGroup ((Fin 3 → ZMod 2) → F2) ℂ :=
      ⟨Clifford.rot (2 * θ j) j, Clifford.rot_mem_unitaryGroup (2 * θ j) j⟩
    have hX : transversalAltT * Pauli.toMatrix (Pauli.X j) =
        (Clifford.rot (2 * θ j) j * Pauli.toMatrix (Pauli.X j)) * transversalAltT :=
      piKron_rot_mul_toMatrix_X θ j
    have hconj : U * Pauli.toUnitary (Pauli.X j) * U⁻¹ = R * Pauli.toUnitary (Pauli.X j) := by
      apply Subtype.ext
      change transversalAltT * Pauli.toMatrix (Pauli.X j) * transversalAltTᴴ =
        Clifford.rot (2 * θ j) j * Pauli.toMatrix (Pauli.X j)
      rw [hX, Matrix.mul_assoc, Clifford.mul_conjTranspose_self U, Matrix.mul_one]
    change U * Pauli.toUnitary (Pauli.X j) * U⁻¹ ∈ Clifford (Fin 3 → ZMod 2)
    rw [hconj]
    have hR : R ∈ Clifford (Fin 3 → ZMod 2) := by
      dsimp only [R, θ]
      by_cases hj : j 0 + j 1 + j 2 = 0
      · simp only [hj, ↓reduceIte, show (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 by ring]
        exact Clifford.phaseGate_mem_clifford j
      · simp only [hj, ↓reduceIte, show (2 : ℝ) * (-(Real.pi / 8)) = -(Real.pi / 4) by ring]
        exact rot_neg_pi_div_four_mem_clifford j
    exact mul_mem hR (Clifford.ofPauli (Pauli.X j)).property
  · have hZ : transversalAltT * Pauli.toMatrix (Pauli.Z j) =
        Pauli.toMatrix (Pauli.Z j) * transversalAltT :=
      piKron_rot_mul_toMatrix_Z θ j
    have hconj : U * Pauli.toUnitary (Pauli.Z j) * U⁻¹ = Pauli.toUnitary (Pauli.Z j) := by
      apply Subtype.ext
      change transversalAltT * Pauli.toMatrix (Pauli.Z j) * transversalAltTᴴ =
        Pauli.toMatrix (Pauli.Z j)
      rw [hZ, Matrix.mul_assoc, Clifford.mul_conjTranspose_self U, Matrix.mul_one]
    change U * Pauli.toUnitary (Pauli.Z j) * U⁻¹ ∈ Clifford (Fin 3 → ZMod 2)
    rw [hconj]
    exact (Clifford.ofPauli (Pauli.Z j)).property

/-- The linear Boolean function `x ↦ a₀ x₀ + a₁ x₁ + a₂ x₂` on the 3-cube, serving as the
coset representative of the logical basis state `|a₀, a₁, a₂⟩` of `[[8, 3, 2]]`. -/
def linWord (a : Fin 3 → F2) : (Fin 3 → ZMod 2) → F2 :=
  fun x => a 0 * x 0 + a 1 * x 1 + a 2 * x 2

/-- Every linear word `linWord a` lies in `quantumReedMuller_0_1_3.C_Z.dual = R(1, 3)`. -/
theorem linWord_mem_dual_C_Z (a : Fin 3 → F2) :
    linWord a ∈ quantumReedMuller_0_1_3.C_Z.dual := by
  rw [dual_C_Z_quantumReedMuller]
  have heq : linWord a = a 0 • reedMullerMonomial ({0} : Finset (Fin 3)) +
      a 1 • reedMullerMonomial ({1} : Finset (Fin 3)) +
      a 2 • reedMullerMonomial ({2} : Finset (Fin 3)) := by
    ext x
    simp [linWord]
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.smul_mem _ _ (reedMullerMonomial_mem_reedMuller (by decide)))
      (Submodule.smul_mem _ _ (reedMullerMonomial_mem_reedMuller (by decide))))
    (Submodule.smul_mem _ _ (reedMullerMonomial_mem_reedMuller (by decide)))

/-- Every codeword in `quantumReedMuller_0_1_3.C_Z.dual = R(1, 3)` is uniquely an affine function
`c • 1 + linWord a`. -/
theorem mem_dual_C_Z_iff (f : (Fin 3 → ZMod 2) → F2) :
    f ∈ quantumReedMuller_0_1_3.C_Z.dual ↔ ∃ (c : F2) (a : Fin 3 → F2), f = c • 1 + linWord a := by
  rw [dual_C_Z_quantumReedMuller]
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S, hS, rfl⟩ := hg
      simp only [Set.mem_ofPred_eq] at hS
      by_cases h0 : #S = 0
      · rw [Finset.card_eq_zero.1 h0, reedMullerMonomial_empty]
        refine ⟨1, 0, ?_⟩
        ext x
        simp [linWord]
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 (by omega : #S = 1)
        refine ⟨0, Pi.single k 1, ?_⟩
        ext x
        fin_cases k <;> simp [linWord, reedMullerMonomial_apply]
    | zero =>
      refine ⟨0, 0, ?_⟩
      ext x
      simp [linWord]
    | add g₁ g₂ _ _ h₁ h₂ =>
      obtain ⟨c₁, a₁, rfl⟩ := h₁
      obtain ⟨c₂, a₂, rfl⟩ := h₂
      refine ⟨c₁ + c₂, a₁ + a₂, ?_⟩
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, linWord]
      ring
    | smul r g _ hg =>
      obtain ⟨c, a, rfl⟩ := hg
      refine ⟨r * c, r • a, ?_⟩
      ext x
      simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, linWord]
      ring
  · rintro ⟨c, a, rfl⟩
    have h1 : c • (1 : (Fin 3 → ZMod 2) → F2) ∈ reedMuller 1 3 := by
      rw [← reedMullerMonomial_empty]
      exact Submodule.smul_mem _ c (reedMullerMonomial_mem_reedMuller (by decide))
    have h2 : linWord a ∈ reedMuller 1 3 := by
      have := linWord_mem_dual_C_Z a
      rwa [dual_C_Z_quantumReedMuller] at this
    exact Submodule.add_mem _ h1 h2

/-- The 8 unnormalized logical computational basis states
`|a₀, a₁, a₂⟩ = |linWord a⟩ + |1 + linWord a⟩` of the `[[8, 3, 2]]` 3D cube code
`quantumReedMuller_0_1_3`. -/
noncomputable def logicalBasis (a : Fin 3 → F2) : ((Fin 3 → ZMod 2) → F2) → ℂ :=
  quantumReedMuller_0_1_3.cosetState (linWord a)

/-- Every logical basis state belongs to the `[[8, 3, 2]]` code space. -/
theorem logicalBasis_mem_codeSpace (a : Fin 3 → F2) :
    logicalBasis a ∈ quantumReedMuller_0_1_3.toStabCode.codeSpace :=
  CSSCode.cosetState_mem_codeSpace (linWord_mem_dual_C_Z a)

/-- Distinct logical basis states of the `[[8, 3, 2]]` 3D cube code are orthogonal. -/
theorem star_logicalBasis_dotProduct_eq_zero {a b : Fin 3 → F2} (hab : a ≠ b) :
    star (logicalBasis a) ⬝ᵥ logicalBasis b = 0 := by
  refine CSSCode.star_cosetState_dotProduct_eq_zero fun hmem => hab ?_
  have h01 : linWord a - linWord b = 0 ∨ linWord a - linWord b = 1 := by
    by_cases h0 : linWord a - linWord b = 0
    · exact Or.inl h0
    · exact Or.inr (eq_one_of_mem_reedMuller_zero hmem h0)
  rcases h01 with h0 | h1
  · have heq : linWord a = linWord b := sub_eq_zero.1 h0
    ext k
    have hk := congrFun heq (Pi.single k 1)
    fin_cases k <;> simpa [linWord] using hk
  · exfalso
    have h0 := congrFun h1 0
    simp [linWord] at h0

/-- Each unnormalized logical basis state of `[[8, 3, 2]]` has squared norm `2`. -/
theorem star_logicalBasis_dotProduct_self (a : Fin 3 → F2) :
    star (logicalBasis a) ⬝ᵥ logicalBasis a = 2 := by
  rw [logicalBasis, CSSCode.star_cosetState_dotProduct_self]
  have hcard : Nat.card quantumReedMuller_0_1_3.C_X = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card,
      quantumReedMuller_C_X, finrank_reedMuller]
    decide
  rw [hcard]
  norm_num

/-- The 8 logical basis states `Cube832.logicalBasis a` span the `[[8, 3, 2]]` code space. -/
theorem span_logicalBasis_eq_codeSpace :
    Submodule.span ℂ (Set.range logicalBasis) = quantumReedMuller_0_1_3.toStabCode.codeSpace := by
  rw [← CSSCode.span_cosetState_eq_codeSpace]
  congr 1
  ext ψ
  simp only [Set.mem_range, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨linWord a, linWord_mem_dual_C_Z a, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨c, a, rfl⟩ := (mem_dual_C_Z_iff f).1 hf
    refine ⟨a, CSSCode.cosetState_eq_of_sub_mem ?_⟩
    have hsub : linWord a - (c • (1 : (Fin 3 → ZMod 2) → F2) + linWord a) = -(c • 1) := by abel
    rw [hsub, quantumReedMuller_C_X, ← reedMullerMonomial_empty]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ c (reedMullerMonomial_mem_reedMuller le_rfl))

private theorem signedWeight_one_add (f : (Fin 3 → ZMod 2) → F2) :
    signedWeight (1 + f) = -signedWeight f := by
  have hstep : ∀ x : Fin 3 → ZMod 2,
      (if x 0 + x 1 + x 2 = 0 then (((1 + f) x).val : ℤ) else -(((1 + f) x).val : ℤ)) =
        -(if x 0 + x 1 + x 2 = 0 then (-1 : ℤ) else 1) -
          (if x 0 + x 1 + x 2 = 0 then ((f x).val : ℤ) else -((f x).val : ℤ)) := by
    intro x
    by_cases hp : x 0 + x 1 + x 2 = 0 <;>
      rcases F2.eq_zero_or_eq_one (f x) with hf | hf <;>
      simp [hp, hf, show (1 : F2) + 1 = 0 by decide, show (1 : F2).val = 1 from rfl]
  simp only [signedWeight, hstep, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    sum_parity_sign_eq_zero, neg_zero, zero_sub]

private theorem signedWeight_linWord (a : Fin 3 → F2) :
    signedWeight (linWord a) = if a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 then -4 else 0 := by
  revert a
  decide

private theorem exp_signedWeight_linWord (a : Fin 3 → F2) :
    Complex.exp ((signedWeight (linWord a) : ℂ) * (Real.pi / 4) * Complex.I) =
      (-1 : ℂ) ^ ((a 0).val * (a 1).val * (a 2).val) := by
  rw [signedWeight_linWord]
  by_cases ha : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1
  · obtain ⟨h0, h1, h2⟩ := ha
    simp only [h0, h1, h2, and_self, ↓reduceIte, show (1 : F2).val = 1 from rfl, mul_one, pow_one,
      Int.cast_neg, Int.cast_ofNat]
    have harg : (-(4 : ℂ)) * ((Real.pi : ℂ) / 4) * Complex.I = -(Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  · simp only [ha, ↓reduceIte, Int.cast_zero, zero_mul, Complex.exp_zero]
    have hzero : (a 0).val * (a 1).val * (a 2).val = 0 := by
      rcases F2.eq_zero_or_eq_one (a 0) with h0 | h0
      · simp [h0]
      · rcases F2.eq_zero_or_eq_one (a 1) with h1 | h1
        · simp [h1]
        · rcases F2.eq_zero_or_eq_one (a 2) with h2 | h2
          · simp [h2]
          · exact absurd ⟨h0, h1, h2⟩ ha
    rw [hzero, pow_zero]

private theorem exp_signedWeight_one_add_linWord (a : Fin 3 → F2) :
    Complex.exp ((signedWeight (1 + linWord a) : ℂ) * (Real.pi / 4) * Complex.I) =
      (-1 : ℂ) ^ ((a 0).val * (a 1).val * (a 2).val) := by
  rw [signedWeight_one_add, signedWeight_linWord]
  by_cases ha : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1
  · obtain ⟨h0, h1, h2⟩ := ha
    simp only [h0, h1, h2, and_self, ↓reduceIte, neg_neg, show (1 : F2).val = 1 from rfl, mul_one,
      pow_one, Int.cast_ofNat]
    have harg : (4 : ℂ) * ((Real.pi : ℂ) / 4) * Complex.I = Real.pi * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I]
  · simp only [ha, ↓reduceIte, neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero]
    have hzero : (a 0).val * (a 1).val * (a 2).val = 0 := by
      rcases F2.eq_zero_or_eq_one (a 0) with h0 | h0
      · simp [h0]
      · rcases F2.eq_zero_or_eq_one (a 1) with h1 | h1
        · simp [h1]
        · rcases F2.eq_zero_or_eq_one (a 2) with h2 | h2
          · simp [h2]
          · exact absurd ⟨h0, h1, h2⟩ ha
    rw [hzero, pow_zero]

/-- **Intra-block transversal logical `CCZ` on the `[[8, 3, 2]]` 3D cube code** (Bluvstein et al.,
Nature 2023/2025): the alternating `T / T†` transversal gate acts on the 8 logical basis states
`|a₀, a₁, a₂⟩ = Cube832.logicalBasis a` with exact eigenvalue `(-1)^(a₀ a₁ a₂)` and zero global
phase. -/
theorem transversalAltT_mulVec_logicalBasis (a : Fin 3 → F2) :
    transversalAltT *ᵥ logicalBasis a =
      (-1 : ℂ) ^ ((a 0).val * (a 1).val * (a 2).val) • logicalBasis a := by
  classical
  rw [transversalAltT_eq_diagonal]
  ext f
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  simp only [logicalBasis, CSSCode.cosetState]
  by_cases hf : f - linWord a ∈ quantumReedMuller_0_1_3.C_X
  · simp only [hf, ↓reduceIte, mul_one]
    by_cases h0 : f - linWord a = 0
    · have hfeq : f = linWord a := sub_eq_zero.1 h0
      rw [hfeq, exp_signedWeight_linWord]
    · have h1 : f - linWord a = 1 := eq_one_of_mem_reedMuller_zero hf h0
      have hfeq : f = 1 + linWord a := by
        have := eq_add_of_sub_eq h1
        exact this
      rw [hfeq, exp_signedWeight_one_add_linWord]
  · simp only [hf, ↓reduceIte, mul_zero]

/-- `Cube832.transversalAltT` preserves the `[[8, 3, 2]]` 3D cube code space. -/
theorem map_codeSpace_transversalAltT :
    quantumReedMuller_0_1_3.toStabCode.codeSpace.map transversalAltT.mulVecLin =
      quantumReedMuller_0_1_3.toStabCode.codeSpace := by
  rw [← span_logicalBasis_eq_codeSpace, Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    change transversalAltT *ᵥ logicalBasis a ∈ _
    rw [transversalAltT_mulVec_logicalBasis a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    set c : ℂ := (-1 : ℂ) ^ ((a 0).val * (a 1).val * (a 2).val)
    have hc : c * c = 1 := by
      dsimp only [c]
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have heig : transversalAltT.mulVecLin (logicalBasis a) = c • logicalBasis a :=
      transversalAltT_mulVec_logicalBasis a
    have hmem : c • logicalBasis a ∈
        Submodule.span ℂ (transversalAltT.mulVecLin '' Set.range logicalBasis) :=
      heig ▸ Submodule.subset_span ⟨logicalBasis a, ⟨a, rfl⟩, rfl⟩
    have hsmul := Submodule.smul_mem _ c hmem
    rwa [smul_smul, hc, one_smul] at hsmul

end Cube832
