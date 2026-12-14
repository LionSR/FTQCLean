/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Stabilizer.HGP

/-!
# Panteleev–Kalachev lifted product codes and Kasai affine-permutation-matrix (APM) qLDPC codes

This file develops two closely related permutation-lifted CSS qLDPC frameworks:

1. **Panteleev–Kalachev lifted product (LP) CSS codes `LP(A, B)`** (`2012.04068v2`):
   given a finite lift index set `G` and two block matrices `A : mA → nA → Matrix G G F2`,
   `B : mB → nB → Matrix G G F2` whose entries pairwise commute
   (`A i₁ j₁ * B i₂ j₂ = B i₂ j₂ * A i₁ j₁`), the lifted product parity-check matrices
   * `HX = [ A ⊗ I_{mB} | I_{mA} ⊗ B ]` (`mA × mB × G` `X`-checks),
   * `HZ = [ I_{nA} ⊗ B* | A* ⊗ I_{nB} ]` (`nA × nB × G` `Z`-checks, with `(M*) j i = (M i j)ᵀ`)

   act on `(nA × mB × G) ⊕ (mA × nB × G)` qubits and satisfy `HX * HZᵀ = 0`. We prove exact row
   and column weight formulas, LDPC sparsity bounds for weight-`≤ 1` (e.g. permutation/circulant)
   blocks, recovery of the Tillich–Zémor hypergraph product at trivial lift `G = Unit`, and the
   non-abelian group-algebra specialization `CSSCode.groupLiftedProduct` using `leftRegMatrix` and
   `rightRegMatrix`.

2. **Affine Permutation Matrices (APMs) and Kasai's active-orthogonality qLDPC family**
   (Kasai `2601.08824v4`, Theorem 3.1; Zhao et al. `2604.16209v2`):
   an affine permutation `f (x) = a * x + b` on `ZMod L` (`a ∈ (ZMod L)ˣ`, `b ∈ ZMod L`) defines a
   permutation matrix `f.toMatrix` via `F_{x, y} = 1 ↔ f(x) = y`. We equip `AffinePerm L` with the
   group structure of `AGL(1, ZMod L)` (in diagrammatic order so `(f * g).toMatrix = f.toMatrix *
   g.toMatrix` and `f⁻¹.toMatrix = f.toMatrixᵀ`), prove the exact algebraic commutation criterion
   `Commute f g ↔ (f.a - 1) * g.b = (g.a - 1) * f.b`, and prove `AGL(1, ZMod L)` is non-abelian
   for all `L ≥ 3`.

   For general block-APM matrices `HX, HZ` with `Option (AffinePerm L)` entries, we prove the
   entrywise even-fiber orthogonality characterization, the pair-cancellation sufficiency theorem
   (and exact equivalences for equal-slope APMs / CPMs and two-term products), and the fast
   decidable certificate `ApmOrthogonal` giving `CSSCode.apmCSS`.

   We then formalize **Kasai Theorem 3.1 (`thm:active-orthogonality`)**: for `J` active block rows
   and `2 * M` block columns built from `F, G : ZMod M → AffinePerm P`, if `F u` and `G (r - u)`
   commute for all active index differences `r ∈ Δ = {(k - i) mod M | 0 ≤ i, k < J}` and all
   `u : ZMod M`, then `HX * HZᵀ = 0`, even when mixed active–latent pairs (`r ∉ Δ`) fail to commute
   and parent `M × 2M` orthogonality fails. For any all-APM block matrix, we prove the exact rank
   redundancy bound `rank H + (J - 1) ≤ J * P`, the tight logical-qubit rate lower bound
   `2 * M * P + 2 * (J - 1) ≤ k + 2 * J * P`, even weight of every codeword in `ker H`, and a
   fast column-injectivity criterion certifying classical distance `≥ 4`.

3. **Kernel-certified concrete high-rate APM-LDPC instances**:
   * `ApmSmall64`: a non-abelian `[[64, 34, 4]]` Kasai APM-LDPC code (`J = 2, L = 8, P = 8`, rate
     `34/64 > 1/2`), with exact `n = 64`, `k = 34`, `d_X = d_Z = d = 4`, check weight `8`, qubit
     degree `4`, non-abelian blocks, and broken parent `4 × 8` orthogonality certified.
   * `ApmZhao1152`: a non-abelian `J = 3, L = 12, P = 96`, `n = 1152` Kasai/Zhao APM-LDPC code
     matching the `(J = 3, L = 12, n = 1152)` neutral-atom architecture of Zhao et al.
     (`2604.16209v2`, Table 1), with instantaneous algebraic CSS orthogonality (zero `1152 × 1152`
     matrix multiplication), exact check weight `12`, qubit degree `6`, non-abelian active-vs-latent
     separation, rate lower bound `580 ≤ k` (`> 1/2`), and distance lower bound `4 ≤ d` certified.

Source:
* P. Panteleev and G. Kalachev, *Quantum LDPC codes with almost linear minimum distance*,
  IEEE Trans. Inf. Theory 68, 213–229 (2022), arXiv:2012.04068v2 (eqs. `lp-ansatz`, `temp-cond`).
* K. Kasai, *Breaking the orthogonality barrier in quantum LDPC codes*,
  Quantum 10, 2205 (2026), arXiv:2601.08824v4 (Section 3, Theorem 3.1 `thm:active-orthogonality`).
* C. Zhao, C. Duckering, A. Gu, N. Maskara, and H. Zhou, *Towards ultra-high-rate quantum error
  correction with reconfigurable atom arrays*, arXiv:2604.16209v2 (Table 1).

## Main definitions

* `lpHX`, `lpHZ`, `CSSCode.liftedProduct`, `CSSCode.groupLiftedProduct`: Panteleev–Kalachev lifted
  product CSS codes.
* `AffinePerm`, `AffinePerm.eval`, `AffinePerm.toEquiv`, `AffinePerm.toMatrix`,
  `AffinePerm.toMatrixHom`: affine permutations `AGL(1, ZMod L)` and their permutation matrices.
* `blockMatrix`, `optAffineMatrix`, `apmBlockMatrix`, `ApmOrthogonal`, `CSSCode.apmCSS`:
  general block-APM parity-check matrices and CSS codes.
* `activeDiffSet`, `kasaiHX`, `kasaiHZ`, `kasaiApmHX`, `kasaiApmHZ`, `KasaiApmActiveOrth`,
  `CSSCode.kasaiApm`: Kasai's active-orthogonality APM-LDPC code family.
* `ApmSmall64`: certified `[[64, 34, 4]]` non-abelian Kasai APM-LDPC code.
* `ApmZhao1152`: certified `J = 3, L = 12, P = 96, n = 1152` high-rate Kasai/Zhao APM-LDPC code.

## Main statements

* `lpHX_mul_lpHZ_transpose`, `card_liftedProduct`, `rowWeightLe_lpHX`, `rowWeightLe_lpHZ`,
  `lpHX_unit_eq_submatrix_hgpHX`, `CSSCode.numLogical_liftedProduct_unit`:
  Panteleev–Kalachev orthogonality, sparsity, and Tillich–Zémor HGP recovery.
* `AffinePerm.toMatrix_mul`, `AffinePerm.toMatrix_inv`, `AffinePerm.toMatrix_injective`,
  `AffinePerm.commute_iff`, `exists_not_commute_affinePerm`:
  exact matrix representation and commutation law of `AGL(1, ZMod L)`.
* `sum_toMatrix_mul_transpose_eq_zero_iff`, `sum_toMatrix_mul_transpose_eq_zero_of_even_fiber`,
  `sum_toMatrix_eq_zero_iff_of_eq_slope`, `apmBlockMatrix_mul_transpose_eq_zero_of_apmOrthogonal`:
  pair-cancellation orthogonality for block-APM matrices.
* `kasaiHX_mul_kasaiHZ_transpose`, `kasaiApmHX_mul_kasaiApmHZ_transpose`,
  `kasaiApmHX_mul_transpose_ne_zero_of_unique_noncommute`:
  Kasai Theorem 3.1 (`thm:active-orthogonality`) and parent-orthogonality separation.
* `rank_allApm_add_le`, `CSSCode.numLogical_kasaiApm_ge`,
  `even_hammingNorm_of_allApm_mulVec_eq_zero`, `four_le_minDist_ofCheck_allApm`:
  rank redundancy, tight rate bound, even-weight property, and distance-4 criterion.
* `ApmSmall64.card_qubits`, `ApmSmall64.numLogical`, `ApmSmall64.distance`,
  `ApmSmall64.parent_not_orthogonal`: complete `[[64, 34, 4]]` certification.
* `ApmZhao1152.card_qubits`, `ApmZhao1152.hx_mul_hz_transpose`, `ApmZhao1152.numLogical_ge`,
  `ApmZhao1152.four_le_distance`, `ApmZhao1152.checkWeight_X`, `ApmZhao1152.checkWeight_Z`,
  `ApmZhao1152.parent_not_orthogonal`: complete `n = 1152` high-rate certification.
-/

open Finset Function Matrix Module

/-! ### Auxiliary lemmas -/

private theorem hammingNorm_sum_elim {α β γ : Type*} [Fintype α] [Fintype β]
    [Zero γ] [DecidableEq γ] (f : α → γ) (g : β → γ) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem hammingNorm_prod {α β γ : Type*} [Fintype α] [Fintype β]
    [Zero γ] [DecidableEq γ] (f : α × β → γ) :
    hammingNorm f = ∑ a : α, hammingNorm fun b : β => f (a, b) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]

private theorem f2_natCast_eq_zero_iff (n : ℕ) : (n : F2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private theorem f2_add_eq_zero_iff (a b : F2) : a + b = 0 ↔ a = b := by
  revert a b; decide

private theorem rank_submatrix_equiv {K m n m' n' : Type*} [Field K] [Finite n] [Finite n']
    (H : Matrix m n K) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (H.submatrix e₁ e₂).rank = H.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le H e₁ e₂) ?_
  have h := Matrix.rank_submatrix_le (H.submatrix e₁ e₂) e₁.symm e₂.symm
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h
  exact h

/-- Upper-bounding the `Z`-distance of `CSSCode.ofCheck HX HZ h` by exhibiting a `Z`-logical
candidate `z ∈ ker HX` and an anticommuting `X`-logical candidate `x ∈ ker HZ` with
`x ⬝ᵥ z = 1`. -/
theorem CSSCode.zDistance_le_of_anticomm {ρX ρZ ι : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ι]
    {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} (h : HX * HZᵀ = 0)
    {x z : ι → F2} (hx : HZ *ᵥ x = 0) (hz : HX *ᵥ z = 0) (hdot : x ⬝ᵥ z = 1) :
    (CSSCode.ofCheck HX HZ h).zDistance ≤ hammingNorm z := by
  have hzmem : z ∈ (CSSCode.ofCheck HX HZ h).C_X.dual := by
    rw [CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hz
  have hznot : z ∉ (CSSCode.ofCheck HX HZ h).C_Z := by
    intro hmem
    have hxdual : x ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual := by
      rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
      exact hx
    have h0 : z ⬝ᵥ x = 0 := LinearCode.mem_dual.1 hxdual z hmem
    rw [dotProduct_comm, hdot] at h0
    exact one_ne_zero h0
  exact iInf_le (fun y : {y : ι → F2 // y ∈ (CSSCode.ofCheck HX HZ h).C_X.dual ∧
      y ∉ (CSSCode.ofCheck HX HZ h).C_Z} => (hammingNorm y.val : ℕ∞)) ⟨z, hzmem, hznot⟩

/-! ### Panteleev–Kalachev lifted product CSS codes (`2012.04068v2`) -/

section LiftedProduct

variable {mA nA mB nB G : Type*}

/-- The `X`-check matrix `[ A ⊗ I_{mB} | I_{mA} ⊗ B ]` of the Panteleev–Kalachev lifted product
`LP(A, B)` (arXiv:2012.04068v2, eq. `lp-ansatz`). -/
def lpHX [DecidableEq mA] [DecidableEq mB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2) :
    Matrix (mA × mB × G) ((nA × mB × G) ⊕ (mA × nB × G)) F2 :=
  Matrix.of fun r q =>
    match q with
    | Sum.inl p => if r.2.1 = p.2.1 then A r.1 p.1 r.2.2 p.2.2 else 0
    | Sum.inr p => if r.1 = p.1 then B r.2.1 p.2.1 r.2.2 p.2.2 else 0

/-- The `Z`-check matrix `[ I_{nA} ⊗ B* | A* ⊗ I_{nB} ]` of the Panteleev–Kalachev lifted product
`LP(A, B)` (arXiv:2012.04068v2, eq. `lp-ansatz`), where `(M*) j i = (M i j)ᵀ`. -/
def lpHZ [DecidableEq nA] [DecidableEq nB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2) :
    Matrix (nA × nB × G) ((nA × mB × G) ⊕ (mA × nB × G)) F2 :=
  Matrix.of fun r q =>
    match q with
    | Sum.inl p => if r.1 = p.1 then (B p.2.1 r.2.1)ᵀ r.2.2 p.2.2 else 0
    | Sum.inr p => if r.2.1 = p.2.1 then (A p.1 r.1)ᵀ r.2.2 p.2.2 else 0

@[simp] theorem lpHX_apply_inl [DecidableEq mA] [DecidableEq mB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (i₁ : mA) (i₂ : mB) (g : G) (j₁ : nA) (i₂' : mB) (h : G) :
    lpHX A B (i₁, i₂, g) (Sum.inl (j₁, i₂', h)) = if i₂ = i₂' then A i₁ j₁ g h else 0 :=
  rfl

@[simp] theorem lpHX_apply_inr [DecidableEq mA] [DecidableEq mB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (i₁ : mA) (i₂ : mB) (g : G) (i₁' : mA) (j₂ : nB) (h : G) :
    lpHX A B (i₁, i₂, g) (Sum.inr (i₁', j₂, h)) = if i₁ = i₁' then B i₂ j₂ g h else 0 :=
  rfl

@[simp] theorem lpHZ_apply_inl [DecidableEq nA] [DecidableEq nB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (j₁ : nA) (j₂ : nB) (k : G) (j₁' : nA) (i₂ : mB) (h : G) :
    lpHZ A B (j₁, j₂, k) (Sum.inl (j₁', i₂, h)) = if j₁ = j₁' then B i₂ j₂ h k else 0 :=
  rfl

@[simp] theorem lpHZ_apply_inr [DecidableEq nA] [DecidableEq nB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (j₁ : nA) (j₂ : nB) (k : G) (i₁ : mA) (j₂' : nB) (h : G) :
    lpHZ A B (j₁, j₂, k) (Sum.inr (i₁, j₂', h)) = if j₂ = j₂' then A i₁ j₁ h k else 0 :=
  rfl

/-- **Panteleev–Kalachev CSS orthogonality** (`2012.04068v2`, eqs. `lp-ansatz`, `temp-cond`):
whenever every block of `A` commutes with every block of `B`, the lifted product check matrices
satisfy `lpHX A B * (lpHZ A B)ᵀ = 0`. -/
theorem lpHX_mul_lpHZ_transpose
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB] [Fintype G]
    [DecidableEq mA] [DecidableEq nA] [DecidableEq mB] [DecidableEq nB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (hcomm : ∀ i₁ j₁ i₂ j₂, A i₁ j₁ * B i₂ j₂ = B i₂ j₂ * A i₁ j₁) :
    lpHX A B * (lpHZ A B)ᵀ = 0 := by
  ext ⟨i₁, i₂, g⟩ ⟨j₁, j₂, k⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, lpHX_apply_inl, lpHX_apply_inr, lpHZ_apply_inl, lpHZ_apply_inr]
  have hL : ∑ j₁' : nA, ∑ i₂' : mB, ∑ h : G,
      (if i₂ = i₂' then A i₁ j₁' g h else 0) * (if j₁ = j₁' then B i₂' j₂ h k else 0) =
      (A i₁ j₁ * B i₂ j₂) g k := by
    rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single i₂]
      · simp [Matrix.mul_apply]
      · intro i₂' _ hi₂'
        exact Finset.sum_eq_zero fun h _ => by simp [Ne.symm hi₂']
      · intro hm; exact absurd (Finset.mem_univ i₂) hm
    · intro j₁' _ hj₁'
      refine Finset.sum_eq_zero fun i₂' _ => Finset.sum_eq_zero fun h _ => ?_
      simp [Ne.symm hj₁']
    · intro hm; exact absurd (Finset.mem_univ j₁) hm
  have hR : ∑ i₁' : mA, ∑ j₂' : nB, ∑ h : G,
      (if i₁ = i₁' then B i₂ j₂' g h else 0) * (if j₂ = j₂' then A i₁' j₁ h k else 0) =
      (B i₂ j₂ * A i₁ j₁) g k := by
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single j₂]
      · simp [Matrix.mul_apply]
      · intro j₂' _ hj₂'
        exact Finset.sum_eq_zero fun h _ => by simp [Ne.symm hj₂']
      · intro hm; exact absurd (Finset.mem_univ j₂) hm
    · intro i₁' _ hi₁'
      refine Finset.sum_eq_zero fun j₂' _ => Finset.sum_eq_zero fun h _ => ?_
      simp [Ne.symm hi₁']
    · intro hm; exact absurd (Finset.mem_univ i₁) hm
  rw [hL, hR, hcomm i₁ j₁ i₂ j₂, F2.add_self]

/-- The Panteleev–Kalachev lifted product CSS code `LP(A, B)` on
`(nA × mB × G) ⊕ (mA × nB × G)` qubits (`2012.04068v2`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/lifted_product> -/
def CSSCode.liftedProduct
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB] [Fintype G]
    [DecidableEq mA] [DecidableEq nA] [DecidableEq mB] [DecidableEq nB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (hcomm : ∀ i₁ j₁ i₂ j₂, A i₁ j₁ * B i₂ j₂ = B i₂ j₂ * A i₁ j₁) :
    CSSCode ((nA × mB × G) ⊕ (mA × nB × G)) :=
  CSSCode.ofCheck (lpHX A B) (lpHZ A B) (lpHX_mul_lpHZ_transpose A B hcomm)

/-- The block length of `CSSCode.liftedProduct A B hcomm` is
`(|nA| * |mB| + |mA| * |nB|) * |G|`. -/
theorem card_liftedProduct (mA nA mB nB G : Type*)
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB] [Fintype G] :
    Fintype.card ((nA × mB × G) ⊕ (mA × nB × G)) =
      (Fintype.card nA * Fintype.card mB + Fintype.card mA * Fintype.card nB) *
        Fintype.card G := by
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

/-! #### Exact LDPC row and column weights for lifted product codes -/

/-- Exact Hamming weight of row `(i₁, i₂, g)` of `lpHX A B`. -/
theorem hammingNorm_row_lpHX
    [Fintype nA] [Fintype mB] [Fintype mA] [Fintype nB] [Fintype G]
    [DecidableEq mA] [DecidableEq mB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (i₁ : mA) (i₂ : mB) (g : G) :
    hammingNorm ((lpHX A B).row (i₁, i₂, g)) =
      (∑ j₁ : nA, hammingNorm ((A i₁ j₁).row g)) +
      (∑ j₂ : nB, hammingNorm ((B i₂ j₂).row g)) := by
  have hrow : (lpHX A B).row (i₁, i₂, g) =
      Sum.elim (fun p : nA × mB × G => if i₂ = p.2.1 then A i₁ p.1 g p.2.2 else 0)
        (fun p : mA × nB × G => if i₁ = p.1 then B i₂ p.2.1 g p.2.2 else 0) := by
    funext q; cases q <;> rfl
  rw [hrow, hammingNorm_sum_elim]
  congr 1
  · rw [hammingNorm_prod]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [hammingNorm_prod, Finset.sum_eq_single i₂]
    · simp only [↓reduceIte]; rfl
    · intro i₂' _ hi₂'
      simp only [Ne.symm hi₂', ↓reduceIte]
      exact hammingNorm_zero
    · intro hm; exact absurd (Finset.mem_univ i₂) hm
  · rw [hammingNorm_prod, Finset.sum_eq_single i₁]
    · simp only [↓reduceIte, hammingNorm_prod]; rfl
    · intro i₁' _ hi₁'
      simp only [Ne.symm hi₁', ↓reduceIte]
      exact hammingNorm_zero
    · intro hm; exact absurd (Finset.mem_univ i₁) hm

/-- Exact Hamming weight of a left-block column of `lpHX A B`. -/
theorem hammingNorm_col_lpHX_inl
    [Fintype mA] [Fintype mB] [Fintype G] [DecidableEq mA] [DecidableEq mB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (j₁ : nA) (i₂ : mB) (h : G) :
    hammingNorm ((lpHX A B).col (Sum.inl (j₁, i₂, h))) =
      ∑ i₁ : mA, hammingNorm ((A i₁ j₁).col h) := by
  have hcol : (lpHX A B).col (Sum.inl (j₁, i₂, h)) =
      fun r : mA × mB × G => if r.2.1 = i₂ then A r.1 j₁ r.2.2 h else 0 := rfl
  rw [hcol, hammingNorm_prod]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [hammingNorm_prod, Finset.sum_eq_single i₂]
  · simp only [↓reduceIte]; rfl
  · intro i₂' _ hi₂'
    simp only [hi₂', ↓reduceIte]
    exact hammingNorm_zero
  · intro hm; exact absurd (Finset.mem_univ i₂) hm

/-- Exact Hamming weight of a right-block column of `lpHX A B`. -/
theorem hammingNorm_col_lpHX_inr
    [Fintype mA] [Fintype mB] [Fintype G] [DecidableEq mA] [DecidableEq mB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (i₁ : mA) (j₂ : nB) (h : G) :
    hammingNorm ((lpHX A B).col (Sum.inr (i₁, j₂, h))) =
      ∑ i₂ : mB, hammingNorm ((B i₂ j₂).col h) := by
  have hcol : (lpHX A B).col (Sum.inr (i₁, j₂, h)) =
      fun r : mA × mB × G => if r.1 = i₁ then B r.2.1 j₂ r.2.2 h else 0 := rfl
  rw [hcol, hammingNorm_prod, Finset.sum_eq_single i₁]
  · simp only [↓reduceIte, hammingNorm_prod]; rfl
  · intro i₁' _ hi₁'
    simp only [hi₁', ↓reduceIte]
    exact hammingNorm_zero
  · intro hm; exact absurd (Finset.mem_univ i₁) hm

/-- Exact Hamming weight of row `(j₁, j₂, k)` of `lpHZ A B`. -/
theorem hammingNorm_row_lpHZ
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB] [Fintype G]
    [DecidableEq nA] [DecidableEq nB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (j₁ : nA) (j₂ : nB) (k : G) :
    hammingNorm ((lpHZ A B).row (j₁, j₂, k)) =
      (∑ i₂ : mB, hammingNorm ((B i₂ j₂).col k)) +
      (∑ i₁ : mA, hammingNorm ((A i₁ j₁).col k)) := by
  have hrow : (lpHZ A B).row (j₁, j₂, k) =
      Sum.elim (fun p : nA × mB × G => if j₁ = p.1 then B p.2.1 j₂ p.2.2 k else 0)
        (fun p : mA × nB × G => if j₂ = p.2.1 then A p.1 j₁ p.2.2 k else 0) := by
    funext q; cases q <;> rfl
  rw [hrow, hammingNorm_sum_elim]
  congr 1
  · rw [hammingNorm_prod, Finset.sum_eq_single j₁]
    · simp only [↓reduceIte, hammingNorm_prod]; rfl
    · intro j₁' _ hj₁'
      simp only [Ne.symm hj₁', ↓reduceIte]
      exact hammingNorm_zero
    · intro hm; exact absurd (Finset.mem_univ j₁) hm
  · rw [hammingNorm_prod]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [hammingNorm_prod, Finset.sum_eq_single j₂]
    · simp only [↓reduceIte]; rfl
    · intro j₂' _ hj₂'
      simp only [Ne.symm hj₂', ↓reduceIte]
      exact hammingNorm_zero
    · intro hm; exact absurd (Finset.mem_univ j₂) hm

/-- Exact Hamming weight of a left-block column of `lpHZ A B`. -/
theorem hammingNorm_col_lpHZ_inl
    [Fintype nA] [Fintype nB] [Fintype G] [DecidableEq nA] [DecidableEq nB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (j₁ : nA) (i₂ : mB) (h : G) :
    hammingNorm ((lpHZ A B).col (Sum.inl (j₁, i₂, h))) =
      ∑ j₂ : nB, hammingNorm ((B i₂ j₂).row h) := by
  have hcol : (lpHZ A B).col (Sum.inl (j₁, i₂, h)) =
      fun r : nA × nB × G => if r.1 = j₁ then B i₂ r.2.1 h r.2.2 else 0 := rfl
  rw [hcol, hammingNorm_prod, Finset.sum_eq_single j₁]
  · simp only [↓reduceIte, hammingNorm_prod]; rfl
  · intro j₁' _ hj₁'
    simp only [hj₁', ↓reduceIte]
    exact hammingNorm_zero
  · intro hm; exact absurd (Finset.mem_univ j₁) hm

/-- Exact Hamming weight of a right-block column of `lpHZ A B`. -/
theorem hammingNorm_col_lpHZ_inr
    [Fintype nA] [Fintype nB] [Fintype G] [DecidableEq nA] [DecidableEq nB]
    (A : mA → nA → Matrix G G F2) (B : mB → nB → Matrix G G F2)
    (i₁ : mA) (j₂ : nB) (h : G) :
    hammingNorm ((lpHZ A B).col (Sum.inr (i₁, j₂, h))) =
      ∑ j₁ : nA, hammingNorm ((A i₁ j₁).row h) := by
  have hcol : (lpHZ A B).col (Sum.inr (i₁, j₂, h)) =
      fun r : nA × nB × G => if r.2.1 = j₂ then A i₁ r.1 h r.2.2 else 0 := rfl
  rw [hcol, hammingNorm_prod]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [hammingNorm_prod, Finset.sum_eq_single j₂]
  · simp only [↓reduceIte]; rfl
  · intro j₂' _ hj₂'
    simp only [hj₂', ↓reduceIte]
    exact hammingNorm_zero
  · intro hm; exact absurd (Finset.mem_univ j₂) hm

/-- LDPC row-weight bound for `lpHX A B`. -/
theorem rowWeightLe_lpHX
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB] [Fintype G]
    [DecidableEq mA] [DecidableEq mB]
    {A : mA → nA → Matrix G G F2} {B : mB → nB → Matrix G G F2} {wA wB : ℕ}
    (hA : ∀ i₁ g, ∑ j₁ : nA, hammingNorm ((A i₁ j₁).row g) ≤ wA)
    (hB : ∀ i₂ g, ∑ j₂ : nB, hammingNorm ((B i₂ j₂).row g) ≤ wB) :
    (lpHX A B).RowWeightLe (wA + wB) := by
  rintro ⟨i₁, i₂, g⟩
  rw [hammingNorm_row_lpHX]
  exact Nat.add_le_add (hA i₁ g) (hB i₂ g)

/-- LDPC column-weight bound for `lpHX A B`. -/
theorem colWeightLe_lpHX
    [Fintype mA] [Fintype mB] [Fintype G] [DecidableEq mA] [DecidableEq mB]
    {A : mA → nA → Matrix G G F2} {B : mB → nB → Matrix G G F2} {cA cB : ℕ}
    (hA : ∀ j₁ h, ∑ i₁ : mA, hammingNorm ((A i₁ j₁).col h) ≤ cA)
    (hB : ∀ j₂ h, ∑ i₂ : mB, hammingNorm ((B i₂ j₂).col h) ≤ cB) :
    (lpHX A B).ColWeightLe (max cA cB) := by
  rintro (⟨j₁, i₂, h⟩ | ⟨i₁, j₂, h⟩)
  · rw [hammingNorm_col_lpHX_inl]
    exact (hA j₁ h).trans (le_max_left _ _)
  · rw [hammingNorm_col_lpHX_inr]
    exact (hB j₂ h).trans (le_max_right _ _)

/-- LDPC row-weight bound for `lpHZ A B`. -/
theorem rowWeightLe_lpHZ
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB] [Fintype G]
    [DecidableEq nA] [DecidableEq nB]
    {A : mA → nA → Matrix G G F2} {B : mB → nB → Matrix G G F2} {cA cB : ℕ}
    (hA : ∀ j₁ k, ∑ i₁ : mA, hammingNorm ((A i₁ j₁).col k) ≤ cA)
    (hB : ∀ j₂ k, ∑ i₂ : mB, hammingNorm ((B i₂ j₂).col k) ≤ cB) :
    (lpHZ A B).RowWeightLe (cB + cA) := by
  rintro ⟨j₁, j₂, k⟩
  rw [hammingNorm_row_lpHZ]
  exact Nat.add_le_add (hB j₂ k) (hA j₁ k)

/-- LDPC column-weight bound for `lpHZ A B`. -/
theorem colWeightLe_lpHZ
    [Fintype nA] [Fintype nB] [Fintype G] [DecidableEq nA] [DecidableEq nB]
    {A : mA → nA → Matrix G G F2} {B : mB → nB → Matrix G G F2} {wA wB : ℕ}
    (hA : ∀ i₁ h, ∑ j₁ : nA, hammingNorm ((A i₁ j₁).row h) ≤ wA)
    (hB : ∀ i₂ h, ∑ j₂ : nB, hammingNorm ((B i₂ j₂).row h) ≤ wB) :
    (lpHZ A B).ColWeightLe (max wB wA) := by
  rintro (⟨j₁, i₂, h⟩ | ⟨i₁, j₂, h⟩)
  · rw [hammingNorm_col_lpHZ_inl]
    exact (hB i₂ h).trans (le_max_left _ _)
  · rw [hammingNorm_col_lpHZ_inr]
    exact (hA i₁ h).trans (le_max_right _ _)

/-- When every block of `A` and `B` has row weight at most `1` (e.g. permutation or zero blocks),
every `X`-check of `LP(A, B)` has weight at most `|nA| + |nB|`. -/
theorem rowWeightLe_lpHX_of_block_le_one
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB] [Fintype G]
    [DecidableEq mA] [DecidableEq mB]
    {A : mA → nA → Matrix G G F2} {B : mB → nB → Matrix G G F2}
    (hA : ∀ i₁ j₁, (A i₁ j₁).RowWeightLe 1) (hB : ∀ i₂ j₂, (B i₂ j₂).RowWeightLe 1) :
    (lpHX A B).RowWeightLe (Fintype.card nA + Fintype.card nB) :=
  rowWeightLe_lpHX
    (fun i₁ g => (Finset.sum_le_sum fun j₁ _ => hA i₁ j₁ g).trans (by simp))
    (fun i₂ g => (Finset.sum_le_sum fun j₂ _ => hB i₂ j₂ g).trans (by simp))

/-- When every block of `A` and `B` has column weight at most `1`, every `Z`-check of `LP(A, B)`
has weight at most `|mB| + |mA|`. -/
theorem rowWeightLe_lpHZ_of_block_le_one
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB] [Fintype G]
    [DecidableEq nA] [DecidableEq nB]
    {A : mA → nA → Matrix G G F2} {B : mB → nB → Matrix G G F2}
    (hA : ∀ i₁ j₁, (A i₁ j₁).ColWeightLe 1) (hB : ∀ i₂ j₂, (B i₂ j₂).ColWeightLe 1) :
    (lpHZ A B).RowWeightLe (Fintype.card mB + Fintype.card mA) :=
  rowWeightLe_lpHZ
    (fun j₁ k => (Finset.sum_le_sum fun i₁ _ => hA i₁ j₁ k).trans (by simp))
    (fun j₂ k => (Finset.sum_le_sum fun i₂ _ => hB i₂ j₂ k).trans (by simp))

/-! #### Recovery of Tillich–Zémor hypergraph product at trivial lift `G = Unit` -/

/-- Lift a scalar binary matrix to a block matrix of `1 × 1` blocks indexed by `Unit`. -/
def unitLiftMatrix {r n : Type*} (H : Matrix r n F2) : r → n → Matrix Unit Unit F2 :=
  fun i j => Matrix.of fun _ _ => H i j

/-- All `1 × 1` binary matrices commute unconditionally. -/
theorem unitLiftMatrix_comm {r₁ n₁ r₂ n₂ : Type*}
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (i₁ : r₁) (j₁ : n₁) (i₂ : r₂) (j₂ : n₂) :
    unitLiftMatrix H₁ i₁ j₁ * unitLiftMatrix H₂ i₂ j₂ =
      unitLiftMatrix H₂ i₂ j₂ * unitLiftMatrix H₁ i₁ j₁ := by
  ext ⟨⟩ ⟨⟩
  simp [unitLiftMatrix, Matrix.mul_apply, mul_comm]

/-- Coordinate equivalence dropping the trivial `Unit` lift factor on a product index. -/
def dropUnitEquiv (α β : Type*) : (α × β × Unit) ≃ (α × β) where
  toFun p := (p.1, p.2.1)
  invFun p := (p.1, p.2, ())
  left_inv := fun ⟨_, _, ()⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Qubit-index equivalence between `LP(H₁, H₂ᵀ)` over `Unit` and `HGP(H₁, H₂)`. -/
def lpUnitQubitEquiv (r₁ n₁ r₂ n₂ : Type*) :
    ((n₁ × n₂ × Unit) ⊕ (r₁ × r₂ × Unit)) ≃ ((n₁ × n₂) ⊕ (r₁ × r₂)) :=
  Equiv.sumCongr (dropUnitEquiv n₁ n₂) (dropUnitEquiv r₁ r₂)

/-- At trivial lift `G = Unit`, `lpHX (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ)` coincides with
the Tillich–Zémor `X`-check matrix `hgpHX H₁ H₂` up to dropping `Unit`. -/
theorem lpHX_unit_eq_submatrix_hgpHX {r₁ n₁ r₂ n₂ : Type*} [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    lpHX (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ) =
      (hgpHX H₁ H₂).submatrix (dropUnitEquiv r₁ n₂) (lpUnitQubitEquiv r₁ n₁ r₂ n₂) := by
  ext ⟨i₁, j₂, u⟩ q
  cases u
  cases q with
  | inl p =>
    rcases p with ⟨j₁, j₂', ⟨⟩⟩
    simp [unitLiftMatrix, dropUnitEquiv, lpUnitQubitEquiv]
  | inr p =>
    rcases p with ⟨i₁', i₂, ⟨⟩⟩
    simp [unitLiftMatrix, dropUnitEquiv, lpUnitQubitEquiv]

/-- At trivial lift `G = Unit`, `lpHZ (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ)` coincides with
the Tillich–Zémor `Z`-check matrix `hgpHZ H₁ H₂` up to dropping `Unit`. -/
theorem lpHZ_unit_eq_submatrix_hgpHZ {r₁ n₁ r₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    lpHZ (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ) =
      (hgpHZ H₁ H₂).submatrix (dropUnitEquiv n₁ r₂) (lpUnitQubitEquiv r₁ n₁ r₂ n₂) := by
  ext ⟨j₁, i₂, u⟩ q
  cases u
  cases q with
  | inl p =>
    rcases p with ⟨j₁', j₂, ⟨⟩⟩
    simp [unitLiftMatrix, dropUnitEquiv, lpUnitQubitEquiv]
  | inr p =>
    rcases p with ⟨i₁, i₂', ⟨⟩⟩
    simp [unitLiftMatrix, dropUnitEquiv, lpUnitQubitEquiv]

/-- At trivial lift `G = Unit`, `CSSCode.liftedProduct` encodes the exact same number of logical
qubits as the Tillich–Zémor hypergraph product `CSSCode.hgp H₁ H₂`. -/
theorem CSSCode.numLogical_liftedProduct_unit {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (CSSCode.liftedProduct (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ)
        (unitLiftMatrix_comm H₁ H₂ᵀ)).toStabCode.numLogical =
      (CSSCode.hgp H₁ H₂).toStabCode.numLogical := by
  have h1 := CSSCode.numLogical_ofCheck_add
    (lpHX (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ))
    (lpHZ (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ))
    (lpHX_mul_lpHZ_transpose _ _ (unitLiftMatrix_comm H₁ H₂ᵀ))
  have h2 := CSSCode.numLogical_ofCheck_add
    (hgpHX H₁ H₂) (hgpHZ H₁ H₂) (hgpHX_mul_hgpHZ_transpose H₁ H₂)
  have hrX : (lpHX (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ)).rank = (hgpHX H₁ H₂).rank := by
    rw [lpHX_unit_eq_submatrix_hgpHX]
    exact rank_submatrix_equiv (hgpHX H₁ H₂) (dropUnitEquiv r₁ n₂) (lpUnitQubitEquiv r₁ n₁ r₂ n₂)
  have hrZ : (lpHZ (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ)).rank = (hgpHZ H₁ H₂).rank := by
    rw [lpHZ_unit_eq_submatrix_hgpHZ]
    exact rank_submatrix_equiv (hgpHZ H₁ H₂) (dropUnitEquiv n₁ r₂) (lpUnitQubitEquiv r₁ n₁ r₂ n₂)
  have hcard : Fintype.card ((n₁ × n₂ × Unit) ⊕ (r₁ × r₂ × Unit)) =
      Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) :=
    Fintype.card_congr (lpUnitQubitEquiv r₁ n₁ r₂ n₂)
  change (CSSCode.liftedProduct (unitLiftMatrix H₁) (unitLiftMatrix H₂ᵀ)
      (unitLiftMatrix_comm H₁ H₂ᵀ)).toStabCode.numLogical + _ + _ = _ at h1
  change (CSSCode.hgp H₁ H₂).toStabCode.numLogical + _ + _ = _ at h2
  omega

/-! #### Group-algebra lifted product over any finite (possibly non-abelian) group `G` -/

/-- The Panteleev–Kalachev group-algebra lifted product CSS code over an arbitrary finite group `G`
(not necessarily abelian), obtained by lifting `A` via `leftRegMatrix` and `B` via `rightRegMatrix`
(which commute unconditionally by `leftRegMatrix_mul_rightRegMatrix`). -/
def CSSCode.groupLiftedProduct {mA nA mB nB G : Type*} [Group G]
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB] [Fintype G]
    [DecidableEq mA] [DecidableEq nA] [DecidableEq mB] [DecidableEq nB]
    (A : mA → nA → (G → F2)) (B : mB → nB → (G → F2)) :
    CSSCode ((nA × mB × G) ⊕ (mA × nB × G)) :=
  CSSCode.liftedProduct
    (fun i₁ j₁ => leftRegMatrix (A i₁ j₁))
    (fun i₂ j₂ => rightRegMatrix (B i₂ j₂))
    (fun i₁ j₁ i₂ j₂ => leftRegMatrix_mul_rightRegMatrix (A i₁ j₁) (B i₂ j₂))

end LiftedProduct

/-! ### Affine permutation matrices (APMs) and the affine group `AGL(1, ZMod L)` -/

/-- An affine permutation `x ↦ a * x + b` on `ZMod L`, with invertible slope `a ∈ (ZMod L)ˣ`
and additive shift `b ∈ ZMod L` (Kasai, arXiv:2601.08824v4). -/
@[ext]
structure AffinePerm (L : ℕ) [NeZero L] where
  /-- Invertible multiplicative slope in `(ZMod L)ˣ`. -/
  a : (ZMod L)ˣ
  /-- Additive offset in `ZMod L`. -/
  b : ZMod L
  deriving DecidableEq

namespace AffinePerm

variable {L : ℕ} [NeZero L]

/-- Construct an affine permutation `x ↦ a * x + b` on `ZMod L` from natural numbers `a, b`
with `Nat.Coprime a L`. -/
def ofNat (a b : ℕ) (h : Nat.Coprime a L) : AffinePerm L :=
  ⟨ZMod.unitOfCoprime a h, (b : ZMod L)⟩

@[simp] theorem ofNat_a_val (a b : ℕ) (h : Nat.Coprime a L) :
    ((ofNat (L := L) a b h).a : ZMod L) = (a : ZMod L) :=
  ZMod.coe_unitOfCoprime a h

@[simp] theorem ofNat_b (a b : ℕ) (h : Nat.Coprime a L) :
    (ofNat (L := L) a b h).b = (b : ZMod L) :=
  rfl

/-- Construct an affine permutation `x ↦ a * x + b` on `ZMod L` by explicitly supplying the
multiplicative inverse `aInv` with `a * aInv = 1`, enabling fast kernel reduction of both `f` and
`f⁻¹` in `decide` proofs. -/
def ofInv (a aInv b : ZMod L) (h : a * aInv = 1) : AffinePerm L :=
  ⟨⟨a, aInv, h, by rw [mul_comm, h]⟩, b⟩

@[simp] theorem ofInv_a_val (a aInv b : ZMod L) (h : a * aInv = 1) :
    ((ofInv a aInv b h).a : ZMod L) = a :=
  rfl

@[simp] theorem ofInv_b (a aInv b : ZMod L) (h : a * aInv = 1) :
    (ofInv a aInv b h).b = b :=
  rfl

/-- Evaluation of the affine permutation `f (x) = a * x + b` on `ZMod L`. -/
def eval (f : AffinePerm L) (x : ZMod L) : ZMod L :=
  (f.a : ZMod L) * x + f.b

/-- The bijection `ZMod L ≃ ZMod L` induced by `f`. -/
def toEquiv (f : AffinePerm L) : ZMod L ≃ ZMod L where
  toFun := f.eval
  invFun y := (f.a⁻¹).val * (y - f.b)
  left_inv x := by
    simp only [eval, add_sub_cancel_right]
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv y := by
    simp only [eval]
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]

@[simp] theorem toEquiv_apply (f : AffinePerm L) (x : ZMod L) :
    f.toEquiv x = f.eval x :=
  rfl

/-- The affine permutation matrix `F_{x, y} = 1 ↔ f(x) = y` over `F2` (Kasai `2601.08824v4`). -/
def toMatrix (f : AffinePerm L) : Matrix (ZMod L) (ZMod L) F2 :=
  Matrix.of fun x y => if f.toEquiv x = y then 1 else 0

@[simp] theorem toMatrix_apply (f : AffinePerm L) (x y : ZMod L) :
    f.toMatrix x y = if f.eval x = y then 1 else 0 :=
  rfl

/-- Group structure on `AffinePerm L` (`AGL(1, ZMod L)`) in diagrammatic composition order,
`(f * g).eval x = g.eval (f.eval x)`, so that `toMatrix` is a group-to-matrix homomorphism
`(f * g).toMatrix = f.toMatrix * g.toMatrix`. -/
instance : Group (AffinePerm L) where
  one := ⟨1, 0⟩
  mul f g := ⟨f.a * g.a, (g.a : ZMod L) * f.b + g.b⟩
  inv f := ⟨f.a⁻¹, -((f.a⁻¹).val * f.b)⟩
  mul_assoc f g h := by
    apply AffinePerm.ext
    · exact mul_assoc f.a g.a h.a
    · change (h.a : ZMod L) * ((g.a : ZMod L) * f.b + g.b) + h.b =
        ((g.a * h.a : (ZMod L)ˣ) : ZMod L) * f.b + ((h.a : ZMod L) * g.b + h.b)
      rw [Units.val_mul]
      ring
  one_mul f := by
    apply AffinePerm.ext
    · exact one_mul f.a
    · change (f.a : ZMod L) * 0 + f.b = f.b
      simp
  mul_one f := by
    apply AffinePerm.ext
    · exact mul_one f.a
    · change ((1 : (ZMod L)ˣ) : ZMod L) * f.b + 0 = f.b
      simp
  inv_mul_cancel f := by
    apply AffinePerm.ext
    · exact inv_mul_cancel f.a
    · change (f.a : ZMod L) * -((f.a⁻¹).val * f.b) + f.b = 0
      calc
        (f.a : ZMod L) * -((f.a⁻¹).val * f.b) + f.b
            = -(((f.a : ZMod L) * (f.a⁻¹).val) * f.b) + f.b := by ring
        _ = 0 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, neg_add_cancel]

@[simp] theorem one_a : (1 : AffinePerm L).a = 1 := rfl
@[simp] theorem one_b : (1 : AffinePerm L).b = 0 := rfl
@[simp] theorem mul_a (f g : AffinePerm L) : (f * g).a = f.a * g.a := rfl
@[simp] theorem mul_b (f g : AffinePerm L) : (f * g).b = (g.a : ZMod L) * f.b + g.b := rfl
@[simp] theorem inv_a (f : AffinePerm L) : f⁻¹.a = f.a⁻¹ := rfl
@[simp] theorem inv_b (f : AffinePerm L) : f⁻¹.b = -((f.a⁻¹).val * f.b) := rfl

@[simp] theorem eval_one (x : ZMod L) : (1 : AffinePerm L).eval x = x := by
  simp [eval]

@[simp] theorem eval_mul (f g : AffinePerm L) (x : ZMod L) :
    (f * g).eval x = g.eval (f.eval x) := by
  simp only [eval, mul_a, mul_b, Units.val_mul]
  ring

@[simp] theorem eval_inv (f : AffinePerm L) (y : ZMod L) :
    f⁻¹.eval y = f.toEquiv.symm y := by
  simp only [eval, inv_a, inv_b, toEquiv, Equiv.coe_fn_symm_mk]
  ring

@[simp] theorem eval_eval_inv (f : AffinePerm L) (y : ZMod L) :
    f.eval (f⁻¹.eval y) = y := by
  rw [eval_inv]
  exact f.toEquiv.apply_symm_apply y

@[simp] theorem eval_inv_eval (f : AffinePerm L) (x : ZMod L) :
    f⁻¹.eval (f.eval x) = x := by
  rw [eval_inv]
  exact f.toEquiv.symm_apply_apply x

/-- `toMatrix` sends the identity affine permutation to the identity matrix. -/
@[simp] theorem toMatrix_one : (1 : AffinePerm L).toMatrix = 1 := by
  ext x y
  simp [Matrix.one_apply]

/-- `toMatrix` is multiplicative: `(f * g).toMatrix = f.toMatrix * g.toMatrix`. -/
@[simp] theorem toMatrix_mul (f g : AffinePerm L) :
    (f * g).toMatrix = f.toMatrix * g.toMatrix := by
  ext x z
  simp only [toMatrix_apply, eval_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (f.eval x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro hm; exact absurd (Finset.mem_univ (f.eval x)) hm

/-- `toMatrix` sends inverses to transposes: `f⁻¹.toMatrix = f.toMatrixᵀ`. -/
@[simp] theorem toMatrix_inv (f : AffinePerm L) :
    f⁻¹.toMatrix = f.toMatrixᵀ := by
  ext x y
  simp only [toMatrix_apply, eval_inv, Matrix.transpose_apply]
  have hiff : f.toEquiv.symm x = y ↔ f.eval y = x := by
    rw [Equiv.symm_apply_eq, toEquiv_apply, eq_comm]
  simp [hiff]

/-- The affine-permutation matrix representation as a monoid homomorphism
`AGL(1, ZMod L) →* Matrix (ZMod L) (ZMod L) F2`. -/
def toMatrixHom : AffinePerm L →* Matrix (ZMod L) (ZMod L) F2 where
  toFun := toMatrix
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul

/-- Distinct affine permutations define distinct permutation matrices over `F2`. -/
theorem toMatrix_injective : Function.Injective (toMatrix (L := L)) := by
  intro f g hfg
  have heval : ∀ x : ZMod L, f.eval x = g.eval x := by
    intro x
    have h1 := congrFun (congrFun hfg x) (f.eval x)
    simp only [toMatrix_apply, ↓reduceIte] at h1
    by_contra hne
    have hne' : g.eval x ≠ f.eval x := Ne.symm hne
    simp [hne'] at h1
  have hb : f.b = g.b := by
    have h0 := heval 0
    simpa [eval] using h0
  have ha : (f.a : ZMod L) = (g.a : ZMod L) := by
    have h1 := heval 1
    simp only [eval, mul_one, hb] at h1
    exact add_right_cancel h1
  exact AffinePerm.ext (Units.ext ha) hb

/-- Algebraic commutation criterion in `AGL(1, ZMod L)`:
`f` and `g` commute if and only if `(f.a - 1) * g.b = (g.a - 1) * f.b` in `ZMod L`. -/
theorem commute_iff (f g : AffinePerm L) :
    Commute f g ↔ ((f.a : ZMod L) - 1) * g.b = ((g.a : ZMod L) - 1) * f.b := by
  rw [Commute, SemiconjBy, AffinePerm.ext_iff]
  simp only [mul_a, mul_b, mul_comm f.a g.a, true_and]
  constructor
  · intro h
    calc
      ((f.a : ZMod L) - 1) * g.b = ((f.a : ZMod L) * g.b + f.b) - g.b - f.b := by ring
      _ = ((g.a : ZMod L) * f.b + g.b) - g.b - f.b := by rw [← h]
      _ = ((g.a : ZMod L) - 1) * f.b := by ring
  · intro h
    calc
      (g.a : ZMod L) * f.b + g.b = ((g.a : ZMod L) - 1) * f.b + f.b + g.b := by ring
      _ = ((f.a : ZMod L) - 1) * g.b + f.b + g.b := by rw [← h]
      _ = (f.a : ZMod L) * g.b + f.b := by ring

/-- Matrix commutation criterion for affine permutation matrices:
`f.toMatrix` and `g.toMatrix` commute if and only if `(f.a - 1) * g.b = (g.a - 1) * f.b`. -/
theorem commute_toMatrix_iff (f g : AffinePerm L) :
    Commute f.toMatrix g.toMatrix ↔
      ((f.a : ZMod L) - 1) * g.b = ((g.a : ZMod L) - 1) * f.b := by
  rw [← commute_iff, Commute, SemiconjBy, Commute, SemiconjBy, ← toMatrix_mul, ← toMatrix_mul,
    toMatrix_injective.eq_iff]

/-- Every row of an affine permutation matrix has exact Hamming weight `1`. -/
theorem hammingNorm_row_toMatrix (f : AffinePerm L) (x : ZMod L) :
    hammingNorm (f.toMatrix.row x) = 1 := by
  rw [hammingNorm]
  have hfilt : Finset.univ.filter (fun y : ZMod L => f.toMatrix.row x y ≠ 0) = {f.eval x} := by
    ext y
    simp only [Finset.mem_singleton, Matrix.row_apply, toMatrix_apply]
    by_cases h : f.eval x = y
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hfilt, Finset.card_singleton]

/-- Every column of an affine permutation matrix has exact Hamming weight `1`. -/
theorem hammingNorm_col_toMatrix (f : AffinePerm L) (y : ZMod L) :
    hammingNorm (f.toMatrix.col y) = 1 := by
  have hcol : f.toMatrix.col y = f⁻¹.toMatrix.row y := by
    funext x
    rw [Matrix.col_apply, Matrix.row_apply, toMatrix_inv, Matrix.transpose_apply]
  rw [hcol, hammingNorm_row_toMatrix]

/-- Every affine permutation matrix has row weight at most `1`. -/
theorem rowWeightLe_toMatrix (f : AffinePerm L) : f.toMatrix.RowWeightLe 1 :=
  fun x => (hammingNorm_row_toMatrix f x).le

/-- Every affine permutation matrix has column weight at most `1`. -/
theorem colWeightLe_toMatrix (f : AffinePerm L) : f.toMatrix.ColWeightLe 1 :=
  fun y => (hammingNorm_col_toMatrix f y).le

/-- Left multiplication of a vector by `f.toMatrix` evaluates at `f.eval x`. -/
@[simp] theorem toMatrix_mulVec_apply (f : AffinePerm L) (v : ZMod L → F2) (x : ZMod L) :
    (f.toMatrix *ᵥ v) x = v (f.eval x) := by
  simp only [Matrix.mulVec, dotProduct, toMatrix_apply]
  rw [Finset.sum_eq_single (f.eval x)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro hm; exact absurd (Finset.mem_univ (f.eval x)) hm

/-- Left multiplication of a vector by `f.toMatrixᵀ` evaluates at `f⁻¹.eval y`. -/
@[simp] theorem toMatrix_transpose_mulVec_apply (f : AffinePerm L) (v : ZMod L → F2) (y : ZMod L) :
    (f.toMatrixᵀ *ᵥ v) y = v (f⁻¹.eval y) := by
  rw [← toMatrix_inv, toMatrix_mulVec_apply]

/-- Number-theoretic non-coincidence criterion for affine permutations on `ZMod L`:
if `gcd((f.a - g.a).val, L)` does not divide `(g.b - f.b).val`, then `f.eval x ≠ g.eval x` for
every `x : ZMod L`. -/
theorem eval_ne_of_not_gcd_dvd (f g : AffinePerm L)
    (h : ¬ Nat.gcd ((f.a : ZMod L) - (g.a : ZMod L)).val L ∣ (g.b - f.b).val) (x : ZMod L) :
    f.eval x ≠ g.eval x := by
  intro hfx
  apply h
  have heq : ((f.a : ZMod L) - (g.a : ZMod L)) * x = g.b - f.b := by
    simp only [eval] at hfx
    calc
      ((f.a : ZMod L) - (g.a : ZMod L)) * x
          = ((f.a : ZMod L) * x + f.b) - ((g.a : ZMod L) * x + g.b) + (g.b - f.b) := by ring
      _ = g.b - f.b := by rw [hfx, sub_self, zero_add]
  rw [← heq, ZMod.val_mul]
  set da : ℕ := ((f.a : ZMod L) - (g.a : ZMod L)).val
  have hd1 : Nat.gcd da L ∣ da := Nat.gcd_dvd_left da L
  have hdL : Nat.gcd da L ∣ L := Nat.gcd_dvd_right da L
  have hmod := Nat.div_add_mod (da * x.val) L
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hdL _)).1
    (by rw [hmod]; exact dvd_mul_of_dvd_left hd1 _)

end AffinePerm

/-- The affine group `AGL(1, ZMod L)` is genuinely non-abelian for every `L ≥ 3`. -/
theorem exists_not_commute_affinePerm {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ f g : AffinePerm L, ¬ Commute f g := by
  refine ⟨⟨-1, 0⟩, ⟨1, 1⟩, ?_⟩
  rw [AffinePerm.commute_iff]
  simp only [Units.val_neg, Units.val_one, mul_one, sub_self, zero_mul]
  intro h
  have h2 : ((2 : ℕ) : ZMod L) = 0 := by
    have hneg : (-1 - 1 : ZMod L) = -((2 : ℕ) : ZMod L) := by push_cast; ring
    rw [hneg, neg_eq_zero] at h
    exact h
  have hdvd : L ∣ 2 := (ZMod.natCast_eq_zero_iff 2 L).1 h2
  have hle : L ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-! ### Block matrices, pair-cancellation orthogonality, and `CSSCode.apmCSS` -/

section BlockAPM

/-- Flatten a block matrix `M : ρ → κ → Matrix ι ι F2` to a matrix on `(ρ × ι) × (κ × ι)`. -/
def blockMatrix {ρ κ ι : Type*} (M : ρ → κ → Matrix ι ι F2) :
    Matrix (ρ × ι) (κ × ι) F2 :=
  Matrix.of fun p q => M p.1 q.1 p.2 q.2

@[simp] theorem blockMatrix_apply {ρ κ ι : Type*} (M : ρ → κ → Matrix ι ι F2)
    (i : ρ) (x : ι) (j : κ) (y : ι) :
    blockMatrix M (i, x) (j, y) = M i j x y :=
  rfl

/-- Transpose of a block matrix. -/
theorem blockMatrix_transpose {ρ κ ι : Type*} (M : ρ → κ → Matrix ι ι F2) :
    (blockMatrix M)ᵀ = blockMatrix (fun j i => (M i j)ᵀ) := by
  ext ⟨j, y⟩ ⟨i, x⟩
  rfl

/-- Block matrix multiplication equals blockwise matrix product sum. -/
theorem blockMatrix_mul {ρ κ σ ι : Type*} [Fintype κ] [Fintype ι]
    (M : ρ → κ → Matrix ι ι F2) (N : κ → σ → Matrix ι ι F2) :
    blockMatrix M * blockMatrix N = blockMatrix (fun i k => ∑ j : κ, M i j * N j k) := by
  ext ⟨i, x⟩ ⟨k, z⟩
  simp only [Matrix.mul_apply, blockMatrix_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Orthogonality `blockMatrix HX * (blockMatrix HZ)ᵀ = 0` holds if and only if every block inner
product `∑ j, HX i j * (HZ k j)ᵀ` vanishes. -/
theorem blockMatrix_mul_transpose_eq_zero_iff {ρX ρZ κ ι : Type*} [Fintype κ] [Fintype ι]
    (HX : ρX → κ → Matrix ι ι F2) (HZ : ρZ → κ → Matrix ι ι F2) :
    blockMatrix HX * (blockMatrix HZ)ᵀ = 0 ↔
      ∀ i k, ∑ j : κ, HX i j * (HZ k j)ᵀ = 0 := by
  rw [blockMatrix_transpose, blockMatrix_mul]
  constructor
  · intro h i k
    ext x z
    exact congrFun (congrFun h (i, x)) (k, z)
  · intro h
    ext ⟨i, x⟩ ⟨k, z⟩
    simp [-Matrix.sum_apply, h i k]

/-- Exact Hamming weight of row `(i, x)` of `blockMatrix M`. -/
theorem hammingNorm_row_blockMatrix {ρ κ ι : Type*} [Fintype κ] [Fintype ι]
    (M : ρ → κ → Matrix ι ι F2) (i : ρ) (x : ι) :
    hammingNorm ((blockMatrix M).row (i, x)) = ∑ j : κ, hammingNorm ((M i j).row x) :=
  hammingNorm_prod _

/-- Exact Hamming weight of column `(j, y)` of `blockMatrix M`. -/
theorem hammingNorm_col_blockMatrix {ρ κ ι : Type*} [Fintype ρ] [Fintype ι]
    (M : ρ → κ → Matrix ι ι F2) (j : κ) (y : ι) :
    hammingNorm ((blockMatrix M).col (j, y)) = ∑ i : ρ, hammingNorm ((M i j).col y) :=
  hammingNorm_prod _

/-- Matrix associated to an optional affine permutation: `none ↦ 0`, `some f ↦ f.toMatrix`. -/
def optAffineMatrix {L : ℕ} [NeZero L] : Option (AffinePerm L) → Matrix (ZMod L) (ZMod L) F2
  | none => 0
  | some f => f.toMatrix

/-- Product `p * q⁻¹` on `Option (AffinePerm L)`, returning `none` if either block is zero. -/
def optApmMulInv {L : ℕ} [NeZero L] :
    Option (AffinePerm L) → Option (AffinePerm L) → Option (AffinePerm L)
  | some f, some g => some (f * g⁻¹)
  | _, _ => none

@[simp] theorem optAffineMatrix_none {L : ℕ} [NeZero L] :
    optAffineMatrix (none : Option (AffinePerm L)) = 0 :=
  rfl

@[simp] theorem optAffineMatrix_some {L : ℕ} [NeZero L] (f : AffinePerm L) :
    optAffineMatrix (some f) = f.toMatrix :=
  rfl

/-- Multiplication of an optional APM by the transpose of another optional APM. -/
theorem optAffineMatrix_mul_transpose {L : ℕ} [NeZero L]
    (p q : Option (AffinePerm L)) :
    optAffineMatrix p * (optAffineMatrix q)ᵀ = optAffineMatrix (optApmMulInv p q) := by
  cases p <;> cases q <;> simp [optAffineMatrix, optApmMulInv]

/-- Block matrix over `F2` lifted from an array of optional affine permutations. -/
def apmBlockMatrix {ρ κ : Type*} {L : ℕ} [NeZero L]
    (M : ρ → κ → Option (AffinePerm L)) : Matrix (ρ × ZMod L) (κ × ZMod L) F2 :=
  blockMatrix (fun i j => optAffineMatrix (M i j))

/-- Exact Hamming weight of row `(i, x)` of `apmBlockMatrix M`: the number of non-empty blocks
in row `i`. -/
theorem hammingNorm_row_apmBlockMatrix {ρ κ : Type*} [Fintype κ] {L : ℕ} [NeZero L]
    (M : ρ → κ → Option (AffinePerm L)) (i : ρ) (x : ZMod L) :
    hammingNorm ((apmBlockMatrix M).row (i, x)) =
      (Finset.univ.filter fun j : κ => (M i j).isSome).card := by
  rw [apmBlockMatrix, hammingNorm_row_blockMatrix, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : M i j with
  | none =>
    simp only [optAffineMatrix_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact hammingNorm_zero
  | some f => simp [AffinePerm.hammingNorm_row_toMatrix]

/-- Exact Hamming weight of column `(j, y)` of `apmBlockMatrix M`: the number of non-empty blocks
in column `j`. -/
theorem hammingNorm_col_apmBlockMatrix {ρ κ : Type*} [Fintype ρ] {L : ℕ} [NeZero L]
    (M : ρ → κ → Option (AffinePerm L)) (j : κ) (y : ZMod L) :
    hammingNorm ((apmBlockMatrix M).col (j, y)) =
      (Finset.univ.filter fun i : ρ => (M i j).isSome).card := by
  rw [apmBlockMatrix, hammingNorm_col_blockMatrix, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : M i j with
  | none =>
    simp only [optAffineMatrix_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact hammingNorm_zero
  | some f => simp [AffinePerm.hammingNorm_col_toMatrix]

/-- Exact entrywise characterization of vanishing sums of products `P_k * Q_kᵀ` of affine
permutation matrices over `F2`: the sum vanishes if and only if for every `(x, y)`, the number of
indices `k` with `(P_k * Q_k⁻¹)(x) = y` is even. -/
theorem sum_toMatrix_mul_transpose_eq_zero_iff {κ : Type*} [Fintype κ] {L : ℕ} [NeZero L]
    (P Q : κ → AffinePerm L) :
    (∑ k : κ, (P k).toMatrix * (Q k).toMatrixᵀ) = 0 ↔
      ∀ x y : ZMod L, Even (Finset.univ.filter fun k : κ => (P k * (Q k)⁻¹).eval x = y).card := by
  have hsum : ∀ x y : ZMod L,
      (∑ k : κ, (P k).toMatrix * (Q k).toMatrixᵀ) x y =
        ((Finset.univ.filter fun k : κ => (P k * (Q k)⁻¹).eval x = y).card : F2) := by
    intro x y
    simp only [Matrix.sum_apply, ← AffinePerm.toMatrix_inv, ← AffinePerm.toMatrix_mul,
      AffinePerm.toMatrix_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  constructor
  · intro h x y
    have h0 := congrFun (congrFun h x) y
    rw [hsum x y, Matrix.zero_apply, f2_natCast_eq_zero_iff] at h0
    exact h0
  · intro h
    ext x y
    rw [hsum x y, Matrix.zero_apply, f2_natCast_eq_zero_iff]
    exact h x y

/-- **Pair-cancellation theorem for optional affine permutation matrices:**
if every non-empty value in `h : κ → Option (AffinePerm L)` occurs with even multiplicity,
then `∑ k, optAffineMatrix (h k) = 0` over `F2`. -/
theorem sum_optAffineMatrix_eq_zero_of_even_fiber {κ : Type*} [Fintype κ]
    {L : ℕ} [NeZero L] (h : κ → Option (AffinePerm L))
    (heven : ∀ k : κ, (h k).isSome →
      Even (Finset.univ.filter fun k' : κ => h k' = h k).card) :
    (∑ k : κ, optAffineMatrix (h k)) = 0 := by
  let imgs : Finset (Option (AffinePerm L)) := Finset.univ.image h
  rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := imgs)
    (fun k _ => Finset.mem_image_of_mem h (Finset.mem_univ k))]
  refine Finset.sum_eq_zero fun opt hopt => ?_
  cases opt with
  | none =>
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rw [hk.2, optAffineMatrix_none]
  | some f =>
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.1 hopt
    have hconst : ∑ k ∈ Finset.univ.filter (fun k => h k = some f), optAffineMatrix (h k) =
        ((Finset.univ.filter fun k => h k = some f).card : F2) • f.toMatrix := by
      have h1 : ∀ k ∈ Finset.univ.filter (fun k => h k = some f),
          optAffineMatrix (h k) = f.toMatrix := fun k hk => by
        rw [(Finset.mem_filter.1 hk).2, optAffineMatrix_some]
      rw [Finset.sum_congr rfl h1, Finset.sum_const]
      ext x y
      simp
    rw [hconst]
    have hev : Even (Finset.univ.filter fun k => h k = some f).card := by
      simpa [hk₀] using heven k₀ (by simp [hk₀])
    rw [(f2_natCast_eq_zero_iff _).2 hev, zero_smul]

/-- **Pair-cancellation sufficiency for block products of APMs:**
if every affine permutation `g` appears as `P k * (Q k)⁻¹` an even number of times,
then `∑ k, (P k).toMatrix * (Q k).toMatrixᵀ = 0`. -/
theorem sum_toMatrix_mul_transpose_eq_zero_of_even_fiber {κ : Type*} [Fintype κ]
    {L : ℕ} [NeZero L] (P Q : κ → AffinePerm L)
    (heven : ∀ g : AffinePerm L,
      Even (Finset.univ.filter fun k : κ => P k * (Q k)⁻¹ = g).card) :
    (∑ k : κ, (P k).toMatrix * (Q k).toMatrixᵀ) = 0 := by
  have hrew : (∑ k : κ, (P k).toMatrix * (Q k).toMatrixᵀ) =
      ∑ k : κ, optAffineMatrix (some (P k * (Q k)⁻¹)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hrew]
  refine sum_optAffineMatrix_eq_zero_of_even_fiber (fun k => some (P k * (Q k)⁻¹)) ?_
  intro k _
  have hfilt : (Finset.univ.filter fun k' : κ =>
      (some (P k' * (Q k')⁻¹) : Option (AffinePerm L)) = some (P k * (Q k)⁻¹)) =
      Finset.univ.filter fun k' : κ => P k' * (Q k')⁻¹ = P k * (Q k)⁻¹ := by
    ext k'; simp
  rw [hfilt]
  exact heven (P k * (Q k)⁻¹)

/-- Exact two-term cancellation equivalence:
`P₁ * Q₁ᵀ + P₂ * Q₂ᵀ = 0 ↔ P₁ * Q₁⁻¹ = P₂ * Q₂⁻¹`. -/
theorem add_toMatrix_mul_transpose_eq_zero_iff {L : ℕ} [NeZero L]
    (P₁ Q₁ P₂ Q₂ : AffinePerm L) :
    P₁.toMatrix * Q₁.toMatrixᵀ + P₂.toMatrix * Q₂.toMatrixᵀ = 0 ↔
      P₁ * Q₁⁻¹ = P₂ * Q₂⁻¹ := by
  rw [← AffinePerm.toMatrix_inv, ← AffinePerm.toMatrix_inv,
    ← AffinePerm.toMatrix_mul, ← AffinePerm.toMatrix_mul]
  constructor
  · intro h
    apply AffinePerm.toMatrix_injective
    ext x y
    exact (f2_add_eq_zero_iff _ _).1 (congrFun (congrFun h x) y)
  · intro h
    rw [h]
    ext x y
    exact F2.add_self _

/-- For equal-slope APMs (in particular all circulant permutation matrices, `a₀ = 1`),
the matrices `(f k).toMatrix` are linearly independent over `F2`, so pair cancellation is both
necessary and sufficient: `∑ k, (f k).toMatrix = 0 ↔ ∀ g, Even #{k | f k = g}`. -/
theorem sum_toMatrix_eq_zero_iff_of_eq_slope {κ : Type*} [Fintype κ]
    {L : ℕ} [NeZero L] (a₀ : (ZMod L)ˣ) (f : κ → AffinePerm L) (hslope : ∀ k, (f k).a = a₀) :
    (∑ k : κ, (f k).toMatrix) = 0 ↔
      ∀ g : AffinePerm L, Even (Finset.univ.filter fun k : κ => f k = g).card := by
  constructor
  · intro h g
    by_cases hga : g.a = a₀
    · have h0 := congrFun (congrFun h 0) g.b
      simp only [Matrix.sum_apply, AffinePerm.toMatrix_apply, AffinePerm.eval, mul_zero, zero_add,
        Matrix.zero_apply] at h0
      have hfilt : (Finset.univ.filter fun k : κ => f k = g) =
          Finset.univ.filter fun k : κ => (f k).b = g.b := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, AffinePerm.ext_iff, hslope k, hga,
          true_and]
      rw [hfilt, ← f2_natCast_eq_zero_iff, Finset.card_filter, Nat.cast_sum]
      simpa [Nat.cast_ite] using h0
    · have hempty : (Finset.univ.filter fun k : κ => f k = g) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hfg
        exact hga (hfg ▸ hslope k)
      rw [hempty, Finset.card_empty]
      exact Even.zero
  · intro heven
    have hrew : (∑ k : κ, (f k).toMatrix) =
        ∑ k : κ, (f k).toMatrix * (1 : AffinePerm L).toMatrixᵀ :=
      Finset.sum_congr rfl fun k _ => by simp
    rw [hrew]
    refine sum_toMatrix_mul_transpose_eq_zero_of_even_fiber f (fun _ => 1) ?_
    simpa using heven

/-- Decidable pair-cancellation orthogonality certificate for block-APM parity-check matrices
`HX, HZ` with optional affine permutation entries. Evaluation cost is `O(|ρX| * |ρZ| * |κ|^2)`
arithmetic operations in `ZMod L`, independent of the lift matrix size `L`. -/
def ApmOrthogonal {ρX ρZ κ : Type*} [Fintype κ] {L : ℕ} [NeZero L]
    (HX : ρX → κ → Option (AffinePerm L)) (HZ : ρZ → κ → Option (AffinePerm L)) : Prop :=
  ∀ (i : ρX) (j : ρZ) (k : κ), (optApmMulInv (HX i k) (HZ j k)).isSome →
    Even (Finset.univ.filter fun k' : κ =>
      optApmMulInv (HX i k') (HZ j k') = optApmMulInv (HX i k) (HZ j k)).card

instance {ρX ρZ κ : Type*} [Fintype ρX] [Fintype ρZ] [Fintype κ]
    {L : ℕ} [NeZero L]
    (HX : ρX → κ → Option (AffinePerm L)) (HZ : ρZ → κ → Option (AffinePerm L)) :
    Decidable (ApmOrthogonal HX HZ) := by
  unfold ApmOrthogonal
  infer_instance

/-- Soundness of the `ApmOrthogonal` certificate: pair cancellation implies CSS orthogonality
`apmBlockMatrix HX * (apmBlockMatrix HZ)ᵀ = 0`. -/
theorem apmBlockMatrix_mul_transpose_eq_zero_of_apmOrthogonal
    {ρX ρZ κ : Type*} [Fintype κ] {L : ℕ} [NeZero L]
    {HX : ρX → κ → Option (AffinePerm L)} {HZ : ρZ → κ → Option (AffinePerm L)}
    (h : ApmOrthogonal HX HZ) :
    apmBlockMatrix HX * (apmBlockMatrix HZ)ᵀ = 0 := by
  rw [apmBlockMatrix, apmBlockMatrix, blockMatrix_mul_transpose_eq_zero_iff]
  intro i j
  have hsum : (∑ k : κ, optAffineMatrix (HX i k) * (optAffineMatrix (HZ j k))ᵀ) =
      ∑ k : κ, optAffineMatrix (optApmMulInv (HX i k) (HZ j k)) :=
    Finset.sum_congr rfl fun k _ => optAffineMatrix_mul_transpose _ _
  rw [hsum]
  exact sum_optAffineMatrix_eq_zero_of_even_fiber
    (fun k => optApmMulInv (HX i k) (HZ j k)) (h i j)

/-- The CSS code on `κ × ZMod L` lifted from block-APM arrays `HX, HZ` satisfying
`ApmOrthogonal HX HZ`. -/
def CSSCode.apmCSS {ρX ρZ κ : Type*} [Fintype ρX] [Fintype ρZ] [Fintype κ]
    {L : ℕ} [NeZero L]
    (HX : ρX → κ → Option (AffinePerm L)) (HZ : ρZ → κ → Option (AffinePerm L))
    (h : ApmOrthogonal HX HZ) : CSSCode (κ × ZMod L) :=
  CSSCode.ofCheck (apmBlockMatrix HX) (apmBlockMatrix HZ)
    (apmBlockMatrix_mul_transpose_eq_zero_of_apmOrthogonal h)

/-- An APM-lifted CSS code on `κ × ZMod L` has `|κ| * L` physical qubits. -/
theorem card_apmCSS (κ : Type*) [Fintype κ] (L : ℕ) [NeZero L] :
    Fintype.card (κ × ZMod L) = Fintype.card κ * L := by
  rw [Fintype.card_prod, ZMod.card]

/-- General logical-qubit lower bound for `CSSCode.apmCSS`:
`|κ| * L ≤ k + (|ρX| + |ρZ|) * L`. -/
theorem CSSCode.numLogical_apmCSS_ge {ρX ρZ κ : Type*}
    [Fintype ρX] [Fintype ρZ] [Fintype κ] {L : ℕ} [NeZero L]
    (HX : ρX → κ → Option (AffinePerm L)) (HZ : ρZ → κ → Option (AffinePerm L))
    (h : ApmOrthogonal HX HZ) :
    Fintype.card κ * L ≤
      (CSSCode.apmCSS HX HZ h).toStabCode.numLogical +
        (Fintype.card ρX + Fintype.card ρZ) * L := by
  have hnum := CSSCode.numLogical_ofCheck_add (apmBlockMatrix HX) (apmBlockMatrix HZ)
    (apmBlockMatrix_mul_transpose_eq_zero_of_apmOrthogonal h)
  rw [card_apmCSS] at hnum
  have hrX : (apmBlockMatrix HX).rank ≤ Fintype.card ρX * L := by
    have h1 := LinearCode.finrank_ofCheck_add_rank (apmBlockMatrix HX)ᵀ
    rw [Matrix.rank_transpose, Fintype.card_prod, ZMod.card] at h1
    omega
  have hrZ : (apmBlockMatrix HZ).rank ≤ Fintype.card ρZ * L := by
    have h1 := LinearCode.finrank_ofCheck_add_rank (apmBlockMatrix HZ)ᵀ
    rw [Matrix.rank_transpose, Fintype.card_prod, ZMod.card] at h1
    omega
  change (CSSCode.apmCSS HX HZ h).toStabCode.numLogical +
    (apmBlockMatrix HX).rank + (apmBlockMatrix HZ).rank = Fintype.card κ * L at hnum
  have hmul : (Fintype.card ρX + Fintype.card ρZ) * L =
      Fintype.card ρX * L + Fintype.card ρZ * L := Nat.add_mul _ _ _
  omega

end BlockAPM

/-! ### Kasai active-orthogonality qLDPC codes (Kasai `2601.08824v4`, Theorem 3.1) -/

section KasaiActiveOrthogonality

/-- The active index-difference set `Δ = {(k - i) mod M | 0 ≤ i, k < J} ⊆ ZMod M`
(Kasai, arXiv:2601.08824v4, Section 3). -/
def activeDiffSet (J M : ℕ) [NeZero M] : Finset (ZMod M) :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin J × Fin J =>
    (p.2.val : ZMod M) - (p.1.val : ZMod M)

theorem mem_activeDiffSet_iff {J M : ℕ} [NeZero M] {r : ZMod M} :
    r ∈ activeDiffSet J M ↔ ∃ i k : Fin J, r = (k.val : ZMod M) - (i.val : ZMod M) := by
  simp only [activeDiffSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_self,
    true_and, Prod.exists]
  exact ⟨fun ⟨i, k, h⟩ => ⟨i, k, h.symm⟩, fun ⟨i, k, h⟩ => ⟨i, k, h.symm⟩⟩

/-- Block array for Kasai's `X`-check matrix `[ F_{j - i} | G_{j - i} ]` (`J × 2M` blocks). -/
def kasaiBlockHX (J : ℕ) {M : ℕ} [NeZero M] {ι : Type*}
    (F G : ZMod M → Matrix ι ι F2) : Fin J → (ZMod M ⊕ ZMod M) → Matrix ι ι F2
  | i, Sum.inl j => F (j - (i.val : ZMod M))
  | i, Sum.inr j => G (j - (i.val : ZMod M))

/-- Block array for Kasai's `Z`-check matrix `[ G_{k - j}ᵀ | F_{k - j}ᵀ ]` (`J × 2M` blocks). -/
def kasaiBlockHZ (J : ℕ) {M : ℕ} [NeZero M] {ι : Type*}
    (F G : ZMod M → Matrix ι ι F2) : Fin J → (ZMod M ⊕ ZMod M) → Matrix ι ι F2
  | k, Sum.inl j => (G ((k.val : ZMod M) - j))ᵀ
  | k, Sum.inr j => (F ((k.val : ZMod M) - j))ᵀ

/-- Kasai's `X`-parity-check matrix on `(ZMod M ⊕ ZMod M) × ι` qubits. -/
def kasaiHX (J : ℕ) {M : ℕ} [NeZero M] {ι : Type*}
    (F G : ZMod M → Matrix ι ι F2) :
    Matrix (Fin J × ι) ((ZMod M ⊕ ZMod M) × ι) F2 :=
  blockMatrix (kasaiBlockHX J F G)

/-- Kasai's `Z`-parity-check matrix on `(ZMod M ⊕ ZMod M) × ι` qubits. -/
def kasaiHZ (J : ℕ) {M : ℕ} [NeZero M] {ι : Type*}
    (F G : ZMod M → Matrix ι ι F2) :
    Matrix (Fin J × ι) ((ZMod M ⊕ ZMod M) × ι) F2 :=
  blockMatrix (kasaiBlockHZ J F G)

/-- Exact block inner product `(kasaiHX J F G * (kasaiHZ J F G)ᵀ)_{i, k}` equals
`∑ u : ZMod M, (F u * G (r - u) + G (r - u) * F u)` where `r = k - i`. -/
theorem kasai_block_inner {J M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (F G : ZMod M → Matrix ι ι F2) (i k : Fin J) :
    (∑ q : ZMod M ⊕ ZMod M, kasaiBlockHX J F G i q * (kasaiBlockHZ J F G k q)ᵀ) =
      ∑ u : ZMod M,
        (F u * G (((k.val : ZMod M) - (i.val : ZMod M)) - u) +
          G (((k.val : ZMod M) - (i.val : ZMod M)) - u) * F u) := by
  set i' : ZMod M := (i.val : ZMod M)
  set k' : ZMod M := (k.val : ZMod M)
  rw [Fintype.sum_sum_type]
  simp only [kasaiBlockHX, kasaiBlockHZ, Matrix.transpose_transpose]
  have h1 : (∑ j : ZMod M, F (j - i') * G (k' - j)) =
      ∑ u : ZMod M, F u * G ((k' - i') - u) := by
    refine Fintype.sum_equiv (Equiv.subRight i') _ _ fun j => ?_
    have hsub : k' - j = (k' - i') - (j - i') := by ring
    change F (j - i') * G (k' - j) = F (j - i') * G ((k' - i') - (j - i'))
    rw [hsub]
  have h2 : (∑ j : ZMod M, G (j - i') * F (k' - j)) =
      ∑ u : ZMod M, G ((k' - i') - u) * F u := by
    refine Fintype.sum_equiv (Equiv.subLeft k') _ _ fun j => ?_
    have hsub : j - i' = (k' - i') - (k' - j) := by ring
    change G (j - i') * F (k' - j) = G ((k' - i') - (k' - j)) * F (k' - j)
    rw [hsub]
  rw [h1, h2, ← Finset.sum_add_distrib]

/-- **Kasai Theorem 3.1 (`thm:active-orthogonality`, arXiv:2601.08824v4, general block form):**
if `F u` and `G (r - u)` commute for all active differences `r ∈ Δ` and all `u : ZMod M`,
then `kasaiHX J F G * (kasaiHZ J F G)ᵀ = 0`. -/
theorem kasaiHX_mul_kasaiHZ_transpose {J M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (F G : ZMod M → Matrix ι ι F2)
    (hcomm : ∀ r ∈ activeDiffSet J M, ∀ u : ZMod M, Commute (F u) (G (r - u))) :
    kasaiHX J F G * (kasaiHZ J F G)ᵀ = 0 := by
  rw [kasaiHX, kasaiHZ, blockMatrix_mul_transpose_eq_zero_iff]
  intro i k
  rw [kasai_block_inner]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hr : (k.val : ZMod M) - (i.val : ZMod M) ∈ activeDiffSet J M :=
    mem_activeDiffSet_iff.2 ⟨i, k, rfl⟩
  have hc := hcomm _ hr u
  rw [hc.eq]
  ext x y
  exact F2.add_self _

/-! #### Specialization to Affine Permutation Matrices (Kasai APM-LDPC family) -/

/-- Block array of `AffinePerm P` entries for Kasai's `X`-check matrix. -/
def kasaiApmBlockHX (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) : Fin J → (ZMod M ⊕ ZMod M) → AffinePerm P
  | i, Sum.inl j => F (j - (i.val : ZMod M))
  | i, Sum.inr j => G (j - (i.val : ZMod M))

/-- Block array of `AffinePerm P` entries for Kasai's `Z`-check matrix (with inverses giving
transposed permutation matrices). -/
def kasaiApmBlockHZ (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) : Fin J → (ZMod M ⊕ ZMod M) → AffinePerm P
  | k, Sum.inl j => (G ((k.val : ZMod M) - j))⁻¹
  | k, Sum.inr j => (F ((k.val : ZMod M) - j))⁻¹

/-- Kasai APM-LDPC `X`-check matrix on `(ZMod M ⊕ ZMod M) × ZMod P` qubits. -/
def kasaiApmHX (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) :
    Matrix (Fin J × ZMod P) ((ZMod M ⊕ ZMod M) × ZMod P) F2 :=
  blockMatrix fun i q => (kasaiApmBlockHX J F G i q).toMatrix

/-- Kasai APM-LDPC `Z`-check matrix on `(ZMod M ⊕ ZMod M) × ZMod P` qubits. -/
def kasaiApmHZ (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) :
    Matrix (Fin J × ZMod P) ((ZMod M ⊕ ZMod M) × ZMod P) F2 :=
  blockMatrix fun k q => (kasaiApmBlockHZ J F G k q).toMatrix

theorem kasaiApmHX_eq_kasaiHX (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) :
    kasaiApmHX J F G = kasaiHX J (fun u => (F u).toMatrix) (fun u => (G u).toMatrix) := by
  ext ⟨i, x⟩ ⟨q, y⟩
  cases q <;> rfl

theorem kasaiApmHZ_eq_kasaiHZ (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) :
    kasaiApmHZ J F G = kasaiHZ J (fun u => (F u).toMatrix) (fun u => (G u).toMatrix) := by
  ext ⟨k, x⟩ ⟨q, y⟩
  cases q <;>
    simp only [kasaiApmHZ, kasaiHZ, blockMatrix_apply, kasaiApmBlockHZ, kasaiBlockHZ,
      AffinePerm.toMatrix_inv]

/-- Decidable affine active-orthogonality condition of Kasai Theorem 3.1 (`2601.08824v4`):
`(F u).a - 1` times `(G (r - u)).b` equals `(G (r - u)).a - 1` times `(F u).b` in `ZMod P`
for every active difference `r ∈ activeDiffSet J M` and every `u : ZMod M`. -/
def KasaiApmActiveOrth (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) : Prop :=
  ∀ r ∈ activeDiffSet J M, ∀ u : ZMod M,
    (((F u).a : ZMod P) - 1) * (G (r - u)).b = (((G (r - u)).a : ZMod P) - 1) * (F u).b

instance (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P] (F G : ZMod M → AffinePerm P) :
    Decidable (KasaiApmActiveOrth J F G) := by
  unfold KasaiApmActiveOrth
  infer_instance

/-- **Kasai Theorem 3.1 (`thm:active-orthogonality`, APM form):**
if `KasaiApmActiveOrth J F G` holds, then `kasaiApmHX J F G * (kasaiApmHZ J F G)ᵀ = 0`.
Verification requires only `O(|Δ| * M)` modular arithmetic checks in `ZMod P`, avoiding any
`2MP × 2MP` binary matrix multiplication. -/
theorem kasaiApmHX_mul_kasaiApmHZ_transpose {J M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) (h : KasaiApmActiveOrth J F G) :
    kasaiApmHX J F G * (kasaiApmHZ J F G)ᵀ = 0 := by
  rw [kasaiApmHX_eq_kasaiHX, kasaiApmHZ_eq_kasaiHZ]
  refine kasaiHX_mul_kasaiHZ_transpose _ _ fun r hr u => ?_
  exact (AffinePerm.commute_toMatrix_iff (F u) (G (r - u))).2 (h r hr u)

/-- The Kasai APM-LDPC CSS code on `(ZMod M ⊕ ZMod M) × ZMod P` qubits
(Kasai `2601.08824v4`; Zhao et al. `2604.16209v2`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/kasai> -/
def CSSCode.kasaiApm (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) (h : KasaiApmActiveOrth J F G) :
    CSSCode ((ZMod M ⊕ ZMod M) × ZMod P) :=
  CSSCode.ofCheck (kasaiApmHX J F G) (kasaiApmHZ J F G)
    (kasaiApmHX_mul_kasaiApmHZ_transpose F G h)

/-- Block length of `CSSCode.kasaiApm J F G h`: `n = 2 * M * P`. -/
theorem card_kasaiApm (M P : ℕ) [NeZero M] [NeZero P] :
    Fintype.card ((ZMod M ⊕ ZMod M) × ZMod P) = 2 * M * P := by
  rw [Fintype.card_prod, Fintype.card_sum, ZMod.card, ZMod.card]
  ring

/-- Every `X`-check of `kasaiApm` has exact Hamming weight `2 * M`. -/
theorem hammingNorm_row_kasaiApmHX (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) (i : Fin J) (x : ZMod P) :
    hammingNorm ((kasaiApmHX J F G).row (i, x)) = 2 * M := by
  rw [kasaiApmHX, hammingNorm_row_blockMatrix]
  have h1 : ∀ q : ZMod M ⊕ ZMod M, hammingNorm ((kasaiApmBlockHX J F G i q).toMatrix.row x) = 1 :=
    fun q => AffinePerm.hammingNorm_row_toMatrix _ x
  simp_rw [h1]
  simp [Fintype.card_sum, ZMod.card, two_mul]

/-- Every `Z`-check of `kasaiApm` has exact Hamming weight `2 * M`. -/
theorem hammingNorm_row_kasaiApmHZ (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) (k : Fin J) (x : ZMod P) :
    hammingNorm ((kasaiApmHZ J F G).row (k, x)) = 2 * M := by
  rw [kasaiApmHZ, hammingNorm_row_blockMatrix]
  have h1 : ∀ q : ZMod M ⊕ ZMod M, hammingNorm ((kasaiApmBlockHZ J F G k q).toMatrix.row x) = 1 :=
    fun q => AffinePerm.hammingNorm_row_toMatrix _ x
  simp_rw [h1]
  simp [Fintype.card_sum, ZMod.card, two_mul]

/-- Every physical qubit of `kasaiApm` participates in exactly `J` `X`-checks. -/
theorem hammingNorm_col_kasaiApmHX (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) (q : (ZMod M ⊕ ZMod M) × ZMod P) :
    hammingNorm ((kasaiApmHX J F G).col q) = J := by
  obtain ⟨c, y⟩ := q
  rw [kasaiApmHX, hammingNorm_col_blockMatrix]
  have h1 : ∀ i : Fin J, hammingNorm ((kasaiApmBlockHX J F G i c).toMatrix.col y) = 1 :=
    fun i => AffinePerm.hammingNorm_col_toMatrix _ y
  simp_rw [h1]
  simp

/-- Every physical qubit of `kasaiApm` participates in exactly `J` `Z`-checks. -/
theorem hammingNorm_col_kasaiApmHZ (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) (q : (ZMod M ⊕ ZMod M) × ZMod P) :
    hammingNorm ((kasaiApmHZ J F G).col q) = J := by
  obtain ⟨c, y⟩ := q
  rw [kasaiApmHZ, hammingNorm_col_blockMatrix]
  have h1 : ∀ k : Fin J, hammingNorm ((kasaiApmBlockHZ J F G k c).toMatrix.col y) = 1 :=
    fun k => AffinePerm.hammingNorm_col_toMatrix _ y
  simp_rw [h1]
  simp

/-- Every physical qubit of `kasaiApm` has total check degree `2 * J` (`J` `X` + `J` `Z`). -/
theorem qubitCheckDegree_kasaiApm (J : ℕ) {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) (q : (ZMod M ⊕ ZMod M) × ZMod P) :
    hammingNorm ((kasaiApmHX J F G).col q) + hammingNorm ((kasaiApmHZ J F G).col q) = 2 * J := by
  rw [hammingNorm_col_kasaiApmHX, hammingNorm_col_kasaiApmHZ, two_mul]

/-- **Active-vs-latent separation (breaking parent orthogonality):**
if at some parent row pair `(i, k)` with difference `r = k - i` there is a unique index `u₀`
where `F u₀` and `G (r - u₀)` fail to commute, then the full `M × 2M` parent matrices fail CSS
orthogonality (`kasaiApmHX M F G * (kasaiApmHZ M F G)ᵀ ≠ 0`). -/
theorem kasaiApmHX_mul_transpose_ne_zero_of_unique_noncommute {M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) (i k : Fin M) (u₀ : ZMod M)
    (hnc : ¬ Commute (F u₀) (G (((k.val : ZMod M) - (i.val : ZMod M)) - u₀)))
    (hother : ∀ u : ZMod M, u ≠ u₀ →
      Commute (F u) (G (((k.val : ZMod M) - (i.val : ZMod M)) - u))) :
    kasaiApmHX M F G * (kasaiApmHZ M F G)ᵀ ≠ 0 := by
  intro h0
  rw [kasaiApmHX_eq_kasaiHX, kasaiApmHZ_eq_kasaiHZ, kasaiHX, kasaiHZ,
    blockMatrix_mul_transpose_eq_zero_iff] at h0
  have hik := h0 i k
  rw [kasai_block_inner] at hik
  set r : ZMod M := (k.val : ZMod M) - (i.val : ZMod M)
  have hsingle : (∑ u : ZMod M, ((F u).toMatrix * (G (r - u)).toMatrix +
      (G (r - u)).toMatrix * (F u).toMatrix)) =
      (F u₀).toMatrix * (G (r - u₀)).toMatrix + (G (r - u₀)).toMatrix * (F u₀).toMatrix := by
    rw [Finset.sum_eq_single u₀]
    · intro u _ hu
      have hc : (F u).toMatrix * (G (r - u)).toMatrix = (G (r - u)).toMatrix * (F u).toMatrix := by
        rw [← AffinePerm.toMatrix_mul, ← AffinePerm.toMatrix_mul, (hother u hu).eq]
      rw [hc]
      ext x y
      exact F2.add_self _
    · intro hm; exact absurd (Finset.mem_univ u₀) hm
  rw [hsingle] at hik
  apply hnc
  rw [Commute, SemiconjBy]
  apply AffinePerm.toMatrix_injective
  rw [AffinePerm.toMatrix_mul, AffinePerm.toMatrix_mul]
  ext x y
  exact (f2_add_eq_zero_iff _ _).1 (congrFun (congrFun hik x) y)

end KasaiActiveOrthogonality

/-! ### Structural rank, even-weight, and distance-4 theorems for all-APM block matrices -/

section AllApmStructure

variable {J P : ℕ} [NeZero P] {κ : Type*}

/-- Summing all `P` rows in any single block-row `i` of an all-APM block matrix yields the
all-ones vector `1`. -/
theorem sum_blockRow_allApm (A : Fin J → κ → AffinePerm P) (i : Fin J) (q : κ × ZMod P) :
    (∑ x : ZMod P, blockMatrix (fun i' j => (A i' j).toMatrix) (i, x) q) = 1 := by
  obtain ⟨j, y⟩ := q
  simp only [blockMatrix_apply, AffinePerm.toMatrix_apply]
  rw [Finset.sum_eq_single ((A i j)⁻¹.eval y)]
  · simp only [AffinePerm.eval_eval_inv, ↓reduceIte]
  · intro x _ hx
    have hne : (A i j).eval x ≠ y := by
      intro heq
      apply hx
      rw [← heq, AffinePerm.eval_inv_eval]
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **All-APM rank redundancy:** any `Fin J × κ` all-APM block matrix over `ZMod P` has at least
`J - 1` linearly independent row dependencies (the sums of pairs of block-rows vanish), so
`rank H + (J - 1) ≤ J * P`. -/
theorem rank_allApm_add_le [Finite κ] (A : Fin J → κ → AffinePerm P) :
    (blockMatrix fun i j => (A i j).toMatrix).rank + (J - 1) ≤ J * P := by
  have := Fintype.ofFinite κ
  cases J with
  | zero =>
    have h1 := LinearCode.finrank_ofCheck_add_rank
      (blockMatrix fun i : Fin 0 => fun j : κ => (A i j).toMatrix)ᵀ
    rw [Matrix.rank_transpose, Fintype.card_prod, Fintype.card_fin, zero_mul] at h1
    omega
  | succ m =>
    set H := blockMatrix fun i : Fin (m + 1) => fun j : κ => (A i j).toMatrix
    let v : Fin m → (Fin (m + 1) × ZMod P) → F2 :=
      fun t p => if p.1 = 0 ∨ p.1 = t.succ then 1 else 0
    have hvMem : ∀ t : Fin m, v t ∈ LinearCode.ofCheck Hᵀ := by
      intro t
      rw [LinearCode.mem_ofCheck]
      funext q
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
        Pi.zero_apply]
      have hterm : ∀ i : Fin (m + 1),
          (∑ x : ZMod P, H (i, x) q * v t (i, x)) =
            if i = 0 ∨ i = t.succ then 1 else 0 := by
        intro i
        by_cases hi : i = 0 ∨ i = t.succ
        · simp only [v, hi, ↓reduceIte, mul_one]
          exact sum_blockRow_allApm A i q
        · simp [v, hi]
      simp_rw [hterm]
      rw [Fin.sum_univ_succ]
      simp only [true_or, ↓reduceIte, Fin.succ_ne_zero, false_or]
      rw [Finset.sum_eq_single t]
      · simp [F2.add_self]
      · intro s _ hs
        have hne : s.succ ≠ t.succ := fun h => hs (Fin.succ_injective _ h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ t) hm
    have hvLI : LinearIndependent F2
        (fun t : Fin m => (⟨v t, hvMem t⟩ : LinearCode.ofCheck Hᵀ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc s
      have hval := congrFun (congrArg Subtype.val hc) (s.succ, 0)
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hval
      rw [Finset.sum_eq_single s] at hval
      · simpa [v] using hval
      · intro t _ ht
        have hne : s.succ ≠ t.succ := fun h => ht (Fin.succ_injective _ h).symm
        simp [v, Fin.succ_ne_zero, hne]
      · intro hm; exact absurd (Finset.mem_univ s) hm
    have hlow : m ≤ Module.finrank F2 (LinearCode.ofCheck Hᵀ) := by
      simpa [Fintype.card_fin] using hvLI.fintype_card_le_finrank
    have hnull := LinearCode.finrank_ofCheck_add_rank Hᵀ
    rw [Matrix.rank_transpose, Fintype.card_prod, Fintype.card_fin, ZMod.card] at hnull
    change H.rank + m ≤ (m + 1) * P
    omega

/-- **Tight logical-qubit lower bound for Kasai APM-LDPC codes:**
for every `J, M, P` (`M, P ≥ 1`),
`2 * M * P + 2 * (J - 1) ≤ (CSSCode.kasaiApm J F G h).toStabCode.numLogical + 2 * J * P`.
In particular, when `M = 2 * J` (rate-`1/2` geometry `L = 4 * J`), every Kasai APM code encodes
at least `2 * J * P + 2 * (J - 1)` logical qubits (strictly exceeding rate `1/2` for all
`J ≥ 2`). -/
theorem CSSCode.numLogical_kasaiApm_ge {J M P : ℕ} [NeZero M] [NeZero P]
    (F G : ZMod M → AffinePerm P) (h : KasaiApmActiveOrth J F G) :
    2 * M * P + 2 * (J - 1) ≤
      (CSSCode.kasaiApm J F G h).toStabCode.numLogical + 2 * J * P := by
  have hnum := CSSCode.numLogical_ofCheck_add (kasaiApmHX J F G) (kasaiApmHZ J F G)
    (kasaiApmHX_mul_kasaiApmHZ_transpose F G h)
  rw [card_kasaiApm] at hnum
  have hrX := rank_allApm_add_le (kasaiApmBlockHX J F G)
  have hrZ := rank_allApm_add_le (kasaiApmBlockHZ J F G)
  have hmul : 2 * J * P = J * P + J * P := by ring
  change (CSSCode.kasaiApm J F G h).toStabCode.numLogical +
    (kasaiApmHX J F G).rank + (kasaiApmHZ J F G).rank = 2 * M * P at hnum
  change (kasaiApmHX J F G).rank + (J - 1) ≤ J * P at hrX
  change (kasaiApmHZ J F G).rank + (J - 1) ≤ J * P at hrZ
  omega

/-- Every codeword in the kernel of an all-APM block matrix with `J ≥ 1` has even Hamming weight
(because the sum of all `P` rows in block-row `0` is the all-ones vector). -/
theorem even_hammingNorm_of_allApm_mulVec_eq_zero [Fintype κ] (hJ : 0 < J)
    (A : Fin J → κ → AffinePerm P) {v : κ × ZMod P → F2}
    (hv : blockMatrix (fun i j => (A i j).toMatrix) *ᵥ v = 0) :
    Even (hammingNorm v) := by
  set i₀ : Fin J := ⟨0, hJ⟩
  have hsum0 : (∑ x : ZMod P, (blockMatrix (fun i j => (A i j).toMatrix) *ᵥ v) (i₀, x)) = 0 := by
    rw [hv]; simp
  simp only [Matrix.mulVec, dotProduct] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hinner : ∀ q : κ × ZMod P,
      (∑ x : ZMod P, blockMatrix (fun i j => (A i j).toMatrix) (i₀, x) q * v q) = v q := by
    intro q
    rw [← Finset.sum_mul, sum_blockRow_allApm A i₀ q, one_mul]
  simp_rw [hinner] at hsum0
  have hcast : (hammingNorm v : F2) = ∑ q : κ × ZMod P, v q := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    generalize v q = a
    revert a; decide
  rw [← f2_natCast_eq_zero_iff, hcast]
  exact hsum0

/-- Algebraic column-distinctness criterion for an all-APM block matrix with `0 < J`:
if no two distinct block-columns `j₁ ≠ j₂` share a common row signature at any `r₀ : ZMod P`,
then all columns of `blockMatrix (fun i j => (A i j).toMatrix)` are pairwise distinct. -/
theorem col_injective_allApm (hJ : 0 < J) (A : Fin J → κ → AffinePerm P)
    (hsep : ∀ j₁ j₂ : κ, j₁ ≠ j₂ → ∀ r₀ : ZMod P, ∃ i : Fin J,
      (A ⟨0, hJ⟩ j₁ * (A i j₁)⁻¹).eval r₀ ≠ (A ⟨0, hJ⟩ j₂ * (A i j₂)⁻¹).eval r₀) :
    Function.Injective (blockMatrix fun i j => (A i j).toMatrix).col := by
  rintro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ hcol
  have hinv_eq : ∀ i : Fin J, (A i j₁)⁻¹.eval y₁ = (A i j₂)⁻¹.eval y₂ := by
    intro i
    have h1 := congrFun hcol (i, (A i j₁)⁻¹.eval y₁)
    simp only [Matrix.col_apply, blockMatrix_apply, AffinePerm.toMatrix_apply,
      AffinePerm.eval_eval_inv, ↓reduceIte] at h1
    have hev2 : (A i j₂).eval ((A i j₁)⁻¹.eval y₁) = y₂ := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h1
      exact one_ne_zero h1
    rw [← hev2, AffinePerm.eval_inv_eval]
  set r₀ : ZMod P := (A ⟨0, hJ⟩ j₁)⁻¹.eval y₁ with hr₀_def
  have hy₁ : (A ⟨0, hJ⟩ j₁).eval r₀ = y₁ := by
    rw [hr₀_def, AffinePerm.eval_eval_inv]
  have hy₂ : (A ⟨0, hJ⟩ j₂).eval r₀ = y₂ := by
    rw [hr₀_def, hinv_eq ⟨0, hJ⟩, AffinePerm.eval_eval_inv]
  have hj : j₁ = j₂ := by
    by_contra hne
    obtain ⟨i, hi⟩ := hsep j₁ j₂ hne r₀
    apply hi
    rw [AffinePerm.eval_mul, AffinePerm.eval_mul, hy₁, hy₂, hinv_eq i]
  subst hj
  rw [← hy₁, hy₂]

/-- **Distance-4 criterion for all-APM block parity-check matrices:**
combining column injectivity (`minDist ≥ 3`) with even codeword weights (`Even (hammingNorm v)`)
certifies classical minimum distance at least `4` for `ker H`. -/
theorem four_le_minDist_ofCheck_allApm [Fintype κ] (hJ : 0 < J) (A : Fin J → κ → AffinePerm P)
    (hsep : ∀ j₁ j₂ : κ, j₁ ≠ j₂ → ∀ r₀ : ZMod P, ∃ i : Fin J,
      (A ⟨0, hJ⟩ j₁ * (A i j₁)⁻¹).eval r₀ ≠ (A ⟨0, hJ⟩ j₂ * (A i j₂)⁻¹).eval r₀) :
    (4 : ℕ∞) ≤ ClassicalCode.minDist
      (LinearCode.ofCheck (blockMatrix fun i j => (A i j).toMatrix) : Set (κ × ZMod P → F2)) := by
  set H := blockMatrix fun i j => (A i j).toMatrix
  have hcolInj : Function.Injective H.col := col_injective_allApm hJ A hsep
  have h3 : (3 : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck H : Set (κ × ZMod P → F2)) := by
    rw [LinearCode.three_le_minDist_ofCheck_iff]
    refine ⟨fun ⟨j, y⟩ hq => ?_, fun ⟨j₁, y₁⟩ q₂ hne a ha => ?_⟩
    · have h1 := congrFun hq (⟨0, hJ⟩, (A ⟨0, hJ⟩ j)⁻¹.eval y)
      simp only [H, Matrix.col_apply, blockMatrix_apply, AffinePerm.toMatrix_apply,
        AffinePerm.eval_eval_inv, ↓reduceIte, Pi.zero_apply] at h1
      exact one_ne_zero h1
    · have ha0 : a ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at ha
        have h1 := congrFun ha (⟨0, hJ⟩, (A ⟨0, hJ⟩ j₁)⁻¹.eval y₁)
        simp only [H, Matrix.col_apply, blockMatrix_apply, AffinePerm.toMatrix_apply,
          AffinePerm.eval_eval_inv, ↓reduceIte, Pi.zero_apply] at h1
        exact one_ne_zero h1
      have ha1 : a = 1 := by
        generalize a = b at ha0 ⊢
        revert b; decide
      rw [ha1, one_smul] at ha
      exact hne (hcolInj ha)
  change ((4 : ℕ) : ℕ∞) ≤ _
  rw [LinearCode.natCast_le_minDist_iff]
  intro v hv hv0
  have hge3 : 3 ≤ hammingNorm v := by
    have h3' := (LinearCode.natCast_le_minDist_iff (LinearCode.ofCheck H) (d := 3)).1
      (by simpa using h3)
    exact h3' v hv hv0
  have heven : Even (hammingNorm v) :=
    even_hammingNorm_of_allApm_mulVec_eq_zero hJ A (LinearCode.mem_ofCheck.1 hv)
  obtain ⟨m, hm⟩ := heven
  omega

/-- Lift-size-independent `O(|κ|^2)` distance-4 certificate for all-APM block matrices:
using `AffinePerm.eval_ne_of_not_gcd_dvd`, column injectivity is certified purely from pairwise
`gcd` divisibility checks on the block entries, without enumerating `ZMod P`. -/
theorem four_le_minDist_ofCheck_allApm_of_gcd [Fintype κ] (hJ : 0 < J)
    (A : Fin J → κ → AffinePerm P)
    (hsep : ∀ j₁ j₂ : κ, j₁ ≠ j₂ → ∃ i : Fin J,
      let f := A ⟨0, hJ⟩ j₁ * (A i j₁)⁻¹
      let g := A ⟨0, hJ⟩ j₂ * (A i j₂)⁻¹
      ¬ Nat.gcd ((f.a : ZMod P) - (g.a : ZMod P)).val P ∣ (g.b - f.b).val) :
    (4 : ℕ∞) ≤ ClassicalCode.minDist
      (LinearCode.ofCheck (blockMatrix fun i j => (A i j).toMatrix) : Set (κ × ZMod P → F2)) := by
  refine four_le_minDist_ofCheck_allApm hJ A fun j₁ j₂ hne r₀ => ?_
  obtain ⟨i, hi⟩ := hsep j₁ j₂ hne
  exact ⟨i, AffinePerm.eval_ne_of_not_gcd_dvd _ _ hi r₀⟩

end AllApmStructure

/-! ### Sparse bitmask right-inverse certificate for all-APM block matrices -/

section SparseRankCertificate

private def boolToF2 (b : Bool) : F2 :=
  if b then 1 else 0

private theorem boolToF2_xor (a b : Bool) :
    boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

/-- Bitwise XOR of a list of natural-number bitmasks. -/
def listXor : List ℕ → ℕ
  | [] => 0
  | m :: ms => m ^^^ listXor ms

private theorem boolToF2_testBit_listXor (l : List ℕ) (k : ℕ) :
    boolToF2 ((listXor l).testBit k) = (l.map fun m => boolToF2 (m.testBit k)).sum := by
  induction l with
  | nil => simp [listXor, boolToF2]
  | cons m ms ih =>
    simp only [listXor, Nat.testBit_xor, boolToF2_xor, ih, List.map_cons, List.sum_cons]

/-- Soundness of a sparse bitmask right-inverse certificate for an all-APM block matrix `H`:
selecting `r` rows `sel : Fin r → Fin J × ZMod P` and assigning a bitmask `rMask q` to each
qubit `q`, if for every selected row `t` the XOR of `rMask (j, (A i j).eval x)` over all block
columns `j ∈ cols` equals `2 ^ t.val`, then `r ≤ H.rank`. -/
theorem rank_allApm_ge_of_bitmask_rightInv {J P r : ℕ} [NeZero P] {κ : Type*} [Finite κ]
    (A : Fin J → κ → AffinePerm P) (cols : List κ) (hnd : cols.Nodup)
    (hmem : ∀ j : κ, j ∈ cols) (sel : Fin r → Fin J × ZMod P)
    (rMask : κ × ZMod P → ℕ)
    (hrinv : ∀ t : Fin r,
      listXor (cols.map fun j => rMask (j, (A (sel t).1 j).eval (sel t).2)) = 2 ^ t.val) :
    r ≤ (blockMatrix fun i j => (A i j).toMatrix).rank := by
  classical
  have := Fintype.ofFinite κ
  set H := blockMatrix fun i j => (A i j).toMatrix
  let Hsub : Matrix (Fin r) (κ × ZMod P) F2 := H.submatrix sel id
  let R : Matrix (κ × ZMod P) (Fin r) F2 :=
    Matrix.of fun q k => boolToF2 ((rMask q).testBit k.val)
  have hHR : Hsub * R = 1 := by
    ext t k
    have hbit := congrArg (fun m => boolToF2 (m.testBit k.val)) (hrinv t)
    rw [Nat.testBit_two_pow, boolToF2_testBit_listXor, List.map_map] at hbit
    have h1 : (1 : Matrix (Fin r) (Fin r) F2) t k = boolToF2 (decide (t.val = k.val)) := by
      by_cases htk : t = k
      · subst htk; simp [boolToF2]
      · have hne : t.val ≠ k.val := fun h => htk (Fin.ext h)
        simp [htk, hne, boolToF2]
    rw [h1, ← hbit]
    have hlist : (cols.map ((fun m => boolToF2 (m.testBit k.val)) ∘
        fun j => rMask (j, (A (sel t).1 j).eval (sel t).2))).sum =
        ∑ j : κ, boolToF2 ((rMask (j, (A (sel t).1 j).eval (sel t).2)).testBit k.val) := by
      have htoFinset : cols.toFinset = Finset.univ := by
        ext j; simp [hmem j]
      rw [← htoFinset, ← List.sum_toFinset _ hnd]
      rfl
    rw [hlist]
    simp only [Hsub, H, R, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact AffinePerm.toMatrix_mulVec_apply (A (sel t).1 j)
      (fun y => boolToF2 ((rMask (j, y)).testBit k.val)) (sel t).2
  have hrank := Matrix.rank_eq_card_of_mul_eq_one hHR
  rw [Fintype.card_fin] at hrank
  rw [← hrank]
  exact Matrix.rank_submatrix_le H sel id

end SparseRankCertificate

/-! ### Certified instance 1: non-abelian `[[64, 34, 4]]` Kasai APM-LDPC code -/

namespace ApmSmall64

/-- Left-half affine permutations `F : ZMod 4 → AffinePerm 8` (non-circulant, with `F 0` breaking
parent commutation with `G 2`). -/
def F : ZMod 4 → AffinePerm 8 := fun u =>
  match u.val with
  | 0 => AffinePerm.ofInv 5 5 0 (by decide)
  | 1 => AffinePerm.ofInv 5 5 6 (by decide)
  | 2 => AffinePerm.ofInv 7 7 7 (by decide)
  | _ => AffinePerm.ofInv 5 5 6 (by decide)

/-- Right-half affine permutations `G : ZMod 4 → AffinePerm 8`. -/
def G : ZMod 4 → AffinePerm 8 := fun u =>
  match u.val with
  | 0 => AffinePerm.ofInv 5 5 6 (by decide)
  | 1 => AffinePerm.ofInv 5 5 6 (by decide)
  | 2 => AffinePerm.ofInv 3 3 1 (by decide)
  | _ => AffinePerm.ofInv 5 5 2 (by decide)

/-- Active orthogonality (`KasaiApmActiveOrth 2 F G`) holds by kernel evaluation. -/
theorem activeOrth : KasaiApmActiveOrth 2 F G := by
  decide

/-- The certified `[[64, 34, 4]]` non-abelian Kasai APM-LDPC CSS code (`J = 2, L = 8, P = 8`,
rate `34/64 = 17/32 > 1/2`). -/
def css : CSSCode ((ZMod 4 ⊕ ZMod 4) × ZMod 8) :=
  CSSCode.kasaiApm 2 F G activeOrth

/-- `ApmSmall64` has `64` physical qubits. -/
theorem card_qubits : Fintype.card ((ZMod 4 ⊕ ZMod 4) × ZMod 8) = 64 := by
  rw [card_kasaiApm]

/-- Every `X`-check of `ApmSmall64` has exact Hamming weight `8`. -/
theorem checkWeight_X (i : Fin 2) (x : ZMod 8) :
    hammingNorm ((kasaiApmHX 2 F G).row (i, x)) = 8 :=
  hammingNorm_row_kasaiApmHX 2 F G i x

/-- Every `Z`-check of `ApmSmall64` has exact Hamming weight `8`. -/
theorem checkWeight_Z (k : Fin 2) (x : ZMod 8) :
    hammingNorm ((kasaiApmHZ 2 F G).row (k, x)) = 8 :=
  hammingNorm_row_kasaiApmHZ 2 F G k x

/-- Every physical qubit of `ApmSmall64` participates in `4` checks (`2` `X` and `2` `Z`). -/
theorem qubitCheckDegree (q : (ZMod 4 ⊕ ZMod 4) × ZMod 8) :
    hammingNorm ((kasaiApmHX 2 F G).col q) + hammingNorm ((kasaiApmHZ 2 F G).col q) = 4 :=
  qubitCheckDegree_kasaiApm 2 F G q

/-- `ApmSmall64` uses genuinely non-commuting affine permutations (`F 0` and `G 2`). -/
theorem nonAbelian : ¬ Commute (F 0) (G 2) := by
  rw [AffinePerm.commute_iff]
  decide

/-- The `4 × 8` parent block-circulant matrices of `ApmSmall64` fail CSS orthogonality, while the
`2 × 8` active check matrices satisfy `HX * HZᵀ = 0` (Kasai's active-vs-latent separation). -/
theorem parent_not_orthogonal : kasaiApmHX 4 F G * (kasaiApmHZ 4 F G)ᵀ ≠ 0 := by
  refine kasaiApmHX_mul_transpose_ne_zero_of_unique_noncommute F G 0 2 0 ?_ ?_
  · rw [AffinePerm.commute_iff]; decide
  · intro u hu
    rw [AffinePerm.commute_iff]
    revert u hu; decide

private def blockCols : List (ZMod 4 ⊕ ZMod 4) :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]

private def sel15 : Fin 15 → Fin 2 × ZMod 8 :=
  fun t => (⟨t.val / 8, by omega⟩, ((t.val % 8 : ℕ) : ZMod 8))

private def flatIdx (q : (ZMod 4 ⊕ ZMod 4) × ZMod 8) : ℕ :=
  match q.1 with
  | Sum.inl j => j.val * 8 + q.2.val
  | Sum.inr j => (4 + j.val) * 8 + q.2.val

private def rMaskX (q : (ZMod 4 ⊕ ZMod 4) × ZMod 8) : ℕ :=
  match flatIdx q with
  | 0 => 0x1
  | 1 => 0x20
  | 2 => 0x1000
  | 3 => 0x200
  | 4 => 0x2699
  | 5 => 0x800
  | 6 => 0x779d
  | 7 => 0x8
  | 8 => 0x769d
  | 9 => 0x2008
  | 10 => 0x2689
  | 11 => 0x802
  | 16 => 0x2288
  | 17 => 0x77dd
  | 32 => 0x6699
  | _ => 0

private def rMaskZ (q : (ZMod 4 ⊕ ZMod 4) × ZMod 8) : ℕ :=
  match flatIdx q with
  | 0 => 0x40
  | 1 => 0x8
  | 2 => 0x6667
  | 3 => 0x20
  | 4 => 0x2622
  | 5 => 0x888
  | 6 => 0x1000
  | 7 => 0x200
  | 8 => 0x2626
  | 9 => 0x808
  | 10 => 0x6767
  | 11 => 0x2020
  | 16 => 0x2222
  | 17 => 0x7777
  | 32 => 0x6666
  | _ => 0

/-- Exact rank of `kasaiApmHX 2 F G` is `15`. -/
theorem rank_HX : (kasaiApmHX 2 F G).rank = 15 := by
  have hle : (kasaiApmHX 2 F G).rank + 1 ≤ 16 := rank_allApm_add_le (kasaiApmBlockHX 2 F G)
  have hge : 15 ≤ (kasaiApmHX 2 F G).rank :=
    rank_allApm_ge_of_bitmask_rightInv (kasaiApmBlockHX 2 F G) blockCols (by decide)
      (by intro j; revert j; decide) sel15 rMaskX (by decide)
  omega

/-- Exact rank of `kasaiApmHZ 2 F G` is `15`. -/
theorem rank_HZ : (kasaiApmHZ 2 F G).rank = 15 := by
  have hle : (kasaiApmHZ 2 F G).rank + 1 ≤ 16 := rank_allApm_add_le (kasaiApmBlockHZ 2 F G)
  have hge : 15 ≤ (kasaiApmHZ 2 F G).rank :=
    rank_allApm_ge_of_bitmask_rightInv (kasaiApmBlockHZ 2 F G) blockCols (by decide)
      (by intro j; revert j; decide) sel15 rMaskZ (by decide)
  omega

/-- `ApmSmall64` encodes exactly `34` logical qubits (rate `34/64 = 17/32 > 1/2`). -/
theorem numLogical : css.toStabCode.numLogical = 34 := by
  have hnum := CSSCode.numLogical_ofCheck_add (kasaiApmHX 2 F G) (kasaiApmHZ 2 F G)
    (kasaiApmHX_mul_kasaiApmHZ_transpose F G activeOrth)
  change css.toStabCode.numLogical + (kasaiApmHX 2 F G).rank + (kasaiApmHZ 2 F G).rank =
    Fintype.card ((ZMod 4 ⊕ ZMod 4) × ZMod 8) at hnum
  rw [card_qubits, rank_HX, rank_HZ] at hnum
  omega

/-- Classical minimum distance of `ker (kasaiApmHZ 2 F G)` is at least `4`. -/
theorem four_le_minDist_dual_C_Z :
    (4 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_Z.dual : Set ((ZMod 4 ⊕ ZMod 4) × ZMod 8 → F2)) := by
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator]
  exact four_le_minDist_ofCheck_allApm (by omega : 0 < 2) (kasaiApmBlockHZ 2 F G) (by decide)

/-- Classical minimum distance of `ker (kasaiApmHX 2 F G)` is at least `4`. -/
theorem four_le_minDist_dual_C_X :
    (4 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_X.dual : Set ((ZMod 4 ⊕ ZMod 4) × ZMod 8 → F2)) := by
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator]
  exact four_le_minDist_ofCheck_allApm (by omega : 0 < 2) (kasaiApmBlockHX 2 F G) (by decide)

/-- Weight-4 `X`-logical representative of `ApmSmall64`. -/
def logicalX : (ZMod 4 ⊕ ZMod 4) × ZMod 8 → F2 :=
  finsetIndicator {(Sum.inl 0, 0), (Sum.inl 0, 1), (Sum.inr 2, 1), (Sum.inr 3, 1)}

/-- Weight-4 `Z`-logical partner anticommuting with `logicalX`. -/
def anticommZ : (ZMod 4 ⊕ ZMod 4) × ZMod 8 → F2 :=
  finsetIndicator {(Sum.inl 0, 0), (Sum.inl 0, 4), (Sum.inl 1, 2), (Sum.inl 1, 6)}

/-- Weight-4 `Z`-logical representative of `ApmSmall64`. -/
def logicalZ : (ZMod 4 ⊕ ZMod 4) × ZMod 8 → F2 :=
  finsetIndicator {(Sum.inl 0, 0), (Sum.inl 0, 1), (Sum.inr 2, 0), (Sum.inr 2, 1)}

/-- Weight-4 `X`-logical partner anticommuting with `logicalZ`. -/
def anticommX : (ZMod 4 ⊕ ZMod 4) × ZMod 8 → F2 :=
  finsetIndicator {(Sum.inl 0, 0), (Sum.inl 0, 4), (Sum.inl 1, 0), (Sum.inl 1, 4)}

private theorem allApm_mulVec_apply {J P : ℕ} [NeZero P] {κ : Type*} [Fintype κ]
    (A : Fin J → κ → AffinePerm P) (v : κ × ZMod P → F2) (i : Fin J) (x : ZMod P) :
    (blockMatrix (fun i' j => (A i' j).toMatrix) *ᵥ v) (i, x) =
      ∑ j : κ, v (j, (A i j).eval x) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockMatrix_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact AffinePerm.toMatrix_mulVec_apply (A i j) (fun y => v (j, y)) x

private theorem logicalX_mem_ker_HZ : kasaiApmHZ 2 F G *ᵥ logicalX = 0 := by
  have hcheck : ∀ (k : Fin 2) (x : ZMod 8),
      (∑ j : ZMod 4 ⊕ ZMod 4, logicalX (j, (kasaiApmBlockHZ 2 F G k j).eval x)) = 0 := by
    decide
  funext ⟨k, x⟩
  rw [kasaiApmHZ, allApm_mulVec_apply]
  exact hcheck k x

private theorem anticommZ_mem_ker_HX : kasaiApmHX 2 F G *ᵥ anticommZ = 0 := by
  have hcheck : ∀ (i : Fin 2) (x : ZMod 8),
      (∑ j : ZMod 4 ⊕ ZMod 4, anticommZ (j, (kasaiApmBlockHX 2 F G i j).eval x)) = 0 := by
    decide
  funext ⟨i, x⟩
  rw [kasaiApmHX, allApm_mulVec_apply]
  exact hcheck i x

private theorem logicalZ_mem_ker_HX : kasaiApmHX 2 F G *ᵥ logicalZ = 0 := by
  have hcheck : ∀ (i : Fin 2) (x : ZMod 8),
      (∑ j : ZMod 4 ⊕ ZMod 4, logicalZ (j, (kasaiApmBlockHX 2 F G i j).eval x)) = 0 := by
    decide
  funext ⟨i, x⟩
  rw [kasaiApmHX, allApm_mulVec_apply]
  exact hcheck i x

private theorem anticommX_mem_ker_HZ : kasaiApmHZ 2 F G *ᵥ anticommX = 0 := by
  have hcheck : ∀ (k : Fin 2) (x : ZMod 8),
      (∑ j : ZMod 4 ⊕ ZMod 4, anticommX (j, (kasaiApmBlockHZ 2 F G k j).eval x)) = 0 := by
    decide
  funext ⟨k, x⟩
  rw [kasaiApmHZ, allApm_mulVec_apply]
  exact hcheck k x

/-- The `X`-distance of `ApmSmall64` is exactly `4`. -/
theorem xDistance : css.xDistance = 4 := by
  refine le_antisymm ?_ (four_le_minDist_dual_C_Z.trans css.minDist_dual_le_xDistance)
  have hle := CSSCode.xDistance_le_of_anticomm (kasaiApmHX_mul_kasaiApmHZ_transpose F G activeOrth)
    logicalX_mem_ker_HZ anticommZ_mem_ker_HX (by decide)
  have hwt : hammingNorm logicalX = 4 := by
    rw [logicalX, hammingNorm_finsetIndicator]
    decide
  rw [hwt] at hle
  exact hle

/-- The `Z`-distance of `ApmSmall64` is exactly `4`. -/
theorem zDistance : css.zDistance = 4 := by
  refine le_antisymm ?_ (four_le_minDist_dual_C_X.trans css.minDist_dual_le_zDistance)
  have hle := CSSCode.zDistance_le_of_anticomm (kasaiApmHX_mul_kasaiApmHZ_transpose F G activeOrth)
    anticommX_mem_ker_HZ logicalZ_mem_ker_HX (by decide)
  have hwt : hammingNorm logicalZ = 4 := by
    rw [logicalZ, hammingNorm_finsetIndicator]
    decide
  rw [hwt] at hle
  exact hle

/-- The stabilizer distance of `ApmSmall64` is exactly `4`, certifying `[[64, 34, 4]]`. -/
theorem distance : css.toStabCode.distance = 4 := by
  rw [CSSCode.distance_toStabCode, xDistance, zDistance, min_self]

end ApmSmall64

/-! ### Certified instance 2: `J = 3, L = 12, P = 96, n = 1152` Kasai/Zhao APM-LDPC code -/

namespace ApmZhao1152

/-- Left-half affine permutations `F : ZMod 6 → AffinePerm 96` (`a_u = 1 + 6 * b_u + 48 * δ_{u,0}`)
giving a genuine non-abelian `(J = 3, L = 12, P = 96, n = 1152)` Kasai/Zhao APM-LDPC code. -/
def F : ZMod 6 → AffinePerm 96 := fun u =>
  match u.val with
  | 0 => AffinePerm.ofInv 55 7 1 (by decide)
  | 1 => AffinePerm.ofInv 19 91 3 (by decide)
  | 2 => AffinePerm.ofInv 43 67 7 (by decide)
  | 3 => AffinePerm.ofInv 79 79 13 (by decide)
  | 4 => AffinePerm.ofInv 19 91 19 (by decide)
  | _ => AffinePerm.ofInv 79 79 29 (by decide)

/-- Right-half affine permutations `G : ZMod 6 → AffinePerm 96` (`c_v = 1 + 6 * d_v`, with
`d_3 = 5` odd and all `d_v` for `v ≠ 3` even, breaking commutation solely at `(F 0, G 3)`). -/
def G : ZMod 6 → AffinePerm 96 := fun u =>
  match u.val with
  | 0 => AffinePerm.ofInv 13 37 2 (by decide)
  | 1 => AffinePerm.ofInv 37 13 6 (by decide)
  | 2 => AffinePerm.ofInv 85 61 14 (by decide)
  | 3 => AffinePerm.ofInv 31 31 5 (by decide)
  | 4 => AffinePerm.ofInv 37 13 22 (by decide)
  | _ => AffinePerm.ofInv 13 37 34 (by decide)

/-- Instantaneous algebraic certification of Kasai's active-orthogonality condition (`30` equations
in `ZMod 96` — no `1152 × 1152` binary matrix multiplication needed). -/
theorem activeOrth : KasaiApmActiveOrth 3 F G := by
  decide

/-- Kernel-certified CSS orthogonality `HX * HZᵀ = 0` for the `n = 1152` APM-LDPC code. -/
theorem hx_mul_hz_transpose : kasaiApmHX 3 F G * (kasaiApmHZ 3 F G)ᵀ = 0 :=
  kasaiApmHX_mul_kasaiApmHZ_transpose F G activeOrth

/-- The `(J = 3, L = 12, P = 96, n = 1152)` high-rate neutral-atom Kasai/Zhao APM-LDPC CSS code
(matching the `J = 3, L = 12, n = 1152` geometry of Zhao et al., arXiv:2604.16209v2, Table 1).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/kasai_1152> -/
def css : CSSCode ((ZMod 6 ⊕ ZMod 6) × ZMod 96) :=
  CSSCode.kasaiApm 3 F G activeOrth

/-- `ApmZhao1152` has exactly `1152` physical qubits (`12` blocks of size `96`). -/
theorem card_qubits : Fintype.card ((ZMod 6 ⊕ ZMod 6) × ZMod 96) = 1152 := by
  rw [card_kasaiApm]

/-- Every `X`-check of `ApmZhao1152` has exact Hamming weight `12`. -/
theorem checkWeight_X (i : Fin 3) (x : ZMod 96) :
    hammingNorm ((kasaiApmHX 3 F G).row (i, x)) = 12 :=
  hammingNorm_row_kasaiApmHX 3 F G i x

/-- Every `Z`-check of `ApmZhao1152` has exact Hamming weight `12`. -/
theorem checkWeight_Z (k : Fin 3) (x : ZMod 96) :
    hammingNorm ((kasaiApmHZ 3 F G).row (k, x)) = 12 :=
  hammingNorm_row_kasaiApmHZ 3 F G k x

/-- Every physical qubit of `ApmZhao1152` participates in `6` checks (`3` `X` and `3` `Z`). -/
theorem qubitCheckDegree (q : (ZMod 6 ⊕ ZMod 6) × ZMod 96) :
    hammingNorm ((kasaiApmHX 3 F G).col q) + hammingNorm ((kasaiApmHZ 3 F G).col q) = 6 :=
  qubitCheckDegree_kasaiApm 3 F G q

/-- `ApmZhao1152` encodes at least `580` logical qubits (rate `≥ 580/1152 > 1/2`, matching the
`[[1152, 580, ≤12]]` parameter family of Zhao et al., arXiv:2604.16209v2). -/
theorem numLogical_ge : 580 ≤ css.toStabCode.numLogical := by
  have h := CSSCode.numLogical_kasaiApm_ge F G activeOrth
  change 2 * 6 * 96 + 2 * (3 - 1) ≤ css.toStabCode.numLogical + 2 * 3 * 96 at h
  omega

/-- Classical minimum distance of `ker (kasaiApmHZ 3 F G)` is at least `4`, certified via the
`O(12^2)` `gcd` non-coincidence test without enumerating the `1152` qubits. -/
theorem four_le_minDist_dual_C_Z :
    (4 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_Z.dual : Set ((ZMod 6 ⊕ ZMod 6) × ZMod 96 → F2)) := by
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator]
  exact four_le_minDist_ofCheck_allApm_of_gcd (by omega : 0 < 3)
    (kasaiApmBlockHZ 3 F G) (by decide)

/-- Classical minimum distance of `ker (kasaiApmHX 3 F G)` is at least `4`, certified via the
`O(12^2)` `gcd` non-coincidence test without enumerating the `1152` qubits. -/
theorem four_le_minDist_dual_C_X :
    (4 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_X.dual : Set ((ZMod 6 ⊕ ZMod 6) × ZMod 96 → F2)) := by
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator]
  exact four_le_minDist_ofCheck_allApm_of_gcd (by omega : 0 < 3)
    (kasaiApmBlockHX 3 F G) (by decide)

/-- The quantum stabilizer distance of `ApmZhao1152` is at least `4` (single-error-correcting and
error-detecting up to weight `3`). -/
theorem four_le_distance : (4 : ℕ∞) ≤ css.toStabCode.distance :=
  (le_min four_le_minDist_dual_C_Z four_le_minDist_dual_C_X).trans css.min_minDist_le_distance

/-- `ApmZhao1152` is genuinely non-abelian: `F 0` and `G 3` do not commute in `AGL(1, ZMod 96)`. -/
theorem nonAbelian : ¬ Commute (F 0) (G 3) := by
  rw [AffinePerm.commute_iff]
  decide

/-- The `6 × 12` parent block-circulant matrices of `ApmZhao1152` fail CSS orthogonality while
the `3 × 12` active matrices satisfy `HX * HZᵀ = 0` (breaking Kasai's orthogonality barrier). -/
theorem parent_not_orthogonal : kasaiApmHX 6 F G * (kasaiApmHZ 6 F G)ᵀ ≠ 0 := by
  refine kasaiApmHX_mul_transpose_ne_zero_of_unique_noncommute F G 0 3 0 ?_ ?_
  · rw [AffinePerm.commute_iff]; decide
  · intro u hu
    rw [AffinePerm.commute_iff]
    revert u hu; decide

end ApmZhao1152
