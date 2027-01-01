/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle

/-!
# Tricycle codes

Menon et al., *Magic tricycles*, arXiv:2508.10714v2, Def. *Tricycle codes* and
eq. `eq::parity_check_mats`: for pairwise commuting binary matrices `A, B, C`, the three-block
CSS code with

    H_X = [Aᵀ Bᵀ Cᵀ],   H_Z = [[C, 0, A], [0, C, B], [B, A, 0]],

and the metacheck matrix `H_meta = [B A C]` of eq. `eq:metachecks`. For an abelian group `G`
and `a, b, c ∈ 𝔽₂[G]` the matrices are the regular representations `circMatrix a`, etc.

## Main statements

* `Tricycle.hX_mul_hZ_transpose`: `H_X H_Zᵀ = 0` (CSS orthogonality, "modulo two arithmetic
  implies immediately").
* `Tricycle.meta_mul_hZ`: `H_meta H_Z = 0` (the metachecks).
* `CSSCode.tricycle`, `CSSCode.groupTricycle`: the tricycle code of commuting matrices and of
  group-algebra elements of an abelian group.
* `Tricycle.inf_sup_eq_of_proj`, `Tricycle.ker_inf_sup_eq` (the Lemma inside the proof of
  Thm. `thm::dzdx`): `ker T_A ∩ (ker T_B + ker T_C) = (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)`
  for `T_A = A₁ ⊗ 1 ⊗ 1`, `T_B = 1 ⊗ B₁ ⊗ 1`, `T_C = 1 ⊗ 1 ⊗ C₁`.

**Scope restriction (coefficient ring of the distributivity lemma):** the source states the
lemma over `R = 𝔽₂[N]` with `N` the intersection subgroup, and proves it with "the canonical
projection `Π : R^{l} → ker T_A`". Such a projection exists over a field; over `𝔽₂[N]` with
`|N| > 1` the kernel of an `R`-matrix need not be a direct summand, so the printed argument does
not apply as written, and the lemma is false over `𝔽₂[ℤ₂ × ℤ₂]`
(`Tricycle.Counterexample.not_ker_inf_sup_eq`,
`Stabilizer/GroupAlgebra/Tricycle/Distributivity.lean`). The library proves the lemma over any field
(`ker_inf_sup_eq`), which is the case `N = 1`. The distance bound Thm. `thm::dist_lower_bnd`, the
inequality `d_Z ≤ d_X` of Thm. `thm::dzdx`, and the soundness statements are not formalized.
Documented in `docs/paper-gaps/menon25_tricycle_codes_scope.tex`.
-/

open Matrix
open scoped Kronecker

namespace Tricycle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The blocks of `H_X = [Aᵀ Bᵀ Cᵀ]` (arXiv:2508.10714, eq. `eq::parity_check_mats`). -/
def xBlock (A B C : Matrix ι ι F2) : Fin 3 → Matrix ι ι F2 := ![Aᵀ, Bᵀ, Cᵀ]

/-- The blocks of `H_Z = [[C, 0, A], [0, C, B], [B, A, 0]]`
(arXiv:2508.10714, eq. `eq::parity_check_mats`). -/
def zBlock (A B C : Matrix ι ι F2) : Fin 3 → Fin 3 → Matrix ι ι F2 :=
  ![![C, 0, A], ![0, C, B], ![B, A, 0]]

/-- The blocks of the metacheck matrix `H_meta = [B A C]` (arXiv:2508.10714, eq.
`eq:metachecks`). -/
def metaBlock (A B C : Matrix ι ι F2) : Fin 3 → Matrix ι ι F2 := ![B, A, C]

/-- `H_X` of the tricycle code, on qubits `Fin 3 × ι` (three sectors of `n_G` qubits). -/
def hX (A B C : Matrix ι ι F2) : Matrix ι (Fin 3 × ι) F2 :=
  Matrix.of fun i q => xBlock A B C q.1 i q.2

/-- `H_Z` of the tricycle code: `3 n_G` checks. -/
def hZ (A B C : Matrix ι ι F2) : Matrix (Fin 3 × ι) (Fin 3 × ι) F2 :=
  Matrix.of fun r q => zBlock A B C r.1 q.1 r.2 q.2

/-- The metacheck matrix `H_meta = [B A C]`. -/
def hMeta (A B C : Matrix ι ι F2) : Matrix ι (Fin 3 × ι) F2 :=
  Matrix.of fun i r => metaBlock A B C r.1 i r.2

omit [DecidableEq ι] in
private theorem sum_mul_comm_add {X Y : Matrix ι ι F2} (h : X * Y = Y * X) (i k : ι) :
    (∑ j, X j i * Y k j) + ∑ j, Y j i * X k j = 0 := by
  have h1 : (∑ j, X j i * Y k j) = (Y * X) k i := by
    simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : (∑ j, Y j i * X k j) = (X * Y) k i := by
    simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h1, h2, h, F2.add_self]

omit [DecidableEq ι] in
/-- **CSS orthogonality of tricycle codes** (arXiv:2508.10714, after
eq. `eq::parity_check_mats`): `H_X H_Zᵀ = 0` for pairwise commuting `A, B, C`. -/
theorem hX_mul_hZ_transpose {A B C : Matrix ι ι F2} (hAB : A * B = B * A)
    (hAC : A * C = C * A) (hBC : B * C = C * B) : hX A B C * (hZ A B C)ᵀ = 0 := by
  ext i ⟨r, k⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hX, hZ, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.zero_apply]
  fin_cases r
  · simpa [xBlock, zBlock] using sum_mul_comm_add hAC i k
  · simpa [xBlock, zBlock] using sum_mul_comm_add hBC i k
  · simpa [xBlock, zBlock] using sum_mul_comm_add hAB i k

omit [DecidableEq ι] in
/-- **Metachecks** (arXiv:2508.10714, eq. `eq:metachecks`): `H_meta H_Z = 0`. -/
theorem meta_mul_hZ {A B C : Matrix ι ι F2} (hAB : A * B = B * A)
    (hAC : A * C = C * A) (hBC : B * C = C * B) : hMeta A B C * hZ A B C = 0 := by
  ext i ⟨r, k⟩
  simp only [Matrix.mul_apply, hMeta, hZ, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.zero_apply]
  fin_cases r
  · have h := congrArg (fun M => M i k) hBC
    simp only [Matrix.mul_apply] at h
    simpa [metaBlock, zBlock, h] using F2.add_self (∑ x, C i x * B x k)
  · have h := congrArg (fun M => M i k) hAC
    simp only [Matrix.mul_apply] at h
    simpa [metaBlock, zBlock, h] using F2.add_self (∑ x, C i x * A x k)
  · have h := congrArg (fun M => M i k) hAB
    simp only [Matrix.mul_apply] at h
    simpa [metaBlock, zBlock, h] using F2.add_self (∑ x, B i x * A x k)

/-- The tricycle CSS code of pairwise commuting binary matrices (arXiv:2508.10714,
Def. *Tricycle codes*), on `3 n_G` qubits.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/tricycle> -/
def code (A B C : Matrix ι ι F2) (hAB : A * B = B * A) (hAC : A * C = C * A)
    (hBC : B * C = C * B) : CSSCode (Fin 3 × ι) :=
  CSSCode.ofCheck (hX A B C) (hZ A B C) (hX_mul_hZ_transpose hAB hAC hBC)

/-- The tricycle code of `a, b, c ∈ 𝔽₂[G]` for a finite abelian group `G`
(arXiv:2508.10714, Def. *Tricycle codes*): the matrices are the regular representations
`𝔹(a)_{α,β} = a(α - β)`. -/
def groupCode {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a b c : G → F2) :
    CSSCode (Fin 3 × G) :=
  code (circMatrix a) (circMatrix b) (circMatrix c) (circMatrix_mul_comm a b)
    (circMatrix_mul_comm a c) (circMatrix_mul_comm b c)

/-- A tricycle code over `G` has `N = 3 |G|` physical qubits. -/
theorem card_qubits (G : Type*) [Fintype G] : Fintype.card (Fin 3 × G) = 3 * Fintype.card G := by
  simp

/-! ### The distributivity lemma in the proof of Thm. `thm::dzdx` -/

/-- An abstract form of the Lemma in the proof of Thm. `thm::dzdx` (arXiv:2508.10714): if a
linear map `π` maps everything into `K_A`, fixes `K_A`, and preserves `K_B` and `K_C`, then
`K_A ∩ (K_B + K_C) = (K_A ∩ K_B) + (K_A ∩ K_C)`. -/
theorem inf_sup_eq_of_proj {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (KA KB KC : Submodule R M) (π : M →ₗ[R] M) (hmem : ∀ v, π v ∈ KA)
    (hfix : ∀ v ∈ KA, π v = v) (hB : ∀ v ∈ KB, π v ∈ KB) (hC : ∀ v ∈ KC, π v ∈ KC) :
    KA ⊓ (KB ⊔ KC) = KA ⊓ KB ⊔ KA ⊓ KC := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro v ⟨hA, hBC⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hBC
  rw [← hfix _ hA, map_add]
  exact Submodule.add_mem_sup ⟨hmem y, hB y hy⟩ ⟨hmem z, hC z hz⟩

/-- Every matrix over a field has a generalized inverse: `A Q A = A`. -/
theorem exists_mul_mul_eq_self {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) : ∃ Q : Matrix n m K, A * Q * A = A := by
  classical
  set f := Matrix.mulVecLin A
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let g := s ∘ₗ Submodule.projectionOnto _ _ hq
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, g]
  have hp : Submodule.projectionOnto _ _ hq (f v) = ⟨f v, LinearMap.mem_range_self f v⟩ :=
    Submodule.projectionOnto_apply_left hq ⟨f v, _⟩
  rw [hp]
  have := congrArg Subtype.val (LinearMap.congr_fun hs ⟨f v, LinearMap.mem_range_self f v⟩)
  simpa [f, Matrix.mulVecLin_apply] using this

/-- **The distributivity lemma in the proof of Thm. `thm::dzdx`** (arXiv:2508.10714), over a
field `K`: for `T_A = A₁ ⊗ 1 ⊗ 1`, `T_B = 1 ⊗ B₁ ⊗ 1`, `T_C = 1 ⊗ 1 ⊗ C₁`,
`ker T_A ∩ (ker T_B + ker T_C) = (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)`. The proof is the
source's: `π = P ⊗ 1 ⊗ 1` with `P` a projection onto `ker A₁` commutes with `T_B` and `T_C`.

**Scope restriction (coefficient ring):** the source's ring is `𝔽₂[N]`; see the module
docstring. -/
theorem ker_inf_sup_eq {K α β γ : Type*} [Field K] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A₁ : Matrix α α K) (B₁ : Matrix β β K) (C₁ : Matrix γ γ K) :
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) K := (A₁ ⊗ₖ (1 : Matrix β β K)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) K := ((1 : Matrix α α K) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) K := ((1 : Matrix α α K) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  intro TA TB TC
  obtain ⟨Q, hQ⟩ := exists_mul_mul_eq_self A₁
  set P : Matrix α α K := 1 - Q * A₁ with hP
  have hAP : A₁ * P = 0 := by rw [hP, Matrix.mul_sub, mul_one, ← Matrix.mul_assoc, hQ, sub_self]
  set Pr : Matrix ((α × β) × γ) ((α × β) × γ) K := (P ⊗ₖ (1 : Matrix β β K)) ⊗ₖ 1 with hPr
  have hTAPr : TA * Pr = 0 := by
    simp only [TA, hPr, ← Matrix.mul_kronecker_mul, hAP, mul_one, Matrix.zero_kronecker]
  have hPrfix : Pr = 1 - ((Q ⊗ₖ (1 : Matrix β β K)) ⊗ₖ (1 : Matrix γ γ K)) * TA := by
    have hsum : Pr + ((Q ⊗ₖ (1 : Matrix β β K)) ⊗ₖ (1 : Matrix γ γ K)) * TA = 1 := by
      simp only [TA, hPr, ← Matrix.mul_kronecker_mul, mul_one, ← Matrix.add_kronecker, hP,
        sub_add_cancel, Matrix.one_kronecker_one]
    rw [← hsum, add_sub_cancel_right]
  have hTB : TB * Pr = Pr * TB := by
    simp only [TB, hPr, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have hTC : TC * Pr = Pr * TC := by
    simp only [TC, hPr, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  refine inf_sup_eq_of_proj _ _ _ Pr.mulVecLin ?_ ?_ ?_ ?_
  · intro v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTAPr,
      Matrix.zero_mulVec]
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    rw [Matrix.mulVecLin_apply, hPrfix, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTB, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTC, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]

end Tricycle
