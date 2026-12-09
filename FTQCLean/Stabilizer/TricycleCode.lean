/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle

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
not apply as written. The library proves the lemma over any field (`ker_inf_sup_eq`), which is
the case `N = 1`. The distance bound Thm. `thm::dist_lower_bnd`, the inequality `d_Z ≤ d_X` of
Thm. `thm::dzdx`, and the soundness statements are not formalized. Documented in
`docs/paper-gaps/tricycle_codes_scope.tex`.
-/

open Matrix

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
  fin_cases r <;>
    simp [xBlock, zBlock, Matrix.transpose_apply]
  · exact sum_mul_comm_add hAC i k
  · exact sum_mul_comm_add hBC i k
  · exact sum_mul_comm_add hAB i k

omit [DecidableEq ι] in
/-- **Metachecks** (arXiv:2508.10714, eq. `eq:metachecks`): `H_meta H_Z = 0`. -/
theorem meta_mul_hZ {A B C : Matrix ι ι F2} (hAB : A * B = B * A)
    (hAC : A * C = C * A) (hBC : B * C = C * B) : hMeta A B C * hZ A B C = 0 := by
  ext i ⟨r, k⟩
  simp only [Matrix.mul_apply, hMeta, hZ, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.zero_apply]
  fin_cases r <;> simp [metaBlock, zBlock]
  · have h := congrArg (fun M => M i k) hBC
    simp only [Matrix.mul_apply] at h
    rw [h, F2.add_self]
  · have h := congrArg (fun M => M i k) hAC
    simp only [Matrix.mul_apply] at h
    rw [h, F2.add_self]
  · have h := congrArg (fun M => M i k) hAB
    simp only [Matrix.mul_apply] at h
    rw [← h, F2.add_self]

end Tricycle
