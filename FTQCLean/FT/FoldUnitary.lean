/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FoldSurface

/-!
# The fold-`S` unitary

For an involution `τ` of the qubits and a bit string `t`, the fold-`S` gate is the diagonal
unitary `FoldTransversal.foldMatrix τ t` with entry `i ^ foldPhase τ t v` at the basis state
`|v⟩`. Since `foldPhase τ t v = ∑ᵢ vᵢ v_{τ i} + 2 t · v (mod 4)`, the factor of a fixed point
`i = τ i` is `i ^ vᵢ` (an `S` gate) or `(-i) ^ vᵢ` (an `S†` gate, when `tᵢ = 1`), and the two
factors `i ^ (vᵢ v_{τ i})` of a pair `i ≠ τ i` together give `(-1) ^ (vᵢ v_{τ i})`, a `CZ`
gate (with an extra `Z` on the qubits of `t`): the gate is `S`/`S†` on the fixed points and `CZ`
across the fold.

* `FoldTransversal.foldMatrix_mul_toMatrix`: its conjugation action on the Pauli group is the
  automorphism `foldS τ t`, for every involution `τ`. The proof is the quadratic refinement
  `foldPhase_add`.
* `FoldTransversal.foldMatrix_mem_unitaryGroup`: it is unitary.
* `FoldTransversal.map_codeSpace_foldMatrix`: on a CSS code with ZX-duality `τ` whose
  `X`-checks have `foldPhase τ t = 0`, it maps the code space onto itself.
* `FoldSurface.map_codeSpace_foldMatrix`, `FoldSurface.foldMatrix_mul_toMatrix_xBar`: on the
  planar surface code of every distance, the fold-`S` unitary preserves the code space and maps
  `X̄` to `Ȳ = i X̄ Z̄`: it is a logical `S` gate.

Source: N. P. Breuckmann and S. Burton, *Fold-transversal Clifford gates for quantum codes*,
Quantum 8, 1372 (2024), arXiv:2202.06647, Section 4; J. E. Moussa, *Transversal Clifford gates on
folded surface codes*, Phys. Rev. A 94, 042316 (2016).
-/

open Matrix

namespace FoldTransversal

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : Equiv.Perm ι}

/-- The fold-`S` unitary: the diagonal matrix with entry `i ^ foldPhase τ t v` at `|v⟩`. -/
noncomputable def foldMatrix (τ : Equiv.Perm ι) (t : ι → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.diagonal fun v => phaseChar (foldPhase τ t v)

omit [DecidableEq ι] in
/-- The bilinear form `(v ∘ τ) · x` of an involution is symmetric. -/
theorem dotProduct_comp_comm (hτ : ∀ i, τ (τ i) = i) (x v : ι → F2) :
    (v ∘ τ) ⬝ᵥ x = (x ∘ τ) ⬝ᵥ v := by
  rw [dotProduct, dotProduct]
  conv_lhs => rw [← Equiv.sum_comp τ]
  simp only [Function.comp_apply, hτ, mul_comm]

/-- **The fold-`S` unitary implements fold-`S`**: conjugation by `foldMatrix τ t` is the
automorphism `foldS τ t` of the Pauli group. -/
theorem foldMatrix_mul_toMatrix (hτ : ∀ i, τ (τ i) = i) (t : ι → F2) (P : Pauli ι) :
    foldMatrix τ t * toMatrix P = toMatrix (foldS τ hτ t P) * foldMatrix τ t := by
  ext u v
  rw [foldMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, GenPauli.toMatrix_apply,
    GenPauli.toMatrix_apply, foldS_apply]
  change _ * (if u = v + P.x then _ else _) = (if u = v + P.x then _ else _) * _
  by_cases h : u = v + P.x
  · subst h
    simp only [ite_true, foldSFun, ← AddChar.map_add_eq_mul]
    congr 1
    rw [foldPhase_add hτ, dotProduct_comp_comm hτ, add_dotProduct, map_add F2.toPhase]
    abel
  · simp only [h, ite_false, mul_zero, zero_mul]

theorem phaseChar_mul_star (a : ZMod 4) : phaseChar a * star (phaseChar a) = 1 := by
  rw [phaseChar_apply, star_pow, Complex.star_def, Complex.conj_I, ← mul_pow,
    show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_pow]

/-- The fold-`S` unitary is unitary. -/
theorem foldMatrix_mem_unitaryGroup (τ : Equiv.Perm ι) (t : ι → F2) :
    foldMatrix τ t ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, foldMatrix, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext v
  exact phaseChar_mul_star _

/-- **Fold-`S` preserves the code space**: on a CSS code with ZX-duality `τ` whose `X`-checks
have `foldPhase τ t = 0`, the fold-`S` unitary maps the code space onto itself. -/
theorem map_codeSpace_foldMatrix (hτ : ∀ i, τ (τ i) = i) {t : ι → F2} {C : CSSCode ι}
    (hd : IsZXDual C τ) (hq : ∀ x ∈ C.C_X, foldPhase τ t x = 0) :
    C.toStabCode.codeSpace.map (foldMatrix τ t).mulVecLin = C.toStabCode.codeSpace := by
  conv_lhs => rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq (foldMatrix_mem_unitaryGroup τ t) (foldS τ hτ t)
    (foldMatrix_mul_toMatrix hτ t)]
  change (C.toStabCode.mapAut (foldS τ hτ t)).codeSpace = _
  rw [mapAut_foldS hτ hd hq]

end FoldTransversal

namespace FoldSurface

open FoldTransversal Pauli

variable {m : ℕ}

/-- **Fold-`S` on the planar surface code of every size, as a unitary**: `S` and `S†`
alternating along the diagonal and `CZ` across it map the code space onto itself. -/
theorem map_codeSpace_foldMatrix (m : ℕ) :
    (code m).toStabCode.codeSpace.map (foldMatrix (tau m) (tS m)).mulVecLin =
      (code m).toStabCode.codeSpace :=
  FoldTransversal.map_codeSpace_foldMatrix tau_tau (isZXDual m) foldPhase_eq_zero

/-- **The fold-`S` unitary is the logical `S`**: it conjugates `X̄` to `Ȳ = i X̄ Z̄` and fixes
`Z̄`. -/
theorem foldMatrix_mul_toMatrix_xBar (hm : 0 < m) :
    foldMatrix (tau m) (tS m) * toMatrix (ofX (xBar m)) =
      toMatrix ⟨xBar m, zBar m, 1⟩ * foldMatrix (tau m) (tS m) := by
  rw [foldMatrix_mul_toMatrix tau_tau, foldS_xBar hm]

theorem foldMatrix_mul_toMatrix_zBar :
    foldMatrix (tau m) (tS m) * toMatrix (ofZ (zBar m)) =
      toMatrix (ofZ (zBar m)) * foldMatrix (tau m) (tS m) := by
  rw [foldMatrix_mul_toMatrix tau_tau, foldS_zBar]

end FoldSurface
