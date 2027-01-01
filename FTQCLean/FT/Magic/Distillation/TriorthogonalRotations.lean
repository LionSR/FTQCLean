/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Teleportation.LitinskiNormalForm
import FTQCLean.Codes.Quantum.Transversal.Triorthogonal

/-!
# Distillation circuits as π/8 rotations

Litinski translates a distillation protocol based on a code with transversal `T` into a circuit
of `Z`-type π/8 Pauli product rotations on few qubits. Write the code by a binary matrix `M`
with one row per `X`-stabilizer and per logical `X` operator (`m_x + k` rows) and one column
per physical qubit (`n` columns). The encoding circuit maps `|x⟩` on `m_x + k` qubits to `|xM⟩`
on `n` qubits; the transversal π/8 rotation `⊗_j (Z_j)_{π/8}` after it equals the encoding
after the rotations `(Z(M_{·j}))_{π/8}`, one per column `j`, about the `Z`-type Pauli product
whose support is the column. A column that is a unit vector `e_i` on a stabilizer row gives a
single-qubit rotation `(Z_i)_{π/8}`, which turns the initial `|+⟩` of qubit `i` into the magic
state `|m⟩` up to a phase; so with `m_x` such columns the protocol is `n − m_x` rotations on
`m_x + k` qubits whose initial states are `|m⟩` (stabilizer rows) and `|+⟩` (logical rows).
For the 15-to-1 protocol this gives 11 rotations on 5 qubits.

The identity is exact and holds for every binary matrix (`rot_Z_mul_encodeMat`,
`prod_rot_Z_mul_encodeMat`); when the rows are independent the encoding is an isometry
(`conjTranspose_encodeMat_mul_self`), so decoding recovers the rotation circuit.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892v3,
§3.1 (the 15-to-1 protocol as 11 rotations, Fig. 9 and eq. `15to1matrix`) and §3.2 (the
translation for any code with transversal `T`: "a `|+⟩` state for each row and a π/8 rotation
for each column"). The `m_x` absorbed rotations and the count `n − m_x` are stated for a
matrix with unit stabilizer columns (`card_compl_range`), which Litinski obtains by Gaussian
elimination.

## Main definitions

* `TriorthogonalRotations.encodeMat M`: the map `|x⟩ ↦ |xM⟩`.
* `TriorthogonalRotations.m15`: Litinski's matrix `M_{15-to-1}`.

## Main statements

* `rot_Z_mul_encodeMat`: `(Z_j)_θ E = E (Z(M_{·j}))_θ`.
* `prod_rot_Z_mul_encodeMat`: the same for a product of rotations, in particular for the
  transversal π/8 rotation.
* `conjTranspose_encodeMat_mul_self`: `E` is an isometry when `x ↦ xM` is injective.
* `rot_pi_div_eight_mulVec_xKet_zero`: `Z_{π/8}|+⟩ = e^{−iπ/8}|m⟩`.
* `card_compl_range`: `n − m_x` rotations remain.
* `m15_rotation_form`, `m15_unit_columns`, `m15_card_rotations`, `m15_isTriorthogonal`: the
  15-to-1 protocol as 11 rotations on 5 qubits.
-/

open Matrix Pauli PauliRotationCalculus

namespace TriorthogonalRotations

variable {ρ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

/-- The encoding `|x⟩ ↦ |xM⟩` of a binary matrix `M` with rows `ρ` and columns `ι`: the
encoding circuit of CNOT gates from the `|ρ|` rows to the `|ι|` physical qubits. -/
def encodeMat (M : Matrix ρ ι F2) : Matrix (ι → F2) (ρ → F2) ℂ :=
  Matrix.of fun y x ↦ if y = x ᵥ* M then 1 else 0

/-- The matrix of a `Z`-type Pauli product is diagonal with entries `(−1)^{c · s}`. -/
theorem toMatrix_ofZ_apply (c : ρ → F2) (t s : ρ → F2) :
    toMatrix (GenPauli.ofZ c : Pauli ρ) t s = if t = s then (-1 : ℂ) ^ (c ⬝ᵥ s).val else 0 := by
  classical
  rw [toMatrix_apply]
  simp

/-- **A physical rotation after the encoding is a rotation about a column before it**
(Litinski, arXiv:1808.02892v3, §3.1–3.2): `(Z_j)_θ E = E (Z(M_{·j}))_θ`, where `M_{·j}` is the
`j`-th column of `M`. -/
theorem rot_Z_mul_encodeMat (M : Matrix ρ ι F2) (θ : ℝ) (j : ι) :
    rot θ (toMatrix (Z j)) * encodeMat M =
      encodeMat M * rot θ (toMatrix (GenPauli.ofZ (fun i ↦ M i j) : Pauli ρ)) := by
  have hL : rot θ (toMatrix (Z j)) = diagonal fun t : ι → F2 ↦
      (Real.cos θ : ℂ) - Complex.I * Real.sin θ * (-1 : ℂ) ^ (t j).val := by
    ext t s
    simp only [rot, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, toMatrix_Z_apply,
      diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · simp
  have hR : rot θ (toMatrix (GenPauli.ofZ (fun i ↦ M i j) : Pauli ρ)) = diagonal fun s ↦
      (Real.cos θ : ℂ) - Complex.I * Real.sin θ * (-1 : ℂ) ^ ((fun i ↦ M i j) ⬝ᵥ s).val := by
    ext t s
    simp only [rot, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, toMatrix_ofZ_apply,
      diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · simp
  rw [hL, hR]
  ext y x
  rw [diagonal_mul, mul_diagonal]
  simp only [encodeMat, Matrix.of_apply]
  by_cases hy : y = x ᵥ* M
  · subst hy
    have hcol : (x ᵥ* M) j = (fun i ↦ M i j) ⬝ᵥ x := by
      simp only [vecMul, dotProduct, mul_comm]
    simp [hcol]
  · simp [hy]

/-- **The transversal rotation after the encoding** (Litinski, arXiv:1808.02892v3, §3.2): a
product of rotations `(Z_j)_{θ_j}` on the physical qubits after the encoding equals the
encoding after the rotations `(Z(M_{·j}))_{θ_j}` about the columns, in the same order. -/
theorem prod_rot_Z_mul_encodeMat (M : Matrix ρ ι F2) (θ : ι → ℝ) (l : List ι) :
    (l.map fun j ↦ rot (θ j) (toMatrix (Z j))).prod * encodeMat M =
      encodeMat M *
        (l.map fun j ↦ rot (θ j) (toMatrix (GenPauli.ofZ (fun i ↦ M i j) : Pauli ρ))).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Matrix.mul_assoc, ih,
      ← Matrix.mul_assoc, rot_Z_mul_encodeMat, Matrix.mul_assoc]

omit [DecidableEq ρ] in
/-- **The encoding is an isometry** when the rows of `M` are independent, i.e. `x ↦ xM` is
injective. -/
theorem conjTranspose_encodeMat_mul_self {M : Matrix ρ ι F2}
    (hM : Function.Injective fun x : ρ → F2 ↦ x ᵥ* M) :
    (encodeMat M)ᴴ * encodeMat M = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, encodeMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = x'
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : y = x ᵥ* M
    · have h2 : y ≠ x' ᵥ* M := fun h2 ↦ h (hM (h1.symm.trans h2))
      simp [h2]
    · simp [h1]

omit [Fintype ρ] in
/-- A unit column `e_i` gives a single-qubit rotation about `Z_i`. -/
theorem ofZ_single (i : ρ) : (GenPauli.ofZ (Pi.single i 1) : Pauli ρ) = Z i := rfl

/-- **Absorbing a single-qubit π/8 rotation into the initial state** (Litinski,
arXiv:1808.02892v3, §3.1): `Z_{π/8}|+⟩ = e^{−iπ/8}|m⟩`. -/
theorem rot_pi_div_eight_mulVec_xKet_zero :
    rot (Real.pi / 8) Universality.pauliZ *ᵥ PauliProductInjection.xKet 0 =
      Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) • PauliProductInjection.magicKet := by
  ext c
  rw [PauliProductInjection.rot_mulVec_apply, PauliProductInjection.pauliZ_mulVec]
  simp only [PauliProductInjection.xKet, PauliProductInjection.magicKet, ZMod.val_zero,
    zero_mul, pow_zero, mul_one, Pi.smul_apply, smul_eq_mul]
  have hexp : ∀ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) = Real.cos x + Real.sin x * Complex.I :=
    fun x ↦ by rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h8 : Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) =
      Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8) * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_neg, hexp, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h4 : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hinv : Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hz : (Real.cos (Real.pi / 8) : ℂ) + Real.sin (Real.pi / 8) * Complex.I =
      Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) := (hexp _).symm
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, one_mul, h8]
    ring
  · simp only [show (1 : F2).val = 1 from rfl, pow_one, h4]
    linear_combination ((√2 / 2 : ℝ) : ℂ) * hz +
      (-(((√2 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I))) * hinv

/-- **`n − m_x` rotations remain** (Litinski, arXiv:1808.02892v3, §3.2): if the stabilizer rows
`σ` have distinct unit columns `c s`, absorbed into the initial states, the other columns number
`|ι| − |σ|`. -/
theorem card_compl_range {σ : Type} [Fintype σ] {c : σ → ι} (hc : Function.Injective c) :
    (Finset.univ.filter fun j ↦ j ∉ Set.range c).card = Fintype.card ι - Fintype.card σ := by
  classical
  have h : (Finset.univ.filter fun j ↦ j ∉ Set.range c) = (Finset.univ.image c)ᶜ := by
    ext j
    simp
  rw [h, Finset.card_compl, Finset.card_image_of_injective _ hc, Finset.card_univ]

/-! ### The 15-to-1 protocol -/

/-- Litinski's matrix `M_{15-to-1}` (arXiv:1808.02892v3, eq. `15to1matrix`): rows 0–3 are the
four `X`-stabilizers of the `[[15, 1, 3]]` code and row 4 its logical `X`. The columns of rows
0–3 are the fifteen nonzero vectors of `F₂⁴`, so the stabilizer rows span the simplex code of
`QRM15`. -/
def m15 : Matrix (Fin 5) (Fin 15) F2 :=
  !![0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1;
     0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1;
     0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1;
     1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1;
     0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1]

/-- `M_{15-to-1}` is triorthogonal (Bravyi–Haah, Definition 1). -/
theorem m15_isTriorthogonal : Triorthogonal.IsTriorthogonal (fun a ↦ m15 a) := by
  unfold Triorthogonal.IsTriorthogonal
  decide

/-- The rows of `M_{15-to-1}` are independent, so its encoding is an isometry. -/
theorem m15_injective : Function.Injective fun x : Fin 5 → F2 ↦ x ᵥ* m15 := by
  intro x y h
  have key : ∀ x y : Fin 5 → F2, x ᵥ* m15 = y ᵥ* m15 → x = y := by decide
  exact key x y h

/-- The first four columns of `M_{15-to-1}` are the unit vectors of the stabilizer rows `3, 2,
1, 0`; their rotations are absorbed into four magic states. -/
theorem m15_unit_columns (i : Fin 4) :
    (fun a ↦ m15 a (Fin.castLE (by norm_num) i)) = Pi.single (Fin.castSucc (Fin.rev i)) 1 := by
  revert i
  decide

/-- The other eleven columns of `M_{15-to-1}` have weight at least two: eleven genuine
multi-qubit rotations. -/
theorem m15_card_rotations :
    (Finset.univ.filter fun j : Fin 15 ↦ 2 ≤ hammingNorm (fun a ↦ m15 a j)).card = 11 := by
  decide

/-- **The 15-to-1 protocol as π/8 rotations on 5 qubits** (Litinski, arXiv:1808.02892v3, §3.1,
Fig. 9): the transversal π/8 rotation on the fifteen qubits after the encoding of `M_{15-to-1}`
equals the encoding after the fifteen rotations `(Z(M_{·j}))_{π/8}` on five qubits, of which the
first four are the single-qubit rotations `(Z_3)_{π/8}, (Z_2)_{π/8}, (Z_1)_{π/8}, (Z_0)_{π/8}`
(`m15_unit_columns`, absorbed into magic states by `rot_pi_div_eight_mulVec_xKet_zero`) and the
other eleven are multi-qubit (`m15_card_rotations`). -/
theorem m15_rotation_form :
    ((List.finRange 15).map fun j ↦ rot (Real.pi / 8) (toMatrix (Z j))).prod *
        encodeMat m15 =
      encodeMat m15 * ((List.finRange 15).map fun j ↦
        rot (Real.pi / 8) (toMatrix (GenPauli.ofZ (fun a ↦ m15 a j) : Pauli (Fin 5)))).prod :=
  prod_rot_Z_mul_encodeMat m15 (fun _ ↦ Real.pi / 8) _

theorem toMatrix_ofZ_mul_self (c : ρ → F2) :
    toMatrix (GenPauli.ofZ c : Pauli ρ) * toMatrix (GenPauli.ofZ c : Pauli ρ) = 1 := by
  rw [← map_mul, ← GenPauli.ofZ_add, show c + c = 0 by funext i; exact CharTwo.add_self_eq_zero _]
  exact map_one _

end TriorthogonalRotations
