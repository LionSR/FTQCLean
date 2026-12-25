/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Hamiltonian biased noise at a single location

Aliferis and Preskill (arXiv:0710.1301) prove a threshold for *local stochastic biased noise*, in
which "dephasing faults" have Kraus operators diagonal in the computational basis, and remark
(p. 4) that "a more realistic Hamiltonian biased noise model could also be analyzed". This file
derives, from a Hamiltonian model, the form of the faulty part of a single location that such an
analysis uses.

* **Locations with a diagonal ideal Hamiltonian** (waits, `CZ`, `Z` rotations). The computer and
  bath evolve under `H = H_blk + H_O`, where `H_blk` is block diagonal in the computational basis
  of the location (the ideal Hamiltonian, the diagonal part of the coupling `H_D`, and the bath
  Hamiltonian `1 ⊗ H_B`; any bath operators) and `H_O` is the rest. Then the evolution
  `exp(-i T H)` is `U_blk + O` with `U_blk = exp(-i T H_blk)` block diagonal
  (`isBlockDiag_exp`) and `‖O‖ ≤ T ‖H_O‖` (`norm_exp_sub_exp_le`, a Duhamel bound). The block
  diagonal operators on the qubits of the location tensored with the bath are the span of the
  `Z`-strings tensored with the bath operators: dephasing faults in the sense of Aliferis–Preskill,
  now coherent and with a shared bath.
* **Preparation of `|+⟩` and measurement of `X`.** Every operator `M` on a qubit and a bath acts on
  `|+⟩ ⊗ h` as `(1 ⊗ A + Z ⊗ B) (|+⟩ ⊗ h)` for some bath operators `A`, `B`
  (`exists_mul_plusProj`), and likewise before the projection on `|+⟩` (`exists_plusProj_mul`):
  faults at these locations are automatically of dephasing type, with no assumption on the noise.

So of the gates of Aliferis–Preskill (`CPHASE`, `P|+⟩`, `M_X`) every location has faults of the
dephasing form up to an off-diagonal part bounded by the off-diagonal coupling, which is the
input of a coherent version of their threshold. A `CNOT` location cannot have this property
(`FTQCLean.FT.Assumptions.BiasPreservingNoGo`).

## Main statements

* `BiasedHam.norm_exp_sub_exp_le`: in a C⋆-algebra, for self-adjoint `H`, `K` and `T ≥ 0`,
  `‖exp(-i T (H + K)) - exp(-i T H)‖ ≤ T ‖K‖`.
* `BiasedHam.isBlockDiag_exp`: the exponential of a block-diagonal matrix is block diagonal.
* `BiasedHam.exists_mul_plusProj`, `BiasedHam.exists_plusProj_mul`: faults at `|+⟩` preparations
  and `X` measurements are of dephasing type.

## Not proved here

The threshold itself: a two-type fault-path expansion (Claim 15.8 with dephasing and other faults)
and the coherent tower over the phase code (see `docs/research/biased-hamiltonian-plan.md`).
-/

open NormedSpace

namespace BiasedHam

section Duhamel

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
  [CStarRing 𝔸] [StarModule ℂ 𝔸] [ContinuousStar 𝔸] [Nontrivial 𝔸] [NormedAlgebra ℚ 𝔸]

theorem norm_exp_skew {A : 𝔸} (hA : A ∈ skewAdjoint 𝔸) (s : ℝ) : ‖exp (s • A)‖ = 1 :=
  CStarRing.norm_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.smul_mem s hA))

/-- **Duhamel bound for skew-adjoint generators.** -/
theorem norm_exp_sub_exp_le_skew {A B : 𝔸} (hA : A ∈ skewAdjoint 𝔸) (hB : B ∈ skewAdjoint 𝔸)
    {T : ℝ} (hT : 0 ≤ T) : ‖exp (T • (A + B)) - exp (T • A)‖ ≤ T * ‖B‖ := by
  have hAB : A + B ∈ skewAdjoint 𝔸 := add_mem hA hB
  have hnA : -A ∈ skewAdjoint 𝔸 := neg_mem hA
  set g : ℝ → 𝔸 := fun s => exp (s • (A + B)) * exp (s • -A) with hg
  have hderiv : ∀ s : ℝ, HasDerivAt g (exp (s • (A + B)) * B * exp (s • -A)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (A + B) s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) s
    have := h1.mul h2
    convert this using 1
    rw [mul_assoc, mul_assoc, ← mul_add]
    congr 1
    noncomm_ring
  have hbound : ∀ s : ℝ, ‖exp (s • (A + B)) * B * exp (s • -A)‖ ≤ ‖B‖ := by
    intro s
    calc ‖exp (s • (A + B)) * B * exp (s • -A)‖
        ≤ ‖exp (s • (A + B))‖ * ‖B‖ * ‖exp (s • -A)‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖B‖ := by rw [norm_exp_skew hAB, norm_exp_skew hnA, one_mul, mul_one]
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := T)
    (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ => hbound s) T ⟨hT, le_rfl⟩
  have hg0 : g 0 = 1 := by simp [hg]
  rw [hg0, sub_zero] at hmv
  have hinv : exp (T • -A) * exp (T • A) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (Commute.refl (T • A)).neg_left, neg_add_cancel, exp_zero]
  calc ‖exp (T • (A + B)) - exp (T • A)‖ = ‖(g T - 1) * exp (T • A)‖ := by
        rw [sub_mul, hg, mul_assoc, hinv, mul_one, one_mul]
    _ ≤ ‖g T - 1‖ * ‖exp (T • A)‖ := norm_mul_le _ _
    _ ≤ T * ‖B‖ := by rw [norm_exp_skew hA, mul_one]; linarith

/-- **Duhamel bound** (for a Hamiltonian `H` perturbed by `K`): in a C⋆-algebra, for self-adjoint
`H`, `K` and `T ≥ 0`, the evolutions `exp(-i T (H + K))` and `exp(-i T H)` differ by at most
`T ‖K‖`. -/
theorem norm_exp_sub_exp_le {H K : 𝔸} (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) {T : ℝ}
    (hT : 0 ≤ T) :
    ‖exp (T • ((-Complex.I) • (H + K))) - exp (T • ((-Complex.I) • H))‖ ≤ T * ‖K‖ := by
  have hsk : ∀ {X : 𝔸}, IsSelfAdjoint X → (-Complex.I) • X ∈ skewAdjoint 𝔸 := fun hX =>
    hX.smul_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (by simp))
  have := norm_exp_sub_exp_le_skew (hsk hH) (hsk hK) hT
  rw [smul_add]
  refine this.trans_eq ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]

end Duhamel

section MatrixDuhamel

open scoped Matrix.Norms.L2Operator

/-- **Duhamel bound for Hamiltonians on a finite-dimensional space**, in the operator norm: for
Hermitian matrices `H`, `K` and `T ≥ 0`, `‖exp(-i T (H + K)) - exp(-i T H)‖ ≤ T ‖K‖`. -/
theorem norm_matrix_exp_sub_exp_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H K : Matrix ι ι ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) {T : ℝ} (hT : 0 ≤ T) :
    ‖exp (T • ((-Complex.I) • (H + K))) - exp (T • ((-Complex.I) • H))‖ ≤ T * ‖K‖ := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  exact norm_exp_sub_exp_le hH hK hT

end MatrixDuhamel

section Block

open Matrix

variable {β ι : Type*}

/-- A matrix on (bath) `⊗` (qubits of a location) is *block diagonal* when it does not change the
computational basis state of the qubits: it is a sum of `Z`-strings tensored with bath operators.
-/
def IsBlockDiag (M : Matrix (β × ι) (β × ι) ℂ) : Prop :=
  ∀ b i b' i', i ≠ i' → M (b, i) (b', i') = 0

/-- The blocks of a matrix. -/
def blocks (M : Matrix (β × ι) (β × ι) ℂ) (i : ι) : Matrix β β ℂ := fun b b' => M (b, i) (b', i)

theorem eq_blockDiagonal [DecidableEq ι] {M : Matrix (β × ι) (β × ι) ℂ} (h : IsBlockDiag M) :
    M = blockDiagonal (blocks M) := by
  ext ⟨b, i⟩ ⟨b', i'⟩
  by_cases hi : i = i'
  · subst hi; simp [blocks]
  · rw [h b i b' i' hi, blockDiagonal_apply_ne _ _ _ hi]

theorem isBlockDiag_blockDiagonal [DecidableEq ι] (v : ι → Matrix β β ℂ) :
    IsBlockDiag (blockDiagonal v) :=
  fun _ _ _ _ hi => blockDiagonal_apply_ne _ _ _ hi

/-- **The evolution under a block-diagonal Hamiltonian is block diagonal.** -/
theorem isBlockDiag_exp [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {M : Matrix (β × ι) (β × ι) ℂ} (h : IsBlockDiag M) :
    IsBlockDiag (exp M) := by
  rw [eq_blockDiagonal h, exp_blockDiagonal]
  exact isBlockDiag_blockDiagonal _

/-- The sign of `Z` on a basis state of a qubit. -/
def zsgn (i : Bool) : ℂ := if i then -1 else 1

/-- The projector `|+⟩⟨+| ⊗ 1` on (bath) `⊗` (qubit). -/
noncomputable def plusProj [DecidableEq β] : Matrix (β × Bool) (β × Bool) ℂ :=
  fun x y => if x.1 = y.1 then 1 / 2 else 0

/-- The dephasing-type operator `1 ⊗ A + Z ⊗ B`. -/
def dephOp [DecidableEq β] (A B : Matrix β β ℂ) : Matrix (β × Bool) (β × Bool) ℂ :=
  blockDiagonal fun i => A + zsgn i • B

theorem dephOp_isBlockDiag [DecidableEq β] (A B : Matrix β β ℂ) : IsBlockDiag (dephOp A B) :=
  isBlockDiag_blockDiagonal _

theorem exists_comb (C : Bool → Matrix β β ℂ) : ∃ A B : Matrix β β ℂ, ∀ i, A + zsgn i • B = C i :=
  ⟨(1 / 2 : ℂ) • (C false + C true), (1 / 2 : ℂ) • (C false - C true), fun i => by
    ext b b'
    cases i <;> simp [zsgn] <;> ring⟩

/-- **Faults at a preparation of `|+⟩` are of dephasing type.** Every operator `M` on a qubit and
a bath acts on `|+⟩ ⊗ h` as `(1 ⊗ A + Z ⊗ B) (|+⟩ ⊗ h)` for some bath operators `A`, `B`. -/
theorem exists_mul_plusProj [Fintype β] [DecidableEq β] (M : Matrix (β × Bool) (β × Bool) ℂ) :
    ∃ A B, M * plusProj (β := β) = dephOp A B * plusProj := by
  obtain ⟨A, B, hAB⟩ := exists_comb fun i0 b0 b' => ∑ i, M (b0, i0) (b', i)
  refine ⟨A, B, ?_⟩
  ext ⟨b0, i0⟩ ⟨b', i'⟩
  have := congrFun (congrFun (hAB i0) b0) b'
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool] at this
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, plusProj, dephOp, blockDiagonal_apply]
  simpa [← Finset.sum_mul] using this.symm

/-- **Faults at a measurement of `X` are of dephasing type.** For every operator `M` on a qubit
and a bath, `(⟨+| ⊗ 1) M = (⟨+| ⊗ 1) (1 ⊗ A + Z ⊗ B)` for some bath operators `A`, `B`. -/
theorem exists_plusProj_mul [Fintype β] [DecidableEq β] (M : Matrix (β × Bool) (β × Bool) ℂ) :
    ∃ A B, plusProj (β := β) * M = plusProj * dephOp A B := by
  obtain ⟨A, B, hAB⟩ := exists_comb fun i0 b b0 => ∑ i, M (b, i) (b0, i0)
  refine ⟨A, B, ?_⟩
  ext ⟨b', i'⟩ ⟨b0, i0⟩
  have := congrFun (congrFun (hAB i0) b') b0
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool] at this
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, plusProj, dephOp, blockDiagonal_apply]
  simpa [← Finset.mul_sum] using this.symm

end Block

end BiasedHam
