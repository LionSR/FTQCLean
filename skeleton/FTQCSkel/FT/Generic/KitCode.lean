/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitBase

/-!
# Input, readout and locality of the circuit compiled from a kit

The input of the compiled circuit is the encoded input of the circuit with trivial syndromes,
its readout is the readout of the circuit on the decoded blocks, and the instruments of a
circuit over an alphabet act on the blocks of their locations.

## Main statements

* `Kit.syn0_filt`, `Kit.input_eq`, `Kit.read_dec`, `Kit.gateLocal`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2, 14.3, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-- The trivial syndromes pass the `0`-filter of every block. -/
theorem syn0_filt (b : B) :
    BlockCode.place1 b (K.code.filt 0) * K.code.synZeroG B = K.code.synZeroG B := by
  have h : BlockCode.place1 b (K.code.filt 0) = K.code.gFilt {b} fun _ => 0 := by
    rw [BlockCode.place1, BlockCode.gFilt]
    refine congrArg piKron (funext fun b' => ?_)
    by_cases hb : b' = b
    · subst hb
      simp
    · simp [hb]
  rw [h, BlockCode.synZeroG, Matrix.mul_vecMulVec, BlockCode.gFilt_mulVec_single]

omit [DecidableEq W] [Fintype B] [DecidableEq B] in
/-- The pure state of a vector moved by the adjoint of a matrix `M` is the pure state of the
vector conjugated by `M`. -/
theorem vecMulVec_conjTranspose_mulVec {m p : Type} [Fintype m] (U : Matrix m p ℂ)
    (v : m → ℂ) : vecMulVec (Uᴴ *ᵥ v) (star (Uᴴ *ᵥ v)) = Uᴴ * vecMulVec v (star v) * U := by
  rw [Matrix.mul_assoc, vecMulVec_mul, mul_vecMulVec, star_mulVec, conjTranspose_conjTranspose]

/-- The input of the compiled circuit is the encoded input of `C` with trivial syndromes. -/
theorem input_eq :
    (K.compile C).cm.inState =
      (gd K.code (Equiv.refl (B × W)))ᴴ * (C.cm.inState ⊗ₖ K.code.synZeroG B) *
        gd K.code (Equiv.refl (B × W)) := by
  change vecMulVec (K.encIn C.input) (star (K.encIn C.input)) = _
  rw [encIn, vecMulVec_conjTranspose_mulVec]
  refine congrArg (fun X => _ * X * _) ?_
  ext ⟨x, s⟩ ⟨y, s'⟩
  simp only [vecMulVec_apply, kroneckerMap_apply, CMCircuit.inState, BlockCode.synZeroG,
    Pi.star_apply, Pi.single_apply, star_mul', ACircuit.cm, Prog.cm]
  split_ifs <;> simp

omit [DecidableEq W] [Fintype B] [DecidableEq B] in
/-- A diagonal operator whose entries factor through `r` is the combination of the diagonal
projectors on the fibres of `r`. -/
theorem diagonal_comp_eq_sum {Y Z : Type} [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (r : Y → Z) (f : Z → ℂ) :
    diagonal (fun y => f (r y)) =
      ∑ z, f z • diagonal (fun y => if r y = z then (1 : ℂ) else 0) := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases h : y = y' <;> simp [h]

omit [DecidableEq W] [Fintype B] [DecidableEq B] in
/-- A product operator of diagonal operators is diagonal, with the products of the entries. -/
theorem piKron_diagonal {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, DecidableEq (X i)]
    (d : ∀ i, X i → ℂ) :
    piKron (fun i => diagonal (d i)) = diagonal fun x => ∏ i, d i (x i) := by
  ext x y
  rw [piKron_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [diagonal_apply_ne _ hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hne
      push Not at hne
      exact hxy (funext hne)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)

/-- **The projector on a logical basis state, encoded**: conjugated by the \*-decoder of the
blocks, the projector on the logical basis state `l` of all blocks is the projector on the
readouts that every block reads as its logical basis state. -/
theorem gd_conj_single (l : B → Lb) :
    (gd K.code (Equiv.refl (B × W)))ᴴ *
        (diagonal (fun x : B → Lb => if x = l then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B → Rb) (B → Rb) ℂ)) * gd K.code (Equiv.refl (B × W)) =
      diagonal (fun σ : B × W → Lb =>
        if (fun b => K.rdW fun w => σ (b, w)) = l then (1 : ℂ) else 0) := by
  have h1 : diagonal (fun x : B → Lb => if x = l then (1 : ℂ) else 0) ⊗ₖ
      (1 : Matrix (B → Rb) (B → Rb) ℂ) =
      (piKron fun b => diagonal (fun x : Lb => if x = l b then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix Rb Rb ℂ)).submatrix (BlockCode.pairEquiv B Lb Rb).symm
        (BlockCode.pairEquiv B Lb Rb).symm := by
    rw [BlockCode.piKron_kronecker_submatrix, piKron_one, piKron_diagonal]
    refine congrArg (· ⊗ₖ _) (congrArg diagonal (funext fun x => ?_))
    simp [Finset.prod_boole, funext_iff]
  have h2 : ∀ Ψ : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ,
      (gd K.code (Equiv.refl (B × W)))ᴴ * Ψ * gd K.code (Equiv.refl (B × W)) =
        ((K.code.gDec B)ᴴ * Ψ * K.code.gDec B).submatrix (cur (Equiv.refl (B × W)) Lb).symm
          (cur (Equiv.refl (B × W)) Lb).symm := fun Ψ => by
    ext σ τ
    simp only [gd, Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id]
  rw [h2, h1, BlockCode.gDec, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id, piKron_conjTranspose, piKron_mul, piKron_mul]
  simp_rw [← K.rdW_dec]
  rw [piKron_diagonal, submatrix_diagonal_equiv]
  refine congrArg diagonal (funext fun σ => ?_)
  simp only [Function.comp_apply, Finset.prod_boole, mem_univ, forall_const, funext_iff]
  rfl

/-- The readout of the compiled circuit is the readout of `C` on the decoded register. -/
theorem read_dec (d : M) (o : Out) [DecidableEq Out] :
    Matrix.diagonal (fun σ : B × W → Lb =>
        if C.read d (fun b => K.rdW fun w => σ (b, w)) = o then (1 : ℂ) else 0) =
      (gd K.code (Equiv.refl (B × W)))ᴴ *
        (Matrix.diagonal (fun σ : B → Lb => if C.cm.read d σ = o then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B → Rb) (B → Rb) ℂ)) * gd K.code (Equiv.refl (B × W)) := by
  have hR : Matrix.diagonal (fun σ : B → Lb => if C.cm.read d σ = o then (1 : ℂ) else 0) ⊗ₖ
      (1 : Matrix (B → Rb) (B → Rb) ℂ) =
      ∑ l, (if C.read d l = o then (1 : ℂ) else 0) •
        (diagonal (fun x : B → Lb => if x = l then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B → Rb) (B → Rb) ℂ)) := by
    have e := diagonal_comp_eq_sum (id : (B → Lb) → (B → Lb))
      (fun l => if C.read d l = o then (1 : ℂ) else 0)
    simp only [id] at e
    rw [show C.cm.read = C.read from rfl, e]
    ext ⟨x, s⟩ ⟨y, s'⟩
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
  refine (diagonal_comp_eq_sum (fun σ : B × W → Lb => fun b => K.rdW fun w => σ (b, w))
    (fun l => if C.read d l = o then (1 : ℂ) else 0)).trans ?_
  rw [hR, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, gd_conj_single]

/-- The instruments of a circuit over the alphabet act on the blocks of their locations. -/
theorem gateLocal : C.cm.GateLocal C.layout.blk :=
  fun j m o => isSupportedOn_lift (C.prog.pos j) (A.gate (C.prog.sh j) (C.prog.sel j m) o)

end Kit

end HilbertMB
