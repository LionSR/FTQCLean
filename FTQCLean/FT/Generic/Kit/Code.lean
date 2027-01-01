/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Base
/-!
# Input, readout and locality of the circuit compiled from a kit

The input of the compiled circuit is the encoded input of the circuit with trivial syndromes,
its readout is the readout of the circuit on the decoded blocks, and the instruments of a
circuit over an alphabet act on the blocks of their locations.

## Main statements

* `Kit.syn0_filt`, `Kit.input_eq`, `Kit.read_eq_of_gd_ne_zero`, `Kit.read_dec`, `Kit.gateLocal`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2, 14.3, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

/-- **A block code has a logical basis state** if its physical register has one. -/
theorem BlockCode.nonempty_logical {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] (Q : BlockCode Y Lb Rb) :
    Nonempty Lb := by
  by_contra h
  have := not_nonempty_iff.1 h
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h1 := congrFun (congrFun Q.D_isometry y) y
  rw [Matrix.mul_apply, Fintype.sum_empty, Matrix.one_apply_eq] at h1
  exact zero_ne_one h1

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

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

/-- The pure state of a vector moved by the adjoint of a matrix `U` is the pure state of the
vector conjugated by `U`. -/
private theorem vecMulVec_conjTranspose_mulVec {m p : Type} [Fintype m] (U : Matrix m p ℂ)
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

/-- **The readout of the \*-decoder of the blocks**: a configuration of the register and a decoded
configuration between which the decoder has a nonzero amplitude give the same readout. -/
theorem read_eq_of_gd_ne_zero (d : M) {l : B → Lb'} {s : B → Rb} {σ : B × W → Lb}
    (h : gd K.code (Equiv.refl (B × W)) (l, s) σ ≠ 0) :
    C.read d (fun b => K.rdW fun w => A.rdL (σ (b, w))) = C.read d (A'.rdL ∘ l) := by
  have h1 : gd K.code (Equiv.refl (B × W)) (l, s) σ =
      ∏ b, K.code.D (l b, s b) fun w => σ (b, w) := rfl
  rw [h1] at h
  exact congrArg (C.read d) (funext fun b =>
    K.rdW_dec _ _ _ (Finset.prod_ne_zero_iff.1 h b (mem_univ b)))

/-- A diagonal operator is the conjugate by an isometry `D` of another diagonal operator when `D`
connects equal entries only. -/
private theorem diagonal_eq_conj {X Y : Type} [Fintype X] [DecidableEq X] [Finite Y]
    [DecidableEq Y] {D : Matrix X Y ℂ} (hD : Dᴴ * D = 1) {f : X → ℂ} {g : Y → ℂ}
    (h : ∀ x y, D x y ≠ 0 → f x = g y) : diagonal g = Dᴴ * diagonal f * D := by
  have := Fintype.ofFinite Y
  have h1 : diagonal f * D = D * diagonal g := by
    ext x y
    rw [diagonal_mul, mul_diagonal, mul_comm]
    by_cases h0 : D x y = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h x y h0]
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hD, Matrix.one_mul]

/-- The readout of the compiled circuit is the readout of `C` on the decoded register. -/
theorem read_dec (d : M) (o : Out) [DecidableEq Out] :
    Matrix.diagonal (fun σ : B × W → Lb =>
        if C.read d (fun b => K.rdW fun w => A.rdL (σ (b, w))) = o then (1 : ℂ) else 0) =
      (gd K.code (Equiv.refl (B × W)))ᴴ *
        (Matrix.diagonal (fun σ : B → Lb' => if C.cm.read d σ = o then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B → Rb) (B → Rb) ℂ)) * gd K.code (Equiv.refl (B × W)) := by
  have hD : (gd K.code (Equiv.refl (B × W)))ᴴ * gd K.code (Equiv.refl (B × W)) = 1 := by
    rw [gd, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv,
      BlockCode.gDec_isometry, submatrix_one_equiv]
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  refine diagonal_eq_conj hD fun x σ h => ?_
  rw [mul_one, K.read_eq_of_gd_ne_zero C d h]
  rfl

/-- The instruments of a circuit over the alphabet act on the blocks of their locations. -/
theorem gateLocal : C.cm.GateLocal C.layout.blk :=
  fun j m o => isSupportedOn_lift (C.prog.pos j) (A'.gate (C.prog.sh j) (C.prog.sel j m) o)

end Kit

end HilbertMB
