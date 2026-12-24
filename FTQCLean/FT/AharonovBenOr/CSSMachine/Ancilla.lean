/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Calibration
import FTQCLean.FT.AharonovBenOr.CSSMachine.Toffoli

/-!
# The ancilla of the Toffoli gate

The states `U q = ∑ a b, |a, b, a b + q⟩`, for `q = 0, 1`, are encoded in three blocks. Their sum is
the product of three uniform superpositions over the punctured code. The sum of the letters
`b_i c_i + d_i` of a word of `U q` is `q`, and the logical NOT on the third block exchanges the two
states. Hence `calibrate` prepares `U 0`.

The construction of Section 4.6 of the paper repeats the computation of the sign three times without
error correction between the repetitions. One bit flip in the first block after the first repetition
makes the other two agree on a random value. Here the three blocks are corrected between the
repetitions. See `docs/paper-gaps/abo08_css_ancilla.tex`.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSMachine

open LevelReduction ReversibleArithmetic PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

noncomputable section

local notation "κ" => ZMod 2
local notation "κ₃" => ((ZMod 2 × ZMod 2) × ZMod 2)

/-- Three cells, one after the other. -/
abbrev cells : Layout (fieldPorts 2) κ₃ := ((cell 2).pair (cell 2)).pair (cell 2)

/-- The states `∑ a b, |a, b, a b + q⟩`. -/
def signedStates : Matrix κ₃ κ ℂ :=
  Matrix.of fun t q => if t.2 = t.1.1 * t.1.2 + q then 1 else 0

/-- Add a bit to the third letter. -/
def flipThird (q : κ) : Equiv.Perm κ₃ := (Equiv.refl _).prodCongr (Equiv.addRight q)

namespace DoublyEvenCode

variable {I : Type} [Fintype I] [DecidableEq I] (C : DoublyEvenCode I)

local notation "E" => encode C

theorem signed_nonzero {x : I → κ₃} {q : κ} (h : (C.three * signedStates) x q ≠ 0) :
    ∑ i, ((x i).1.1 * (x i).1.2 + (x i).2) = q := by
  rw [Matrix.mul_apply] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h₁ := left_ne_zero_of_mul h
  have h₂ : c = a * b + q := by
    by_contra hn
    exact right_ne_zero_of_mul h (ite_eq_right hn)
  have h₃ : ∑ i, (x i).1.1 * (x i).1.2 = a * b :=
    C.dot_of_encode (left_ne_zero_of_mul (left_ne_zero_of_mul h₁))
      (right_ne_zero_of_mul (left_ne_zero_of_mul h₁))
  have h₄ : ∑ i, (x i).2 = c := C.sum_of_encode (right_ne_zero_of_mul h₁)
  rw [Finset.sum_add_distrib, h₃, h₄, h₂, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem signed_flip (x : I → κ₃) (q : κ) :
    (C.three * signedStates) (fun i => (flipThird q).symm (x i)) q =
      (C.three * signedStates) x 0 := by
  have h : Matrix.piKron (fun _ : I => forwardMatrix (flipThird q)) * C.three =
      C.three * forwardMatrix (flipThird q) := by
    refine transversal_perm _ _ fun x j => ?_
    have h₀ := C.encode_shift (fun i => (x i).2) j.2 q
    have h₁ : ∀ x q : κ, x + -q = x + q := by decide
    change E (fun i => (x i).1.1) j.1.1 * E (fun i => (x i).1.2) j.1.2 *
      E (fun i => (x i).2 + -q) j.2 = E (fun i => (x i).1.1) j.1.1 * E (fun i => (x i).1.2) j.1.2 *
        E (fun i => (x i).2) (j.2 + q)
    simp only [h₁, h₀]
  rw [← perm_pull (fun _ => flipThird q) (C.three * signedStates) x q, ← Matrix.mul_assoc, h,
    Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pre_map]
  congr 1
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  have h₀ : ∀ (t : κ₃) (q : κ), t.2 + -q = t.1.1 * t.1.2 + q ↔ t.2 = t.1.1 * t.1.2 + 0 := by
    decide
  exact h₀ t q

variable [Nonempty I]

/-- Error correction of one block. -/
def correct : Program (polynomialAlphabet 2) ((cell 2).many I) ((cell 2).many I) :=
  recovery C.punctured

/-- Error correction of three blocks. -/
def correctThree : Program (polynomialAlphabet 2) (cells.many I) (cells.many I) :=
  inParallel (inParallel C.correct C.correct rfl) C.correct (Program.par_time _ _ _)

/-- Three blocks in the uniform superposition over the punctured code. -/
def uniformThree (C : DoublyEvenCode I) :
    Program (polynomialAlphabet 2) (vacuum 2) (cells.many I) :=
  ((verified C.punctured).seq (attachFresh (cell 2) (verified C.punctured))).seq
    (attachFresh ((cell 2).pair (cell 2)) (verified C.punctured))

/-- Compare the sign of the three blocks three times and correct it. -/
def fixSign : Program (polynomialAlphabet 2) (cells.many I) (cells.many I) :=
  calibrate (fun x : κ₃ => x.1.1 * x.1.2 + x.2) flipThird C.correctThree

/-- The three cells as the wires of a gate on three letters. -/
def gather (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program (polynomialAlphabet 2) (cells.many I) ((threeCells 2).many I) :=
  (delay cells I 0).route ((Wiring.refl _).many (I := I))
    (((pairPorts 2).symm.pair (Wiring.refl (cell 2))).many (I := I))

theorem gather_moves {J : Type} (U : Matrix (I → κ₃) J ℂ) : Moves (gather I) 1 U U :=
  Moves.route (delay_moves (L := cells) 0 U) (Wiring.refl _)
    ((pairPorts 2).symm.pair (Wiring.refl (cell 2)))

/-- A fault-tolerant source of `∑ a b, |a, b, a b⟩`. -/
def productSource (C : DoublyEvenCode I) :
    Program (polynomialAlphabet 2) (vacuum 2) ((threeCells 2).many I) :=
  (C.uniformThree.seq C.fixSign).seq (gather I)

theorem uniform_source : ∃ z : ℂ, Source C.uniformThree
    (C.three * signedStates * Matrix.of fun _ _ => z) 1 := by
  obtain ⟨z, hz⟩ := C.encode_uniform
  refine ⟨z * z * z, ?_⟩
  have hu := verified_source C.punctured
  have h := Source.then (Source.then hu (hu.live (cell 2) _)) (hu.live ((cell 2).pair (cell 2)) _)
  have h₁ : besideFresh (besideFresh (uniformColumn C.punctured) (uniformColumn C.punctured))
      (uniformColumn C.punctured) =
        C.three * signedStates * Matrix.of fun (_ : κ) (_ : Unit) => z * z * z := by
    have h₂ : signedStates * (Matrix.of fun (_ : κ) (_ : Unit) => z * z * z) =
        Matrix.of fun (_ : κ₃) _ => z * z * z := by
      ext t j
      have h₃ : ∀ (t : κ₃) (q : κ), t.2 = t.1.1 * t.1.2 + q ↔ q = t.2 + t.1.1 * t.1.2 := by decide
      simp [Matrix.mul_apply, signedStates, h₃]
    rw [Matrix.mul_assoc, h₂]
    have h₃ (x : I → κ) : uniformColumn C.punctured x () = ∑ a, z * E x a := by
      rw [hz, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      simp
    ext x j
    change uniformColumn C.punctured (fun i => (x i).1.1) () *
      uniformColumn C.punctured (fun i => (x i).1.2) () *
        uniformColumn C.punctured (fun i => (x i).2) () = _
    rw [h₃, h₃, h₃, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    change _ = E (fun i => (x i).1.1) a * E (fun i => (x i).1.2) b * E (fun i => (x i).2) c *
      (z * z * z)
    ring
  exact h₁ ▸ h

variable (hd : 3 ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2)))
include hd

theorem correct_moves : Moves C.correct 1 E E :=
  recovery_moves C.encode_supported C.encode_fourier hd

theorem three_moves : Moves C.correctThree 1 C.three C.three := by
  have h := C.correct_moves hd
  exact Moves.parallel (Moves.parallel h h rfl) h _

theorem three_corrects : Corrects C.correctThree 1 C.three C.three := by
  have h : Corrects C.correct 1 E E :=
    recovery_corrects (a := 1) C.encode_supported C.encode_fourier (by exact_mod_cast hd)
  exact Corrects.parallel (Corrects.parallel h h rfl) h _

theorem product_source : Source C.productSource (C.three * productState) 1 := by
  obtain ⟨z, hz⟩ := C.uniform_source
  have h₅ : Source (C.uniformThree.seq C.fixSign) _ 1 :=
    calibrate_source (o := fun x : κ₃ => x.1.1 * x.1.2 + x.2) (e := flipThird)
      (fun x q h => C.signed_nonzero h) C.signed_flip (Moves.pre (C.three_moves hd) signedStates)
        (Corrects.pre (C.three_corrects hd) signedStates) hz
  have h₆ : (C.three * signedStates).submatrix id (fun _ : Unit => (0 : κ)) =
      C.three * productState := by
    ext x j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [signedStates, productState]
  rw [h₆] at h₅
  exact Source.then h₅ (gather_moves _)

end DoublyEvenCode

end

end FTQCLean.AharonovBenOr.CSSMachine
