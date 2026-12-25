/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Code
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Teleportation

/-!
# The Toffoli gate on punctured doubly even codes

The gate is teleported through the encoded state `∑ a b, |a, b, a b⟩`, as in Section 4.6 of
Aharonov and Ben-Or. There is no measurement: every column decodes the records for itself.

1. The first two blocks of the state are added to the controls, which are read as records `u, v`.
   The correction `a + u, b + v, c + v a + u b + u v` leaves the controls and their product.
2. The target is added to the third block, and a Fourier transform is applied to it. It is read as a
   record `w`, and the phase `(-1)^(w (c + a b))` is removed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSMachine

open Network ReversibleArithmetic PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

noncomputable section

local notation "κ" => ZMod 2
local notation "κ₂" => (ZMod 2 × ZMod 2)
local notation "κ₃" => ((ZMod 2 × ZMod 2) × ZMod 2)
local notation "H" => weightedFourier 2 1

/-! ### The gates between the columns -/

/-- Add the controls to the first two letters. -/
def addControls : Equiv.Perm (κ₃ × κ₂) where
  toFun x := (x.1, (x.2.1 + x.1.1.1, x.2.2 + x.1.1.2))
  invFun x := (x.1, (x.2.1 + x.1.1.1, x.2.2 + x.1.1.2))
  left_inv := by decide
  right_inv := by decide

/-- The correction for the records of the controls. -/
def fixControls (u : κ₂) : Equiv.Perm κ₃ where
  toFun x := ((x.1.1 + u.1, x.1.2 + u.2), x.2 + u.2 * x.1.1 + u.1 * x.1.2 + u.1 * u.2)
  invFun x := ((x.1.1 + u.1, x.1.2 + u.2), x.2 + u.2 * x.1.1 + u.1 * x.1.2 + u.1 * u.2)
  left_inv := by revert u; decide
  right_inv := by revert u; decide

/-- Add the target to the third letter. -/
def addTarget : Equiv.Perm (κ₃ × κ) where
  toFun x := ((x.1.1, x.1.2 + x.2), x.2)
  invFun x := ((x.1.1, x.1.2 + x.2), x.2)
  left_inv := by decide
  right_inv := by decide

/-- The correction for the record of the target, between Fourier transforms. -/
def fixTarget (w : κ) : Equiv.Perm κ₃ where
  toFun x := ((x.1.1, x.1.2 + w * x.1.1), x.2 + w)
  invFun x := ((x.1.1, x.1.2 + w * x.1.1), x.2 + w)
  left_inv := by revert w; decide
  right_inv := by revert w; decide

/-! ### The logical identities -/

/-- The state `∑ a b, |a, b, a b⟩`. -/
def productState : Matrix κ₃ Unit ℂ := Matrix.of fun t _ => if t.2 = t.1.1 * t.1.2 then 1 else 0

/-- Add the product of two bits as a third one. -/
def withProduct : Matrix κ₃ κ₂ ℂ := Matrix.of fun t q => if t = (q, q.1 * q.2) then 1 else 0

/-- Fourier transforms of the second and of the third bit. -/
def rotateTwo : Matrix κ₃ κ₃ ℂ := ((1 : Matrix κ κ ℂ) ⊗ₖ H) ⊗ₖ H

theorem controls_logic (u : κ₂) :
    forwardMatrix (fixControls u) * (forwardMatrix addControls *
      Matrix.of fun (t : κ₃ × κ₂) q => productState t.1 () * if t.2 = q then 1 else 0).submatrix
        (fun x => (x, u)) id = withProduct := by
  ext t q
  rw [pre_map, Matrix.submatrix_apply, pre_map]
  simp only [productState, withProduct, Matrix.of_apply, ← ite_and, ite_mul, one_mul, zero_mul]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  revert t q u
  decide

theorem rotate_square : rotateTwo * rotateTwo = 1 := by
  have h : H * H = 1 := by
    have h₁ := Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary 2 1)
    have h₂ : star H = H := by
      ext x y
      rw [Matrix.star_apply, weightedFourier_apply, weightedFourier_apply, star_mul',
        GenPauli.star_addChar]
      congr 1
      · simp
      · congr 1
        revert x y
        decide
    rwa [h₂] at h₁
  rw [rotateTwo, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

theorem rotate_fix (w : κ) (t s : κ₃) : rotateTwo ((fixTarget w).symm t) s =
    QuditPauli.phaseChar 2 (w * (s.2 + s.1.1 * s.1.2)) * rotateTwo t s := by
  simp only [rotateTwo, Matrix.kroneckerMap_apply, weightedFourier_apply, Matrix.one_apply]
  change (if t.1.1 = s.1.1 then (1 : ℂ) else 0) * _ * _ = _
  by_cases h : t.1.1 = s.1.1
  · rw [show (if t.1.1 = s.1.1 then (1 : ℂ) else 0) = 1 from ite_eq_left h]
    have h₁ : QuditPauli.phaseChar 2 ((t.1.2 + w * t.1.1) * (((1 : κˣ) : κ) * s.1.2)) *
        QuditPauli.phaseChar 2 ((t.2 + w) * (((1 : κˣ) : κ) * s.2)) =
      QuditPauli.phaseChar 2 (w * (s.2 + s.1.1 * s.1.2)) *
        (QuditPauli.phaseChar 2 (t.1.2 * (((1 : κˣ) : κ) * s.1.2)) *
          QuditPauli.phaseChar 2 (t.2 * (((1 : κˣ) : κ) * s.2))) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      rw [h]
      push_cast
      ring
    change 1 * (_ * QuditPauli.phaseChar 2 ((t.1.2 + w * t.1.1) * (((1 : κˣ) : κ) * s.1.2))) *
      (_ * QuditPauli.phaseChar 2 ((t.2 + w) * (((1 : κˣ) : κ) * s.2))) = _
    linear_combination (((Real.sqrt (2 : ℕ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 : ℕ) : ℝ) : ℂ)⁻¹) * h₁
  · rw [show (if t.1.1 = s.1.1 then (1 : ℂ) else 0) = 0 from ite_eq_right h]
    ring

theorem target_logic (w : κ) : ∃ c : ℂ, forwardMatrix (fixTarget w) *
    ((rotateTwo ⊗ₖ H) * (forwardMatrix addTarget *
      (withProduct ⊗ₖ (1 : Matrix κ κ ℂ)))).submatrix (fun x => (x, w)) id =
        c • (rotateTwo * forwardMatrix (tripleAdd 2)) := by
  have hx : forwardMatrix addTarget * (withProduct ⊗ₖ (1 : Matrix κ κ ℂ)) =
      Matrix.of fun s (j : κ₃) => if s = ((j.1, j.2 + j.1.1 * j.1.2), j.2) then 1 else 0 := by
    ext s j
    rw [pre_map]
    simp only [withProduct, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, ← ite_and,
      ite_mul, one_mul, zero_mul]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    revert s j
    decide
  refine ⟨((Real.sqrt (2 : ℕ) : ℝ) : ℂ)⁻¹, ?_⟩
  rw [hx]
  ext t j
  have h₁ : ((rotateTwo ⊗ₖ H) * Matrix.of fun (s : κ₃ × κ) (j : κ₃) =>
      if s = ((j.1, j.2 + j.1.1 * j.1.2), j.2) then (1 : ℂ) else 0) ((fixTarget w).symm t, w) j =
        rotateTwo ((fixTarget w).symm t) (j.1, j.2 + j.1.1 * j.1.2) * H w j.2 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Matrix.kroneckerMap_apply]
  rw [pre_map, Matrix.submatrix_apply, id, h₁, rotate_fix, Matrix.smul_apply, post_perm,
    weightedFourier_apply, smul_eq_mul]
  have h₀ : ∀ (w : κ) (j : κ₃), w * (j.2 + j.1.1 * j.1.2 + j.1.1 * j.1.2) + w * j.2 = 0 := by
    decide
  have h₂ : QuditPauli.phaseChar 2 (w * (j.2 + j.1.1 * j.1.2 + j.1.1 * j.1.2)) *
      QuditPauli.phaseChar 2 (w * (((1 : κˣ) : κ) * j.2)) = 1 := by
    rw [← AddChar.map_add_eq_mul, Units.val_one, one_mul, h₀, AddChar.map_zero_eq_one]
  change _ = ((Real.sqrt (2 : ℕ) : ℝ) : ℂ)⁻¹ * rotateTwo t (j.1, j.2 + j.1.1 * j.1.2)
  linear_combination (((Real.sqrt (2 : ℕ) : ℝ) : ℂ)⁻¹ *
    rotateTwo t (j.1, j.2 + j.1.1 * j.1.2)) * h₂

/-! ### The same operations in every column -/

namespace DoublyEvenCode

variable {I : Type} [Fintype I] [DecidableEq I] (C : DoublyEvenCode I)

local notation "E" => encode C

theorem encode_shift (x : I → κ) (a u : κ) : E (fun i => x i + u) a = E x (a + u) := by
  change syndromeTarget _ _ = syndromeTarget _ _
  congr 1
  funext i
  have h : ∀ x a u : κ, x + u - a = x - (a + u) := by decide
  exact h _ _ _

theorem encode_add (x y : I → κ) (a b t : κ) :
    E x a * E (fun i => y i + t * x i) b = E x a * E y (b + t * a) := by
  by_cases hx : (x - fun _ => a) ∈ C.check
  · congr 1
    have h₀ : ∀ x y a b t : κ, y + t * x - b = y - (b + t * a) + t * (x - a) := by decide
    have h : ((fun i => y i + t * x i) - fun _ => b) =
        (y - fun _ => b + t * a) + t • (x - fun _ => a) := funext fun i => h₀ _ _ _ _ _
    change syndromeTarget _ _ = syndromeTarget _ _
    have h₁ : (y - fun _ => b + t * a) + t • (x - fun _ => a) ∈ C.check.toAddSubgroup ↔
        (y - fun _ => b + t * a) ∈ C.check.toAddSubgroup :=
      C.check.add_mem_iff_left (C.check.smul_mem t hx)
    classical
    rw [h]
    exact ite_congr (propext h₁) (fun _ => rfl) fun _ => rfl
  · rw [show E x a = 0 from ite_eq_right hx, zero_mul, zero_mul]

/-- Two and three encoded bits. -/
def two : Matrix (I → κ₂) κ₂ ℂ := paired E E

def three : Matrix (I → κ₃) κ₃ ℂ := paired C.two E

theorem fix_controls (u : κ₂) :
    Matrix.piKronecker (fun _ : I => forwardMatrix (fixControls u)) * C.three =
      C.three * forwardMatrix (fixControls u) := by
  refine transversal_perm _ _ fun x j => ?_
  obtain ⟨⟨a, b⟩, c⟩ := j
  obtain ⟨u, v⟩ := u
  change E (fun i => (x i).1.1 + u) a * E (fun i => (x i).1.2 + v) b *
    E (fun i => (x i).2 + v * (x i).1.1 + u * (x i).1.2 + u * v) c =
      E (fun i => (x i).1.1) (a + u) * E (fun i => (x i).1.2) (b + v) *
        E (fun i => (x i).2) (c + v * a + u * b + u * v)
  rw [C.encode_shift, C.encode_shift, C.encode_shift, mul_assoc, C.encode_add _ (fun i => _ + _),
    mul_left_comm, C.encode_add, mul_left_comm, ← mul_assoc]
  congr 2
  revert a b c u v
  decide

theorem fix_target (w : κ) :
    Matrix.piKronecker (fun _ : I => forwardMatrix (fixTarget w)) * C.three =
      C.three * forwardMatrix (fixTarget w) := by
  refine transversal_perm _ _ fun x j => ?_
  obtain ⟨⟨a, b⟩, c⟩ := j
  change E (fun i => (x i).1.1) a * E (fun i => (x i).1.2 + w * (x i).1.1) b *
    E (fun i => (x i).2 + w) c = E (fun i => (x i).1.1) a * E (fun i => (x i).1.2) (b + w * a) *
      E (fun i => (x i).2) (c + w)
  rw [C.encode_shift, C.encode_add]

theorem add_controls :
    Matrix.piKronecker (fun _ : I => forwardMatrix addControls) * paired C.three C.two =
      paired C.three C.two * forwardMatrix addControls := by
  refine transversal_perm _ _ fun x j => ?_
  obtain ⟨⟨⟨a, b⟩, c⟩, y, z⟩ := j
  have h₁ := C.encode_add (fun i => (x i).1.1.1) (fun i => (x i).2.1) a y 1
  have h₂ := C.encode_add (fun i => (x i).1.1.2) (fun i => (x i).2.2) b z 1
  simp only [one_mul] at h₁ h₂
  change E (fun i => (x i).1.1.1) a * E (fun i => (x i).1.1.2) b * E (fun i => (x i).1.2) c *
    (E (fun i => (x i).2.1 + (x i).1.1.1) y * E (fun i => (x i).2.2 + (x i).1.1.2) z) =
      E (fun i => (x i).1.1.1) a * E (fun i => (x i).1.1.2) b * E (fun i => (x i).1.2) c *
        (E (fun i => (x i).2.1) (y + a) * E (fun i => (x i).2.2) (z + b))
  linear_combination (E (fun i => (x i).1.1.2) b * E (fun i => (x i).1.2) c *
    E (fun i => (x i).2.2 + (x i).1.1.2) z) * h₁ + (E (fun i => (x i).1.1.1) a *
      E (fun i => (x i).1.2) c * E (fun i => (x i).2.1) (y + a)) * h₂

theorem add_target :
    Matrix.piKronecker (fun _ : I => forwardMatrix addTarget) * paired C.three E =
      paired C.three E * forwardMatrix addTarget := by
  refine transversal_perm _ _ fun x j => ?_
  obtain ⟨⟨⟨a, b⟩, c⟩, z⟩ := j
  have h₁ := C.encode_add (fun i => (x i).2) (fun i => (x i).1.2) z c 1
  simp only [one_mul] at h₁
  change E (fun i => (x i).1.1.1) a * E (fun i => (x i).1.1.2) b *
    E (fun i => (x i).1.2 + (x i).2) c * E (fun i => (x i).2) z =
      E (fun i => (x i).1.1.1) a * E (fun i => (x i).1.1.2) b * E (fun i => (x i).1.2) (c + z) *
        E (fun i => (x i).2) z
  linear_combination (E (fun i => (x i).1.1.1) a * E (fun i => (x i).1.1.2) b) * h₁

/-! ### The program -/

variable [Nonempty I]

/-- A Fourier transform of every letter. -/
def turn (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program (polynomialAlphabet 2) ((cell 2).many I) ((cell 2).many I) := spin fun _ => 1

theorem turn_moves : Moves (turn I) 1 E (E * H) := C.encode_fourier ▸ spin_moves _ _

theorem turn_time : (turn I).time = 1 := spin_time _

/-- A Fourier transform of the second letter in every column. -/
def turnSecond (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program (polynomialAlphabet 2) ((twoCells 2).many I) ((twoCells 2).many I) :=
  (inParallel (delay (cell 2) I 0) (turn I) ((delay_time _ _ _).trans turn_time.symm)).route
    ((pairPorts 2).symm.many (I := I)) ((pairPorts 2).symm.many (I := I))

theorem second_time : (turnSecond I).time = 1 :=
  (Program.par_time _ _ _).trans (delay_time _ _ _)

/-- Fourier transforms of the second and of the third letter in every column. -/
def rotateLayer (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program (polynomialAlphabet 2) ((threeCells 2).many I) ((threeCells 2).many I) :=
  inParallel (L := twoCells 2) (L' := twoCells 2) (turnSecond I) (turn I)
    (second_time.trans turn_time.symm)

theorem rotate_time : (rotateLayer I).time = 1 := (Program.par_time _ _ _).trans second_time

theorem rotate_moves : Moves (rotateLayer I) 1 C.three (C.three * rotateTwo) := by
  have h₀ : Moves (delay (cell 2) I 0) 1 E (E * (1 : Matrix κ κ ℂ)) := by
    rw [Matrix.mul_one]
    exact delay_moves 0 _
  have h₁ := Moves.parallel h₀ C.turn_moves ((delay_time _ _ _).trans turn_time.symm)
  rw [paired_pre] at h₁
  have h₂ : Moves (turnSecond I) 1 C.two (C.two * ((1 : Matrix κ κ ℂ) ⊗ₖ H)) :=
    Moves.route h₁ (pairPorts 2).symm (pairPorts 2).symm
  have h₃ := paired_pre C.two E ((1 : Matrix κ κ ℂ) ⊗ₖ H) H
  exact h₃ ▸ Moves.parallel (L := twoCells 2) (L' := twoCells 2) h₂ C.turn_moves
    (second_time.trans turn_time.symm)

/-- Every column decodes its copy of the records of the controls. -/
def readControls : Decision I κ₃ κ₂ := fun _ w =>
  fixControls (C.read fun i => (w i).1, C.read fun i => (w i).2)

/-- Every column decodes its copy of the record of the target. -/
def readTarget : Decision I κ₃ κ := fun _ w => fixTarget (C.read w)

variable (P : Program (polynomialAlphabet 2) (vacuum 2) ((threeCells 2).many I))

/-- Two encoded bits become these bits together with their product. -/
def andGadget : Program (polynomialAlphabet 2) ((twoCells 2).many I) ((threeCells 2).many I) :=
  relay P addControls C.readControls

/-- The Toffoli gate, with a source `P` of the state `∑ a b, |a, b, a b⟩`. -/
def toffoli : Program (polynomialAlphabet 2) ((threeCells 2).many I) ((threeCells 2).many I) :=
  ((((whileWaiting (C.andGadget P) (cell 2)).seq (applyAll ((threeCells 2).pair (cell 2)) I
    addTarget)).seq
      (inParallel (rotateLayer I) (turn I) (rotate_time.trans turn_time.symm))).seq
      (feed (threeCells 2) (cell 2) C.readTarget)).seq (rotateLayer I)

variable {P} (hd : 3 ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2)))
  (hP : Source P (C.three * productState) 1)

include hd hP

theorem and_moves : Moves (C.andGadget P) 1 C.two (C.three * withProduct) := by
  refine relay_moves hP _ ?_
  have h : couple addControls (Matrix.of fun (x : I → κ₃ × κ₂) j =>
      (C.three * productState) (fun i => (x i).1) () * C.two (fun i => (x i).2) j) =
        paired C.three C.two * (forwardMatrix addControls * Matrix.of fun (t : κ₃ × κ₂) q =>
          productState t.1 () * if t.2 = q then 1 else 0) := by
    rw [couple, ← Matrix.mul_assoc, ← C.add_controls, Matrix.mul_assoc]
    congr 1
    ext x j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact mul_right_comm _ _ _
  rw [h]
  refine effective_encoded (g := fixControls) (fun r a ha s hs w hw i => ?_) fun u => ⟨1, ?_⟩
  · refine congrArg fixControls (Prod.ext ?_ ?_)
    · exact C.read_encode hd (left_ne_zero_of_mul ha) hs fun i hi => congrArg Prod.fst (hw i hi)
    · exact C.read_encode hd (right_ne_zero_of_mul ha) hs fun i hi => congrArg Prod.snd (hw i hi)
  rw [one_smul, ← Matrix.mul_assoc, C.fix_controls, Matrix.mul_assoc, controls_logic]

theorem toffoli_moves :
    Moves (toffoli C P) 1 C.three (C.three * forwardMatrix (tripleAdd 2)) := by
  have h₁ := (C.and_moves hd hP).whileWaiting (cell 2) E
  have h₂ := apply_moves (k := 1) ((threeCells 2).pair (cell 2)) (I := I) addTarget
    (paired (C.three * withProduct) E)
  have h₃ := Moves.pre (Moves.parallel C.rotate_moves C.turn_moves
    (rotate_time.trans turn_time.symm))
      (forwardMatrix addTarget * (withProduct ⊗ₖ (1 : Matrix κ κ ℂ)))
  have h₄ : paired (C.three * withProduct) E =
      paired C.three E * (withProduct ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    rw [← paired_pre, Matrix.mul_one]
  rw [h₄, ← Matrix.mul_assoc, C.add_target, Matrix.mul_assoc] at h₂
  rw [paired_pre, Matrix.mul_assoc] at h₃
  have h₅ : Effective C.readTarget 1 (paired C.three E * ((rotateTwo ⊗ₖ H) *
      (forwardMatrix addTarget * (withProduct ⊗ₖ (1 : Matrix κ κ ℂ)))))
        (C.three * (rotateTwo * forwardMatrix (tripleAdd 2))) := by
    refine effective_encoded (g := fixTarget) (fun r a ha s hs w hw i => ?_) fun w => ?_
    · exact congrArg fixTarget (C.read_encode hd ha hs hw)
    obtain ⟨c, hc⟩ := target_logic w
    refine ⟨c, ?_⟩
    rw [← Matrix.mul_assoc, C.fix_target, Matrix.mul_assoc, hc, Matrix.mul_smul]
  have h₆ := Moves.pre C.rotate_moves (rotateTwo * forwardMatrix (tripleAdd 2))
  rw [Matrix.mul_assoc _ rotateTwo, ← Matrix.mul_assoc rotateTwo, rotate_square,
    Matrix.one_mul] at h₆
  exact Moves.seq (Moves.seq (Moves.seq (Moves.seq (h₄ ▸ h₁) h₂) h₃) (feed_moves _ _ _ h₅))
    h₆

end DoublyEvenCode

end

end FTQCLean.AharonovBenOr.CSSMachine
