/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Codes.CosetCode
import FTQCLean.FT.AharonovBenOr.Computation.Code.Distance
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.CSSCode
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.PolynomialCode
import FTQCLean.Stabilizer.CSS

/-!
# The computation codes are the codes of Section 3

The encoded states of the computation codes in `CSSCodes.lean` and `PolynomialCodes.lean` are the
codes of cosets of Theorems 3 and 4 (`cssCode_space`, `polynomialCode_space`). So these codes are
CSS codes of the library: `CSSCode` for qubits (`cssCode_codeSpace`), `QuditStabCode` for qudits
(`polynomialCode_codeSpace`), and their distances are those of the library.

Source: Aharonov and Ben-Or, SIAM J. Comput. 38 (2008), Sections 3, 4 and 5.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr

noncomputable section

namespace BasicErrors

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- If every column `a` of an encoder is a multiple of the state of the coset of the constant word
`a`, the encoded states are the code of the cosets. -/
theorem range_encoder {E : Matrix (I → ZMod p) (ZMod p) ℂ} {C D : LinearCode (ZMod p) I} {z : ℂ}
    (hz : z ≠ 0) (h : ∀ x a, E x a = z * LinearCode.cosetState D (fun _ => a) x)
    (hC : ∀ x, x ∈ C ↔ ∃ a : ZMod p, (x - fun _ => a) ∈ D) :
    LinearMap.range E.mulVecLin = cosetCode C D := by
  classical
  have he (a : ZMod p) : E.col a = z • LinearCode.cosetState D fun _ => a := funext fun x => h x a
  rw [Matrix.range_mulVecLin]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, (hC _).mpr ⟨a, by rw [sub_self]; exact D.zero_mem⟩, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := (hC x).mp hx
    rw [← add_sub_cancel (fun _ => a) x, LinearCode.cosetState_add_right D _ ha,
      ← one_smul ℂ (LinearCode.cosetState D _), ← inv_mul_cancel₀ hz, mul_smul, ← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

omit [Fintype I] [DecidableEq I] in
/-- The normalized coset states of `syndromeTarget` are multiples of the coset states. -/
theorem range_target [Finite I] {E : Matrix (I → ZMod p) (ZMod p) ℂ} {C D : LinearCode (ZMod p) I}
    (h : ∀ x a, E x a = syndromeTarget D.toAddSubgroup (x - fun _ => a))
    (hC : ∀ x, x ∈ C ↔ ∃ a : ZMod p, (x - fun _ => a) ∈ D) :
    LinearMap.range E.mulVecLin = cosetCode C D := by
  classical
  have hz : syndromeAmplitude D.toAddSubgroup ≠ 0 := by
    have : 0 < Nat.card D.toAddSubgroup := Nat.card_pos
    exact Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr this)))
  refine range_encoder hz (fun x a => (h x a).trans ?_) hC
  rw [LinearCode.cosetState_apply, mul_ite, mul_one, mul_zero]
  rfl

end BasicErrors

namespace Network.ComputationCode

open BasicErrors TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

/-- The encoded states of the code with encoder `E`. -/
theorem blockCode_space {hI : 1 < Fintype.card I} {E : Matrix (I → ZMod p) (ZMod p) ℂ}
    {hE : Eᴴ * E = 1} : (blockCode hI E hE).space = LinearMap.range E.mulVecLin := by
  have h (v) : (blockCode hI E hE).embed *ᵥ v = E *ᵥ (v ∘ (oneBasis (fieldPorts p)).symm) :=
    Matrix.submatrix_mulVec_equiv E v (Equiv.refl _) (oneBasis (fieldPorts p))
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (h v).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨v ∘ oneBasis (fieldPorts p), (h _).trans ?_⟩
    exact congrArg (E *ᵥ ·) (funext fun a =>
      congrArg v ((oneBasis (fieldPorts p)).apply_symm_apply a))

section

open CSSBase CSSMachine

variable (C : DoublyEvenCode I)

/-- The CSS computation code is the code of Theorem 3 for the punctured code `C` and its dual. -/
theorem cssCode_space : (cssCode C).space = cosetCode C.punctured C.check :=
  blockCode_space.trans (range_target (fun _ _ => rfl) fun _ => C.mem_punctured)

/-- The CSS code of the library with `X`-checks and `Z`-checks in the dual of the punctured code. -/
def _root_.FTQCLean.AharonovBenOr.CSSMachine.DoublyEvenCode.css : CSSCode I where
  C_X := C.check
  C_Z := C.check
  orth := C.check_le.trans (LinearCode.dual_dual C.punctured).ge

/-- The CSS computation code is a CSS code of the library. -/
theorem cssCode_codeSpace : (cssCode C).space = C.css.toStabCode.codeSpace := by
  rw [cssCode_space, ← CSSCode.span_cosetState_eq_codeSpace, cosetCode]
  change _ = Submodule.span ℂ (_ '' (C.check.dual : Set (I → ZMod 2)))
  rw [show C.check.dual = C.punctured from LinearCode.dual_dual _]
  refine congrArg _ (Set.image_congr fun x _ => funext fun y => ?_)
  classical
  exact LinearCode.cosetState_apply _ _ _

/-- The CSS computation code has at least the distance of the punctured code. -/
theorem le_cssCode_distance : ClassicalCode.minDist (C.punctured : Set (I → ZMod 2)) ≤
    QCode.distance (X := fun _ : I => ZMod 2) (cssCode C).space := by
  have h := CSSCode.min_minDist_le_distance C.css
  rw [show C.css.C_Z.dual = C.punctured from LinearCode.dual_dual _,
    show C.css.C_X.dual = C.punctured from LinearCode.dual_dual _, min_self] at h
  rw [cssCode_codeSpace]
  exact h.trans (StabCode.distance_codeSpace _).ge

end

section

open PolynomialBase

variable (f : PolynomialFrame I p) (hd : 0 < f.degree)

/-- The polynomial computation code, as a code of cosets. -/
theorem polynomialCode_cosets : (polynomialCode f hd).space =
    cosetCode (reedSolomon f.points (f.degree + 1)) (zeroLabelCode f.points f.nz f.degree) := by
  refine blockCode_space.trans ?_
  have hl : f.degree < Fintype.card I := by rw [f.length]; omega
  exact range_target (fun _ _ => rfl) fun x =>
    ⟨fun hx => ⟨_, (f.label_test hl _ x).mpr ⟨hx, rfl⟩⟩, fun ⟨a, ha⟩ =>
      ((f.label_test hl a x).mp ha).1⟩

/-- The polynomial computation code is the code of Theorem 4. -/
theorem polynomialCode_space :
    (polynomialCode f hd).space = polynomialCosets f.points f.nz f.degree := by
  have hD : zeroLabelCode f.points f.nz f.degree =
      LinearCode.lowVanishingCode f.points f.nz (f.degree + 1) 1 :=
    congrArg (Submodule.map · _) (LinearEquiv.toLinearMap_injective.eq_iff.mpr
      (LinearEquiv.ext fun v => funext fun i =>
        congrArg (· * v i) (pow_one (f.points i)).symm))
  rw [polynomialCosets, ← hD, polynomialCode_cosets]

/-- The polynomial computation code is the code space of `polynomialCSS`, a CSS code of the library
for qudits. -/
theorem polynomialCode_codeSpace :
    (polynomialCode f hd).space = (polynomialCSS f.points f.nz f.degree).codeSpace := by
  rw [polynomialCode_cosets]
  exact cosetCode_eq_codeSpace _

/-- The polynomial computation code has distance exactly `degree + 1`. -/
theorem polynomialCode_distance :
    QCode.distance (X := fun _ : I => ZMod p) (polynomialCode f hd).space =
      (f.degree + 1 : ℕ) := by
  rw [polynomialCode_codeSpace, QuditStabCode.distance_codeSpace,
    polynomialCSS_distance f.points f.nz f.inj (by rw [f.length]; omega)]
  exact congrArg _ (min_eq_right (by rw [f.length]; omega))

end

end Network.ComputationCode

end

end FTQCLean.AharonovBenOr
