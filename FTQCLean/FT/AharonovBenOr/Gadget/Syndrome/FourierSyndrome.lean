/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.MacWilliams
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCSS
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.SUMSyndrome

/-!
# The Fourier half of the syndrome measurement

The Fourier-conjugated syndrome instrument, and its action on a cat state with Pauli faults.
-/

/-!
## The Fourier-conjugated polynomial-code syndrome instrument

In published Aharonov–Ben-Or §4.5, equation (4.6), the Fourier gate on
coordinate `i` uses the character with multiplier `c i`. The inverse
coordinate layer uses the negative exponent with the same multiplier.
This file constructs that onsite layer and its adjoint, and sandwiches
the SUM instrument of §4.10 between them. The target is supplied in
the uniform ket of the classical code appropriate to the rotated basis.
-/

section

open scoped Matrix Kronecker
open Matrix QuantumCircuit FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

section Fourier

variable (p : ℕ) [Fact p.Prime]

private theorem quditFourier_unitary : Qudit.fourier p ∈ Matrix.unitaryGroup (ZMod p) ℂ := by
  let e : (Unit → ZMod p) ≃ ZMod p := Equiv.funUnique _ _
  have h := Matrix.reindex_mem_unitaryGroup e _
    (QuditClifford.fourierMatrix_mem_unitaryGroup (p := p) ())
  convert h using 1
  ext y x
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, QuditClifford.fourierMatrix_apply]
  have hall : ∀ i : Unit, i ≠ () → e.symm y i = e.symm x i :=
    fun i hi => False.elim (hi (Subsingleton.elim _ _))
  rw [ite_eq_left hall]
  rfl

/-- The weighted Fourier gate uses the published positive character exponent. -/
noncomputable def weightedFourier (c : (ZMod p)ˣ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Qudit.fourier p * Qudit.permMatrix c.mulLeft

theorem weightedFourier_unitary (c : (ZMod p)ˣ) :
    weightedFourier p c ∈ Matrix.unitaryGroup (ZMod p) ℂ :=
  mul_mem (quditFourier_unitary p) (Qudit.permMatrix_mem_unitaryGroup c.mulLeft)

theorem weightedFourier_apply (c : (ZMod p)ˣ) (y x : ZMod p) :
    weightedFourier p c y x =
      ((Real.sqrt p : ℝ) : ℂ)⁻¹ * QuditPauli.phaseChar p (y * ((c : ZMod p) * x)) := by
  rw [weightedFourier, Matrix.mul_apply]
  simp only [Qudit.permMatrix_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

theorem weightedFourier_adjoint_apply (c : (ZMod p)ˣ) (y x : ZMod p) :
    (weightedFourier p c)ᴴ y x =
      ((Real.sqrt p : ℝ) : ℂ)⁻¹ * QuditPauli.phaseChar p (-(y * ((c : ZMod p) * x))) := by
  rw [Matrix.conjTranspose_apply, weightedFourier_apply, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal]
  change _ * star (QuditPauli.phaseChar p _) = _
  rw [GenPauli.star_addChar]
  congr 2
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

/-- One onsite weighted Fourier gate at every coordinate of a word. -/
noncomputable def weightedFourierCircuit (c : I → (ZMod p)ˣ) :
    UnitaryCircuit (Geometry.sites I) (fun _ => ZMod p) :=
  UnitaryCircuit.onsite (fun i => weightedFourier p (c i)) fun i =>
    weightedFourier_unitary p (c i)

theorem weightedFourierCircuit_op (c : I → (ZMod p)ˣ) (y x : I → ZMod p) :
    (weightedFourierCircuit p c).op y x =
      ∏ i, ((Real.sqrt p : ℝ) : ℂ)⁻¹ * QuditPauli.phaseChar p (y i * ((c i : ZMod p) * x i)) := by
  rw [weightedFourierCircuit, UnitaryCircuit.op_onsite, Matrix.piKronecker_apply]
  exact Finset.prod_congr rfl fun i _ => weightedFourier_apply p (c i) (y i) (x i)

theorem weightedFourierCircuit_adjoint_op (c : I → (ZMod p)ˣ)
    (y x : I → ZMod p) :
    (weightedFourierCircuit p c).adjoint.op y x =
      ∏ i, ((Real.sqrt p : ℝ) : ℂ)⁻¹ *
        QuditPauli.phaseChar p (-(y i * ((c i : ZMod p) * x i))) := by
  rw [UnitaryCircuit.op_adjoint, weightedFourierCircuit, UnitaryCircuit.op_onsite,
    Matrix.conjTranspose_apply, Matrix.piKronecker_apply, star_prod]
  exact Finset.prod_congr rfl fun i _ => weightedFourier_adjoint_apply p (c i) (y i) (x i)

/-- A word-wise phase error with character exponent `z i * x i` at site `i`. -/
noncomputable def syndromePhaseError (z : I → ZMod p) : Matrix (I → ZMod p) (I → ZMod p) ℂ :=
  Matrix.diagonal fun x => ∏ i, QuditPauli.phaseChar p (z i * x i)

/-- With the positive Fourier exponent, a phase error becomes an addition
of the negative, inverse-weighted exponent. -/
def weightedFourierPhaseShift (c : I → (ZMod p)ˣ) (z : I → ZMod p) : I → ZMod p :=
  fun i => -z i / (c i : ZMod p)

theorem weightedFourierCircuit_phaseError (c : I → (ZMod p)ˣ) (z : I → ZMod p) :
    (weightedFourierCircuit p c).op * syndromePhaseError p z =
      forwardMatrix (Equiv.addRight (weightedFourierPhaseShift p c z)) *
        (weightedFourierCircuit p c).op := by
  ext y x
  rw [syndromePhaseError, Matrix.mul_diagonal]
  change (weightedFourierCircuit p c).op y x * (∏ i, QuditPauli.phaseChar p (z i * x i)) =
    (forwardMatrix (Equiv.addRight (weightedFourierPhaseShift p c z))).mulVec
      (fun w => (weightedFourierCircuit p c).op w x) y
  rw [forwardMatrix_mulVec]
  change _ = (weightedFourierCircuit p c).op ((Equiv.addRight _).symm y) x
  rw [Equiv.addRight_symm_apply, weightedFourierCircuit_op, weightedFourierCircuit_op,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  change y i * ((c i : ZMod p) * x i) + z i * x i =
    (y i + -(-z i / (c i : ZMod p))) * ((c i : ZMod p) * x i)
  field_simp [(c i).ne_zero]

/-- Published interpolation weights for the weighted Fourier layer on
distinct nonzero evaluation nodes. -/
noncomputable def polynomialFourierWeights (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (i : I) : (ZMod p)ˣ :=
  Units.mk0 (zeroWeight α i) (by
    simpa [subsetZeroWeight, zeroWeight] using
      subsetZeroWeight_nonzero α Finset.univ hα.injOn (fun i _ => hα₀ i) (Finset.mem_univ i))

/-- The exponent pairing of two evaluated low-degree polynomials is the
product of their logical labels, in the degree range of interpolation. -/
theorem polynomialFourierWeights_pairing (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (f g : Polynomial (ZMod p))
    (hfg : (f * g).degree < Fintype.card I) :
    (∑ i, (polynomialFourierWeights p α hα hα₀ i : ZMod p) * (f.eval (α i) * g.eval (α i))) =
      f.eval 0 * g.eval 0 :=
  sum_zeroWeight_eval_mul α hα f g hfg

/-- When both basis words are polynomial evaluations in the interpolation
range, the evaluated native layer has the logical-label character. -/
theorem polynomialFourierCircuit_eval_entry (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (f g : Polynomial (ZMod p))
    (hfg : (f * g).degree < Fintype.card I) :
    (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op
        (fun i => g.eval (α i)) (fun i => f.eval (α i)) =
      (((Real.sqrt p : ℝ) : ℂ)⁻¹) ^ Fintype.card I *
        QuditPauli.phaseChar p (f.eval 0 * g.eval 0) := by
  rw [weightedFourierCircuit_op, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← AddChar.map_sum_eq_prod]
  congr 2
  calc
    _ = ∑ i, (polynomialFourierWeights p α hα hα₀ i : ZMod p) *
        (f.eval (α i) * g.eval (α i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := polynomialFourierWeights_pairing p α hα hα₀ f g hfg

end Fourier

section PhaseSyndrome

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Rotate the data with the native onsite layer and leave the reference fixed. -/
noncomputable def referenceWeightedFourier (c : I → (ZMod p)ˣ) :
    Matrix (R × (I → ZMod p)) (R × (I → ZMod p)) ℂ :=
  (1 : Matrix R R ℂ) ⊗ₖ (weightedFourierCircuit p c).op

theorem referenceWeightedFourier_unitary (c : I → (ZMod p)ˣ) :
    referenceWeightedFourier (R := R) c ∈ Matrix.unitaryGroup _ ℂ :=
  Matrix.kronecker_mem_unitary (one_mem _) (weightedFourierCircuit p c).op_mem_unitaryGroup

/-- Undo the native onsite rotation, with the untouched reference. -/
noncomputable def referenceWeightedInverseFourier (c : I → (ZMod p)ˣ) :
    Matrix (R × (I → ZMod p)) (R × (I → ZMod p)) ℂ :=
  (1 : Matrix R R ℂ) ⊗ₖ (weightedFourierCircuit p c).adjoint.op

omit [Fintype R] in
theorem referenceWeightedFourier_adjoint (c : I → (ZMod p)ˣ) :
    (referenceWeightedFourier (R := R) c)ᴴ = referenceWeightedInverseFourier c := by
  rw [referenceWeightedFourier, referenceWeightedInverseFourier, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, UnitaryCircuit.op_adjoint]

/-- The coherent phase-syndrome instrument runs the forward Fourier layer,
the SUM half-round, and the inverse Fourier layer on the data. The target
record remains a quantum register. -/
noncomputable def coherentFourierSyndromeOp (c : I → (ZMod p)ˣ) (C : AddSubgroup (I → ZMod p)) :
    Matrix ((R × (I → ZMod p)) × (I → ZMod p)) (R × (I → ZMod p)) ℂ :=
  let U := referenceWeightedFourier (R := R) c
  (Uᴴ ⊗ₖ (1 : Matrix (I → ZMod p) (I → ZMod p) ℂ)) *
    coherentSyndromeOp Prod.snd C * U

/-- Expansion through the evaluated physical coordinate SUMs and the
evaluated adjoint onsite Fourier circuit. -/
theorem coherentFourierSyndromeOp_eq_circuits (c : I → (ZMod p)ˣ)
    (C : AddSubgroup (I → ZMod p)) :
    let V : Matrix ((R × (I → ZMod p)) × (I → ZMod p)) (R × (I → ZMod p)) ℂ :=
      syndromeSumWithReference p R *
        (KrausFamily.attach (R × (I → ZMod p)) (fun _ : Unit => syndromeTarget C)).op ()
    coherentFourierSyndromeOp (R := R) c C =
      (referenceWeightedInverseFourier (R := R) c ⊗ₖ
        (1 : Matrix (I → ZMod p) (I → ZMod p) ℂ)) * V *
        referenceWeightedFourier (R := R) c := by
  dsimp only
  rw [coherentFourierSyndromeOp]
  dsimp only
  rw [referenceWeightedFourier_adjoint, coherentSyndromeOp_eq_circuit]

theorem recordSlice_mul_kronecker_one {A W : Type}
    [DecidableEq A] [Fintype W] [DecidableEq W]
    (B : Matrix A A ℂ) (r : W) [Fintype A] :
    (KrausFamily.traceRight A W).op r * (B ⊗ₖ (1 : Matrix W W ℂ)) =
      B * (KrausFamily.traceRight A W).op r := by
  ext a ⟨b, s⟩
  rw [KrausFamily.traceRight_op, Matrix.conjTranspose_basisInclusion_mul_apply, Matrix.mul_apply]
  simp only [Matrix.kronecker_apply, Matrix.conjTranspose_apply, Matrix.basisInclusion,
    Matrix.submatrix_apply, id_eq, Function.Embedding.sectL_apply, Matrix.one_apply, Prod.mk.injEq,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  by_cases h : s = r
  · subst s
    simp
  · simp [h, Ne.symm h]

/-- Slice the actual coherent circuit at a raw record. -/
noncomputable def fourierSyndromeBranch (c : I → (ZMod p)ˣ)
    (C : AddSubgroup (I → ZMod p)) (r : I → ZMod p) :
    Matrix (R × (I → ZMod p)) (R × (I → ZMod p)) ℂ :=
  (KrausFamily.traceRight (R × (I → ZMod p)) (I → ZMod p)).op r *
    coherentFourierSyndromeOp c C

theorem fourierSyndromeBranch_eq (c : I → (ZMod p)ˣ)
    (C : AddSubgroup (I → ZMod p)) (r : I → ZMod p) :
    fourierSyndromeBranch (R := R) c C r =
      (referenceWeightedFourier c)ᴴ * syndromeBranch Prod.snd C r *
        referenceWeightedFourier c := by
  rw [fourierSyndromeBranch, coherentFourierSyndromeOp, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, recordSlice_mul_kronecker_one,
    Matrix.mul_assoc _ _ (coherentSyndromeOp _ _)]
  rfl

/-- Every raw-record operator is the weighted Fourier conjugate of the
computational coset projector, with its physical amplitude. -/
theorem fourierSyndromeBranch_eq_smul_projector (c : I → (ZMod p)ˣ)
    (C : AddSubgroup (I → ZMod p)) (r : I → ZMod p) :
    fourierSyndromeBranch (R := R) c C r =
      syndromeAmplitude C • ((referenceWeightedFourier c)ᴴ *
        syndromeCosetProjector Prod.snd C r * referenceWeightedFourier c) := by
  rw [fourierSyndromeBranch_eq, syndromeBranch_eq_smul_projector, Matrix.mul_smul,
    Matrix.smul_mul]

/-- The joint output of one raw record is recovered by undoing Fourier
after applying the original SUM branch in the rotated basis. -/
theorem fourierSyndromeBranch_conjugation (c : I → (ZMod p)ˣ)
    (C : AddSubgroup (I → ZMod p)) (r : I → ZMod p)
    (ρ : Matrix (R × (I → ZMod p)) (R × (I → ZMod p)) ℂ) :
    let U := referenceWeightedFourier (R := R) c
    let K := syndromeBranch (Prod.snd : R × (I → ZMod p) → I → ZMod p) C r
    fourierSyndromeBranch c C r * ρ * (fourierSyndromeBranch c C r)ᴴ =
      Uᴴ * (K * (U * ρ * Uᴴ) * Kᴴ) * U := by
  dsimp only
  rw [fourierSyndromeBranch_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

open scoped Classical in
/-- A joint input supported in a single rotated coset returns to the
original basis with its complete coherence. An incompatible report is
the zero branch. -/
theorem fourierSyndromeBranch_on_coset (c : I → (ZMod p)ˣ)
    (C : AddSubgroup (I → ZMod p)) (e r : I → ZMod p)
    (ρ : Matrix (R × (I → ZMod p)) (R × (I → ZMod p)) ℂ)
    (hρ : let U := referenceWeightedFourier (R := R) c
      ∀ a b, (U * ρ * Uᴴ) a b ≠ 0 → a.2 - e ∈ C ∧ b.2 - e ∈ C) :
    fourierSyndromeBranch c C r * ρ * (fourierSyndromeBranch c C r)ᴴ =
      if r - e ∈ C then (Nat.card C : ℂ)⁻¹ • ρ else 0 := by
  classical
  let U := referenceWeightedFourier (R := R) c
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (referenceWeightedFourier_unitary c)
  rw [fourierSyndromeBranch_conjugation]
  change Uᴴ * (_ * (U * ρ * Uᴴ) * _) * U = _
  rw [syndromeBranch_on_coset Prod.snd C e r (U * ρ * Uᴴ) hρ]
  have hinverse : Uᴴ * (U * ρ * Uᴴ) * U = ρ := by
    calc
      _ = (Uᴴ * U) * ρ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  split_ifs <;>
    simp only [Matrix.mul_smul, Matrix.smul_mul, hinverse, Matrix.mul_zero, Matrix.zero_mul]

/-- The unconditional instrument has one index for each raw word. -/
noncomputable def fourierSyndromeReadout (c : I → (ZMod p)ˣ) (C : AddSubgroup (I → ZMod p)) :
    KrausFamily (R × (I → ZMod p)) (R × (I → ZMod p)) :=
  ⟨I → ZMod p, fourierSyndromeBranch c C⟩

theorem fourierSyndromeReadout_isTP (c : I → (ZMod p)ˣ) (C : AddSubgroup (I → ZMod p)) :
    (fourierSyndromeReadout (R := R) c C).IsTP := by
  let U := referenceWeightedFourier (R := R) c
  let K := syndromeReadout (Prod.snd : R × (I → ZMod p) → I → ZMod p) C
  have hUn := referenceWeightedFourier_unitary (R := R) c
  have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUn
  rw [KrausFamily.isTP_iff_effect_eq_one]
  change ∑ r : I → ZMod p, (fourierSyndromeBranch c C r)ᴴ * fourierSyndromeBranch c C r = 1
  calc
    _ = Uᴴ * K.effect * U := by
      rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [fourierSyndromeBranch_eq]
      change (Uᴴ * K.op r * U)ᴴ * (Uᴴ * K.op r * U) = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        _ = Uᴴ * (K.op r)ᴴ * (U * Uᴴ) * K.op r * U := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [KrausFamily.isTP_iff_effect_eq_one.mp (syndromeReadout_isTP Prod.snd C),
        Matrix.mul_one]
      exact Matrix.mem_unitaryGroup_iff'.mp hUn

theorem partialTrace_coherentFourierSyndromeOp (c : I → (ZMod p)ˣ)
    (C : AddSubgroup (I → ZMod p)) (ρ : Matrix (R × (I → ZMod p)) (R × (I → ZMod p)) ℂ) :
    Matrix.partialTraceRight
        (coherentFourierSyndromeOp c C * ρ * (coherentFourierSyndromeOp c C)ᴴ) =
      (fourierSyndromeReadout c C).map ρ := by
  rw [← KrausFamily.map_traceRight, KrausFamily.map_apply, KrausFamily.map_apply]
  simp only [fourierSyndromeReadout, fourierSyndromeBranch, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]
  rfl

end PhaseSyndrome

end FTQCLean.AharonovBenOr

end

/-!
## The Fourier transform of a Pauli-faulted syndrome cat

This is the Fourier part of the polynomial-code correction procedure of
Aharonov–Ben-Or (extended preprint §5.1.3). The Fourier kernel is the
product of the native positive-exponent qudit Fourier entries. The
calculation retains the phase at each raw word, not just its probability.
-/

section

open Matrix BigOperators
open QuditPauli
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

variable {I : Type} [Fintype I] (p : ℕ) [Fact p.Prime]

/-- The real positive normalization factor of the native one-dit Fourier. -/
noncomputable def catFourierScale : ℂ := ((Real.sqrt p : ℝ) : ℂ)⁻¹

/-- Transversal application of the native Fourier in the shared word basis. -/
noncomputable def catWordFourier : Matrix (I → ZMod p) (I → ZMod p) ℂ :=
  fun y x => ∏ i : I, Qudit.fourier p (y i) (x i)

omit [Fintype I] in
private theorem catPhase_sum (s : Finset I) (f : I → ZMod p) :
    (∏ i ∈ s, phaseChar p (f i)) = phaseChar p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, AddChar.map_add_eq_mul]

theorem catWordFourier_apply (y x : I → ZMod p) :
    catWordFourier p y x =
      catFourierScale p ^ Fintype.card I * phaseChar p (∑ i : I, y i * x i) := by
  change (∏ i : I, catFourierScale p * phaseChar p (y i * x i)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, catPhase_sum]

/-- Translate the constant word labelled by the original cat coordinate. -/
def catShiftLine (u : I → ZMod p) (a : ZMod p) : I → ZMod p :=
  fun i => a + u i

open scoped Classical in
/-- Uniform diagonal cat amplitudes after a Pauli translation and phase.
The phase is evaluated before shifting. -/
noncomputable def preFourierSyndromeCat (u v : I → ZMod p) (x : I → ZMod p) : ℂ :=
  ∑ a : ZMod p, if x = catShiftLine p u a then
    catFourierScale p * phaseChar p ((∑ i : I, v i) * a)
  else 0

/-- The faulted cat is the actual word phase followed by the word
translation on the uniform diagonal cat. In particular its phase acts
on the input word, not the already shifted word. -/
theorem preFourierSyndromeCat_pauli [DecidableEq I] (u v : I → ZMod p) :
    preFourierSyndromeCat p u v =
      (forwardMatrix (Equiv.addRight u)) *ᵥ
        ((Matrix.diagonal fun x : I → ZMod p => phaseChar p (∑ i : I, v i * x i)) *ᵥ
          preFourierSyndromeCat p 0 0) := by
  classical
  funext x
  rw [forwardMatrix_mulVec]
  simp only [Equiv.addRight_symm_apply, ← sub_eq_add_neg]
  rw [Matrix.mulVec_diagonal]
  simp only [preFourierSyndromeCat, Pi.zero_apply, Finset.sum_const_zero, zero_mul,
    AddChar.map_zero_eq_one, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hx : x - u = catShiftLine p 0 a ↔ x = catShiftLine p u a := by
    constructor
    · intro he
      funext i
      have hi := congrFun he i
      change x i - u i = a + 0 at hi
      exact sub_eq_iff_eq_add.mp (hi.trans (add_zero _))
    · intro he
      funext i
      have hi := congrFun he i
      change x i = a + u i at hi
      change x i - u i = a + 0
      rw [hi, add_sub_cancel_right, add_zero]
  by_cases ha : x = catShiftLine p u a
  · have hb := hx.mpr ha
    rw [ite_eq_left ha, ite_eq_left hb, hb]
    simp only [catShiftLine, Pi.zero_apply, add_zero, ← Finset.sum_mul]
    exact mul_comm _ _
  · simp [ha, mt hx.mp ha]

/-- The common amplitude of the Fourier image on its supporting affine
space, expressed in the exact normalization of the native entries. -/
noncomputable def catFourierOutputScale : ℂ :=
  catFourierScale p ^ Fintype.card I * catFourierScale p * (p : ℂ)

/-- Split a word into its zero-sum component and its total sum. One
distinguished leg supplies a section for the sum functional. -/
noncomputable def zeroSumCatSplit [DecidableEq I] (j : I) :
    (I → ZMod p) ≃ zeroSumSyndromeTarget (I := I) p × ZMod p where
  toFun x := (⟨x - Pi.single j (∑ i : I, x i), by
    rw [mem_zeroSumSyndromeTarget]
    simp [Finset.sum_sub_distrib]⟩, ∑ i : I, x i)
  invFun x := x.1.val + Pi.single j x.2
  left_inv x := sub_add_cancel _ _
  right_inv x := by
    obtain ⟨⟨x, hx⟩, a⟩ := x
    have hs := (mem_zeroSumSyndromeTarget p x).mp hx
    have ht : (∑ i : I, (x + Pi.single (M := fun _ : I => ZMod p) j a) i) = a := by
      simp [Finset.sum_add_distrib, hs]
    refine Prod.ext (Subtype.ext ?_) ht
    change x + Pi.single j a -
      Pi.single j (∑ i : I, (x + Pi.single (M := fun _ : I => ZMod p) j a) i) = x
    rw [ht, add_sub_cancel_right]

/-- At every nonempty block length the amplitude computed from the
transversal Fourier is exactly the normalized zero-sum target amplitude. -/
theorem catFourierOutputScale_eq_syndromeAmplitude (j : I) :
    catFourierOutputScale (I := I) p =
      syndromeAmplitude (zeroSumSyndromeTarget (I := I) p) := by
  classical
  let C := zeroSumSyndromeTarget (I := I) p
  let : Fintype C := Fintype.ofFinite C
  have hc : Fintype.card C * p = p ^ Fintype.card I := by
    have h := (Fintype.card_congr (zeroSumCatSplit p j)).symm
    simpa [C, Fintype.card_fun, Fintype.card_prod] using h
  have hcR : (Fintype.card C : ℝ) * (p : ℝ) = (p : ℝ) ^ Fintype.card I := by
    exact_mod_cast hc
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hC : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt (n : ℕ) : Real.sqrt ((p : ℝ) ^ n) = Real.sqrt p ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hp.le _), ih, pow_succ]
  have hs : Real.sqrt p ^ Fintype.card I =
      Real.sqrt (Fintype.card C) * Real.sqrt p := by
    rw [← hsqrt, ← hcR, Real.sqrt_mul hC.le]
  have hs' : ((Real.sqrt p : ℝ) : ℂ) ^ Fintype.card I =
      ((Real.sqrt (Fintype.card C) : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) := by
    exact_mod_cast hs
  have hp' : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  have hpne : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  have hcne : ((Real.sqrt (Fintype.card C) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hC).ne'
  change catFourierOutputScale (I := I) p = syndromeAmplitude C
  rw [catFourierOutputScale, catFourierScale, inv_pow, hs',
    syndromeAmplitude, Complex.ofReal_inv, Nat.card_eq_fintype_card, ← hp']
  field_simp

theorem catWordFourier_mulVec_preCat [DecidableEq I] (u v y : I → ZMod p) :
    (catWordFourier p *ᵥ preFourierSyndromeCat p u v) y =
      if (∑ i : I, y i) + (∑ i : I, v i) = 0 then
        catFourierOutputScale (I := I) p * phaseChar p (∑ i : I, u i * y i)
      else 0 := by
  classical
  have hexp (a : ZMod p) :
      (∑ i : I, y i * (a + u i)) + (∑ i : I, v i) * a =
        (∑ i : I, u i * y i) + ((∑ i : I, y i) + (∑ i : I, v i)) * a := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, add_mul]
    rw [show (∑ i : I, y i * u i) = ∑ i : I, u i * y i by
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
    abel
  calc
    _ = ∑ a : ZMod p, catWordFourier p y (catShiftLine p u a) *
            (catFourierScale p * phaseChar p ((∑ i : I, v i) * a)) := by
      simp only [Matrix.mulVec, dotProduct, preFourierSyndromeCat, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp [mul_ite]
    _ = (catFourierScale p ^ Fintype.card I * catFourierScale p *
          phaseChar p (∑ i : I, u i * y i)) *
          ∑ a : ZMod p, phaseChar p (((∑ i : I, y i) + (∑ i : I, v i)) * a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [catWordFourier_apply]
      simp only [catShiftLine]
      rw [show catFourierScale p ^ Fintype.card I *
          phaseChar p (∑ i : I, y i * (a + u i)) *
          (catFourierScale p * phaseChar p ((∑ i : I, v i) * a)) =
          (catFourierScale p ^ Fintype.card I * catFourierScale p) *
            (phaseChar p (∑ i : I, y i * (a + u i)) *
              phaseChar p ((∑ i : I, v i) * a)) by ring]
      rw [← AddChar.map_add_eq_mul, hexp, AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [sum_phaseChar_mul]
      by_cases hy : (∑ i : I, y i) + (∑ i : I, v i) = 0
      · simp only [hy, ite_true, catFourierOutputScale]
        ring
      · simp [hy]

/-- Exact clean-cat transformation from the constant line (paper Eq. 5.3)
to the normalized zero-sum target (paper Eq. 5.4). -/
theorem catWordFourier_clean [DecidableEq I] (j : I) :
    catWordFourier p *ᵥ preFourierSyndromeCat p (0 : I → ZMod p) 0 =
      syndromeTarget (zeroSumSyndromeTarget (I := I) p) := by
  funext y
  rw [catWordFourier_mulVec_preCat, catFourierOutputScale_eq_syndromeAmplitude p j]
  simp [syndromeTarget, AddChar.map_zero_eq_one]

private theorem cat_forward_mul_apply {B D : Type} [DecidableEq B] [Fintype B]
    (e : B ≃ B) (M : Matrix B D ℂ) (i : B) (j : D) :
    (forwardMatrix e * M) i j = M (e.symm i) j := by
  change (forwardMatrix e).mulVec (fun k => M k j) i = _
  rw [forwardMatrix_mulVec]

/-- The coherent physical weighted row, preceded by the transversal Fourier
of the faulted cat and followed by a target translation. The full target is
still present, with its input-dependent phases. -/
noncomputable def fourierSyndromeCatRow [DecidableEq I] (R : Type)
    [Fintype R] [DecidableEq R] (h u v δ : I → ZMod p) :
    Matrix ((R × (I → ZMod p)) × (I → ZMod p)) (R × (I → ZMod p)) ℂ :=
  forwardMatrix ((Equiv.refl (R × (I → ZMod p))).prodCongr (Equiv.addRight δ)) *
    (weightedSyndromeSumWithReference p h R *
      (KrausFamily.attach (R × (I → ZMod p))
        (fun _ : Unit => catWordFourier p *ᵥ preFourierSyndromeCat p u v)).op ())

theorem fourierSyndromeCatRow_pullback [DecidableEq I] (R : Type)
    [Fintype R] [DecidableEq R] (h u v δ r : I → ZMod p)
    (a b : R × (I → ZMod p)) :
    fourierSyndromeCatRow p R h u v δ (a, r) b =
      if a = b then
        (catWordFourier p *ᵥ preFourierSyndromeCat p u v)
          (r - δ - weightedSyndromeWord p h a.2)
      else 0 := by
  classical
  rw [fourierSyndromeCatRow, weightedSyndromeSumWithReference_eq]
  simp only [cat_forward_mul_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.addRight_symm_apply, ← sub_eq_add_neg,
    controlledAdd_symm_apply, Function.comp_apply]
  rfl

/-- The fault-free coherent row is exactly the existing subgroup-target
syndrome isometry, without a relative scalar between the two models. -/
theorem fourierSyndromeCatRow_clean [DecidableEq I] (R : Type)
    [Fintype R] [DecidableEq R] (j : I) (h : I → ZMod p) :
    fourierSyndromeCatRow p R h 0 0 0 =
      coherentSyndromeOp
        (weightedSyndromeWord p h ∘ (Prod.snd : R × (I → ZMod p) → I → ZMod p))
        (zeroSumSyndromeTarget (I := I) p) := by
  ext ⟨a, r⟩ b
  rw [fourierSyndromeCatRow_pullback, catWordFourier_clean p j, coherentSyndromeOp_apply]
  simp [Function.comp_apply]

/-- Slice a raw target label for analysis. This does not impose a
measurement or a dephasing at an intermediate step of the coherent row. -/
noncomputable def fourierSyndromeCatLeaf [DecidableEq I] (R : Type)
    [Fintype R] [DecidableEq R] (h u v δ r : I → ZMod p) :
    Matrix (R × (I → ZMod p)) (R × (I → ZMod p)) ℂ :=
  (KrausFamily.traceRight (R × (I → ZMod p)) (I → ZMod p)).op r *
    fourierSyndromeCatRow p R h u v δ

theorem fourierSyndromeCatLeaf_pullback [DecidableEq I] (R : Type)
    [Fintype R] [DecidableEq R] (h u v δ r : I → ZMod p)
    (a b : R × (I → ZMod p)) :
    fourierSyndromeCatLeaf p R h u v δ r a b =
      if a = b then
        (catWordFourier p *ᵥ preFourierSyndromeCat p u v)
          (r - δ - weightedSyndromeWord p h a.2)
      else 0 := by
  rw [fourierSyndromeCatLeaf, KrausFamily.traceRight_op,
    Matrix.conjTranspose_basisInclusion_mul_apply, fourierSyndromeCatRow_pullback]
  rfl

/-- Each component contributes both the record phase and the induced
data phase. The record phase cannot be removed before interfering
different Pauli histories or processing the full raw tape. -/
theorem fourierSyndromeCatRow_apply [DecidableEq I] (R : Type)
    [Fintype R] [DecidableEq R] (h u v δ r : I → ZMod p)
    (a b : R × (I → ZMod p)) :
    fourierSyndromeCatRow p R h u v δ (a, r) b =
      if a = b ∧ (∑ i : I, r i) =
          (∑ i : I, h i * a.2 i) - (∑ i : I, v i) + (∑ i : I, δ i) then
        catFourierOutputScale (I := I) p *
          phaseChar p (∑ i : I, u i * (r i - δ i)) *
          phaseChar p (∑ i : I, -(h i * u i) * a.2 i)
      else 0 := by
  rw [fourierSyndromeCatRow_pullback]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, catWordFourier_mulVec_preCat]
    have hsum : (∑ i : I, (r - δ - weightedSyndromeWord p h a.2) i) + (∑ i : I, v i) =
        (∑ i : I, r i) - ((∑ i : I, h i * a.2 i) - (∑ i : I, v i) + (∑ i : I, δ i)) := by
      simp only [Pi.sub_apply, weightedSyndromeWord, Finset.sum_sub_distrib]
      abel
    have hphase : (∑ i : I, u i * (r - δ - weightedSyndromeWord p h a.2) i) =
        (∑ i : I, u i * (r i - δ i)) + (∑ i : I, -(h i * u i) * a.2 i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply, weightedSyndromeWord]
      ring
    simp only [hsum, sub_eq_zero, eq_self, true_and, hphase, AddChar.map_add_eq_mul, mul_assoc]
  · simp [hab]

/-- The basis slice agrees with the full coherent formula. -/
theorem fourierSyndromeCatLeaf_apply [DecidableEq I] (R : Type)
    [Fintype R] [DecidableEq R] (h u v δ r : I → ZMod p)
    (a b : R × (I → ZMod p)) :
    fourierSyndromeCatLeaf p R h u v δ r a b =
      if a = b ∧ (∑ i : I, r i) =
          (∑ i : I, h i * a.2 i) - (∑ i : I, v i) + (∑ i : I, δ i) then
        catFourierOutputScale (I := I) p *
          phaseChar p (∑ i : I, u i * (r i - δ i)) *
          phaseChar p (∑ i : I, -(h i * u i) * a.2 i)
      else 0 := by
  rw [fourierSyndromeCatLeaf, KrausFamily.traceRight_op,
    Matrix.conjTranspose_basisInclusion_mul_apply, fourierSyndromeCatRow_apply]
  rfl

end FTQCLean.AharonovBenOr

end
