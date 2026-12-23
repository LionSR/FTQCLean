/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialSyndromeCircuit

/-!
# The Fourier transform of a Pauli-faulted syndrome cat

This is the Fourier part of the polynomial-code correction procedure of
Aharonov–Ben-Or (extended preprint §5.1.3). The Fourier kernel is the
product of the native positive-exponent qudit Fourier entries. The
calculation retains the phase at each raw word, not just its probability.
-/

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
