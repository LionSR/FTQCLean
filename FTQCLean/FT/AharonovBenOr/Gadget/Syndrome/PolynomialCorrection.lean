/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Decoding
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.DegreeReduction

/-!
# Ideal correction of the polynomial code

Coherent correction from polynomial syndromes, its range on arbitrary inputs, and the ideal Toffoli
gate.
-/

/-!
## Ideal coherent correction from polynomial-code syndromes

The minimum-weight decoder is fixed on each syndrome. Its reversible
feedback subtracts the chosen error from the data and keeps the raw
target word. This verifies the ideal channel on correctable inputs,
using supplied ancillas and an ideal reversible feedback permutation.
-/

section

open scoped Matrix Kronecker
open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Word" => (I → ZMod p)

/-- A check matrix with one row for each dual word. This choice suffices
for the ideal decoder and is independent of the raw readout word. -/
def correctionCheck (C : LinearCode (ZMod p) I) : Matrix C.dual I (ZMod p) :=
  Matrix.of fun x i => x.val i

omit [DecidableEq I] in
theorem correctionCheck_code (C : LinearCode (ZMod p) I) :
    LinearCode.ofCheck (correctionCheck C) = C := by
  ext x
  have h : x ∈ C ↔ ∀ y ∈ C.dual, y ⬝ᵥ x = 0 := by
    calc
      x ∈ C ↔ x ∈ C.dual.dual := by rw [LinearCode.dual_dual]
      _ ↔ _ := LinearCode.mem_dual
  rw [LinearCode.mem_ofCheck, h]
  exact ⟨fun he y hy => congrFun he ⟨y, hy⟩, fun he => funext fun y => he y y.property⟩

/-- The same raw coset always selects the same minimum-weight word,
including a fixed choice in case of a tie outside the correction radius. -/
noncomputable def correctionLeader (C : LinearCode (ZMod p) I) (r : Word) : Word :=
  LinearCode.minWeightDecoder (correctionCheck C) (correctionCheck C *ᵥ r)

omit [DecidableEq I] in
theorem correctionLeader_same_coset (C : LinearCode (ZMod p) I) (r : Word) :
    r - correctionLeader C r ∈ C := by
  have h : r - correctionLeader C r ∈ LinearCode.ofCheck (correctionCheck C) :=
    LinearCode.sub_mem_ofCheck_iff.mpr (LinearCode.mulVec_minWeightDecoder ⟨r, rfl⟩).symm
  rwa [correctionCheck_code] at h

omit [DecidableEq I] in
theorem correctionLeader_eq_error (C : LinearCode (ZMod p) I) (r e : Word)
    (hr : r - e ∈ C)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Word)) :
    correctionLeader C r = e := by
  have hr' : correctionCheck C *ᵥ r = correctionCheck C *ᵥ e := by
    rwa [← correctionCheck_code C, LinearCode.sub_mem_ofCheck_iff] at hr
  have he' : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (LinearCode.ofCheck (correctionCheck C) : Set Word) := by
    rwa [correctionCheck_code]
  rw [correctionLeader, hr']
  exact LinearCode.isSyndromeDecoder_minWeightDecoder (correctionCheck C) he' e
    (show hammingNorm e ≤ hammingNorm e from le_rfl)

omit [DecidableEq I] in
theorem reedSolomon_correctable_radius (α : Word) (hα : Function.Injective α)
    {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I)
    {e : Word} (he : 2 * hammingNorm e ≤ Fintype.card I - k) :
    ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α k : Set Word) := by
  have h := minDist_reedSolomon hα hk hkm
  have hle : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) + (k : ℕ∞) ≤ Fintype.card I + 1 := by
    exact_mod_cast (show 2 * hammingNorm e + 1 + k ≤ Fintype.card I + 1 by omega)
  exact (ENat.add_le_add_iff_right (by simp : (k : ℕ∞) ≠ ⊤)).mp (h ▸ hle)

section Feedback

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The data and reference stay in their original register order. Subtract
the selected leader, controlled by the retained raw word. -/
noncomputable def correctionFeedback (C : LinearCode (ZMod p) I) :
    Equiv.Perm ((R × Word) × Word) where
  toFun s := ((s.1.1, s.1.2 - correctionLeader C s.2), s.2)
  invFun s := ((s.1.1, s.1.2 + correctionLeader C s.2), s.2)
  left_inv s := by rcases s with ⟨⟨r, x⟩, u⟩; simp
  right_inv s := by rcases s with ⟨⟨r, x⟩, u⟩; simp

/-- An incoming dit-flip translates only the data word. -/
def dataTranslation (e : Word) : Equiv.Perm (R × Word) :=
  (Equiv.refl R).prodCongr (Equiv.addRight e)

/-- The coherent SUM half-round followed by reversible correction. -/
noncomputable def coherentDitCorrection (C : LinearCode (ZMod p) I) :
    Matrix ((R × Word) × Word) (R × Word) ℂ :=
  forwardMatrix (correctionFeedback C) * coherentSyndromeOp Prod.snd C.toAddSubgroup

/-- Physical composition with a specified fresh target ket. -/
noncomputable def coherentDitCorrectionFromTarget (C : LinearCode (ZMod p) I)
    (target : Word → ℂ) : Matrix ((R × Word) × Word) (R × Word) ℂ :=
  let V : Matrix ((R × Word) × Word) (R × Word) ℂ :=
    syndromeSumWithReference p R *
      (KrausFamily.attach (R × Word) (fun _ : Unit => target)).op ()
  forwardMatrix (correctionFeedback C) * V

theorem coherentDitCorrection_eq_circuit (C : LinearCode (ZMod p) I) :
    coherentDitCorrection (R := R) C =
      coherentDitCorrectionFromTarget C (syndromeTarget C.toAddSubgroup) := by
  rw [coherentDitCorrection, coherentSyndromeOp_eq_circuit]
  rfl

open scoped Classical in
private theorem sumHalfRound_apply (C : LinearCode (ZMod p) I) (ψ : R × Word → ℂ)
    (z : R × Word) (raw : Word) :
    (coherentSyndromeOp Prod.snd C.toAddSubgroup).mulVec ψ (z, raw) =
      syndromeTarget C.toAddSubgroup (raw - z.2) * ψ z := by
  change (∑ x, coherentSyndromeOp Prod.snd C.toAddSubgroup (z, raw) x * ψ x) = _
  simp only [coherentSyndromeOp_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The corrected joint data and reference factor from the raw target,
whose word is uniform on the actual error coset. -/
theorem coherentDitCorrection_recovers (C : LinearCode (ZMod p) I)
    (e : Word) (ψ : R × Word → ℂ) (hψ : ∀ z, ψ z ≠ 0 → z.2 ∈ C)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Word)) :
    (coherentDitCorrection C).mulVec ((forwardMatrix (dataTranslation e)).mulVec ψ) =
      fun s => ψ s.1 * syndromeTarget C.toAddSubgroup (s.2 - e) := by
  classical
  funext ⟨⟨r, x⟩, raw⟩
  rw [coherentDitCorrection, ← Matrix.mulVec_mulVec, forwardMatrix_mulVec]
  let δ := correctionLeader C raw
  change (coherentSyndromeOp Prod.snd C.toAddSubgroup).mulVec
    ((forwardMatrix (dataTranslation e)).mulVec ψ) ((r, x + δ), raw) = _
  rw [sumHalfRound_apply, forwardMatrix_mulVec]
  simp only [dataTranslation, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    Equiv.addRight_symm_apply, ← sub_eq_add_neg]
  change syndromeTarget C.toAddSubgroup (raw - (x + δ)) * ψ (r, x + δ - e) =
    ψ (r, x) * syndromeTarget C.toAddSubgroup (raw - e)
  by_cases hh : raw - e ∈ C
  · have hδ : δ = e := correctionLeader_eq_error C raw e hh he
    rw [hδ, add_sub_cancel_right, mul_comm]
    by_cases hψ0 : ψ (r, x) = 0
    · simp [hψ0]
    · have hx := hψ (r, x) hψ0
      have hm : raw - (x + e) ∈ C := by
        rw [show raw - (x + e) = (raw - e) - x by abel]
        exact C.sub_mem hh hx
      simp [syndromeTarget, show raw - e ∈ C.toAddSubgroup from hh,
        show raw - (x + e) ∈ C.toAddSubgroup from hm]
  · rw [show syndromeTarget C.toAddSubgroup (raw - e) = 0 from
      ite_eq_right (show raw - e ∉ C.toAddSubgroup from hh), mul_zero]
    by_cases hψ0 : ψ (r, x + δ - e) = 0
    · rw [hψ0, mul_zero]
    · have hx := hψ (r, x + δ - e) hψ0
      have hm : raw - (x + δ) ∉ C := by
        intro hn
        exact hh ((show raw - (x + δ) + (x + δ - e) = raw - e by abel) ▸ C.add_mem hn hx)
      rw [show syndromeTarget C.toAddSubgroup (raw - (x + δ)) = 0 from
        ite_eq_right (show raw - (x + δ) ∉ C.toAddSubgroup from hm), zero_mul]

/-- An incoming phase error on data alone. -/
noncomputable def referencePhaseError (z : Word) : Matrix (R × Word) (R × Word) ℂ :=
  (1 : Matrix R R ℂ) ⊗ₖ syndromePhaseError p z

omit [DecidableEq I] [Fintype R] in
private theorem dataTranslation_matrix (e : Word) :
    forwardMatrix (dataTranslation (R := R) e) =
      (1 : Matrix R R ℂ) ⊗ₖ forwardMatrix (Equiv.addRight e) := by
  ext ⟨r, x⟩ ⟨s, y⟩
  simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Matrix.kronecker_apply,
    Matrix.one_apply, dataTranslation, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply]
  by_cases h : r = s <;> simp [h, eq_comm]

/-- Positive Fourier turns the phase error into the signed, weighted shift
with the reference untouched. -/
theorem referenceWeightedFourier_phaseError (c : I → (ZMod p)ˣ) (z : Word) :
    referenceWeightedFourier (R := R) c * referencePhaseError z =
      forwardMatrix (dataTranslation (weightedFourierPhaseShift p c z)) *
        referenceWeightedFourier c := by
  rw [referenceWeightedFourier, referencePhaseError, dataTranslation_matrix,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    weightedFourierCircuit_phaseError]

/-- The phase correction uses the same physical SUM and feedback in
the rotated basis. The inverse rotation acts on the data only. -/
noncomputable def coherentPhaseCorrection (c : I → (ZMod p)ˣ) (C : LinearCode (ZMod p) I) :
    Matrix ((R × Word) × Word) (R × Word) ℂ :=
  (referenceWeightedInverseFourier (R := R) c ⊗ₖ (1 : Matrix Word Word ℂ)) *
    coherentDitCorrection C * referenceWeightedFourier c

theorem coherentPhaseCorrection_recovers (c : I → (ZMod p)ˣ) (C : LinearCode (ZMod p) I)
    (z : Word) (ψ : R × Word → ℂ)
    (hψ : ∀ w, (referenceWeightedFourier c).mulVec ψ w ≠ 0 → w.2 ∈ C)
    (he : ((2 * hammingNorm (weightedFourierPhaseShift p c z) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set Word)) :
    (coherentPhaseCorrection c C).mulVec ((referencePhaseError z).mulVec ψ) =
      fun s => ψ s.1 * syndromeTarget C.toAddSubgroup
        (s.2 - weightedFourierPhaseShift p c z) := by
  let U := referenceWeightedFourier (R := R) c
  let κ := fun raw => syndromeTarget C.toAddSubgroup (raw - weightedFourierPhaseShift p c z)
  have hrot : U.mulVec ((referencePhaseError z).mulVec ψ) =
      (forwardMatrix (dataTranslation (weightedFourierPhaseShift p c z))).mulVec (U.mulVec ψ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, referenceWeightedFourier_phaseError]
  unfold coherentPhaseCorrection
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrot,
    coherentDitCorrection_recovers C _ (U.mulVec ψ) hψ he]
  funext ⟨a, raw⟩
  rw [Matrix.kronecker_one_mulVec_apply, ← referenceWeightedFourier_adjoint]
  change (Uᴴ.mulVec (fun a' => U.mulVec ψ a' * κ raw)) a = ψ a * κ raw
  have hs : (fun a' => U.mulVec ψ a' * κ raw) = κ raw • U.mulVec ψ :=
    funext fun a' => mul_comm _ _
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (referenceWeightedFourier_unitary c)
  rw [hs, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  exact mul_comm _ _

private theorem referenceMatrix_mulVec (B : Matrix Word Word ℂ) (ψ : R × Word → ℂ)
    (r : R) (w : Word) :
    ((1 : Matrix R R ℂ) ⊗ₖ B).mulVec ψ (r, w) = B.mulVec (fun x => ψ (r, x)) w := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem phaseError_mulVec_support (C : LinearCode (ZMod p) I)
    (z : Word) (ψ : R × Word → ℂ) (hψ : ∀ w, ψ w ≠ 0 → w.2 ∈ C) :
    ∀ w, (referencePhaseError z).mulVec ψ w ≠ 0 → w.2 ∈ C := by
  rintro ⟨r, w⟩ h
  apply hψ (r, w)
  rw [referencePhaseError, referenceMatrix_mulVec, syndromePhaseError,
    Matrix.mulVec_diagonal] at h
  exact right_ne_zero_of_mul h

omit [DecidableEq I] in
theorem hammingNorm_weightedFourierPhaseShift (c : I → (ZMod p)ˣ) (z : Word) :
    hammingNorm (weightedFourierPhaseShift p c z) = hammingNorm z := by
  unfold hammingNorm
  congr 1
  ext i
  simp [weightedFourierPhaseShift, div_eq_zero_iff]

/-- Compose both corrections. The phase target is the inner raw register
and the earlier dit target remains the outer record. -/
noncomputable def coherentPolynomialCorrection (c : I → (ZMod p)ˣ)
    (C D : LinearCode (ZMod p) I) :
    Matrix (((R × Word) × Word) × Word) (R × Word) ℂ :=
  (coherentPhaseCorrection (R := R) c D ⊗ₖ (1 : Matrix Word Word ℂ)) *
    coherentDitCorrection C

private theorem rectangular_record_mulVec {A B E : Type} [Fintype A] [Fintype E] [DecidableEq E]
    (K : Matrix B A ℂ) (ψ : A × E → ℂ) (b : B) (r : E) :
    ((K ⊗ₖ (1 : Matrix E E ℂ)).mulVec ψ) (b, r) = K.mulVec (fun a => ψ (a, r)) b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The actual two targets are obtained by rotating the supplied
complementary-degree zero-label states. -/
theorem coherentPolynomialCorrection_eq_prepared (α : Word) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) :
    let c := polynomialFourierWeights p α hα hα₀
    let F := (weightedFourierCircuit p c).op
    let X := coherentDitCorrectionFromTarget (R := R) (reedSolomon α (d + 1))
      (F.mulVec (polynomialLabelKet α hα₀ (2 * d) 0))
    let Z := coherentDitCorrectionFromTarget (R := R) (reedSolomon α (2 * d + 1))
      (F.mulVec (polynomialLabelKet α hα₀ d 0))
    let Z' := (referenceWeightedInverseFourier (R := R) c ⊗ₖ (1 : Matrix Word Word ℂ)) *
      Z * referenceWeightedFourier c
    coherentPolynomialCorrection (R := R) c (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1)) =
      (Z' ⊗ₖ (1 : Matrix Word Word ℂ)) * X := by
  dsimp only
  rw [polynomialFourier_zeroLabel_twiceDegree_eq_target α hα hα₀ hm,
    polynomialFourier_zeroLabel_eq_twiceDegree_target α hα hα₀ hm, coherentPolynomialCorrection,
    coherentPhaseCorrection, coherentDitCorrection_eq_circuit, coherentDitCorrection_eq_circuit]

/-- Both syndrome records remain coherent until the output. The joint data
and reference are restored for an incoming phase followed by a dit shift. -/
theorem coherentPolynomialCorrection_recovers (c : I → (ZMod p)ˣ) (C D : LinearCode (ZMod p) I)
    (e z : Word) (ψ : R × Word → ℂ)
    (hψ : ∀ w, ψ w ≠ 0 → w.2 ∈ C)
    (hF : ∀ w, (referenceWeightedFourier c).mulVec ψ w ≠ 0 → w.2 ∈ D)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Word))
    (hz : ((2 * hammingNorm (weightedFourierPhaseShift p c z) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (D : Set Word)) :
    (coherentPolynomialCorrection c C D).mulVec
        ((forwardMatrix (dataTranslation e)).mulVec ((referencePhaseError z).mulVec ψ)) =
      fun out => (ψ out.1.1 * syndromeTarget D.toAddSubgroup
        (out.1.2 - weightedFourierPhaseShift p c z)) * syndromeTarget C.toAddSubgroup (out.2 - e) :=
  by
    rw [coherentPolynomialCorrection, ← Matrix.mulVec_mulVec,
      coherentDitCorrection_recovers C e _ (phaseError_mulVec_support C z ψ hψ) he]
    funext ⟨⟨a, rz⟩, rx⟩
    rw [rectangular_record_mulVec]
    let bx := syndromeTarget C.toAddSubgroup (rx - e)
    have hslice :
        (fun a' => (referencePhaseError z).mulVec ψ a' * bx) =
          bx • (referencePhaseError z).mulVec ψ := funext fun a' => mul_comm _ _
    change (coherentPhaseCorrection c D).mulVec
      (fun a' => (referencePhaseError z).mulVec ψ a' * bx) (a, rz) = _
    rw [hslice, Matrix.mulVec_smul, coherentPhaseCorrection_recovers c D z ψ hF hz]
    exact mul_comm _ _

/-- Encode the logical qudit with an arbitrary untouched reference, using
the polynomial fibers verified in the Fourier conversion. -/
noncomputable def polynomialJointKet (α : Word) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × ZMod p → ℂ) : R × Word → ℂ :=
  fun s => ∑ a : ZMod p, ψ (s.1, a) * polynomialLabelKet α hα₀ d a s.2

omit [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] in
/-- Encoded logical/reference amplitudes are supported on the polynomial evaluation code. -/
theorem polynomialJointKet_support (α : Word) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × ZMod p → ℂ) :
    ∀ w, polynomialJointKet α hα₀ d ψ w ≠ 0 → w.2 ∈ reedSolomon α (d + 1) := by
  intro w h
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro a _
  have ha : w.2 - (fun _ => a) ∉ zeroLabelCode α hα₀ d := by
    intro hh
    obtain ⟨f, hf⟩ := (mem_polynomialLabelFiber_iff α hα₀ d a w.2).mp hh
    apply hn
    exact mem_reedSolomon.mpr ⟨f.poly,
      (Polynomial.degree_le_of_natDegree_le f.natDegree_le).trans_lt
        (by exact_mod_cast Nat.lt_succ_self d), hf⟩
  rw [polynomialLabelKet, syndromeTarget, ite_eq_right
    (show w.2 - (fun _ => a) ∉ (zeroLabelCode α hα₀ d).toAddSubgroup from ha), mul_zero]

private theorem polynomialJointKet_rotated_support (α : Word) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (ψ : R × ZMod p → ℂ) :
    ∀ w, (referenceWeightedFourier (polynomialFourierWeights p α hα hα₀)).mulVec
      (polynomialJointKet α hα₀ d ψ) w ≠ 0 →
        w.2 ∈ reedSolomon α (Fintype.card I - d) := by
  rintro ⟨r, x⟩ h
  by_contra hx
  apply h
  rw [referenceWeightedFourier, referenceMatrix_mulVec]
  have hsum :
      (fun y => polynomialJointKet α hα₀ d ψ (r, y)) =
        ∑ a : ZMod p, ψ (r, a) • polynomialLabelKet α hα₀ d a := by
    funext y
    simp only [polynomialJointKet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum, Matrix.mulVec_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [Matrix.mulVec_smul, Pi.smul_apply, polynomialFourier_labelKet_apply α hα hα₀ hd,
    ite_eq_right hx, smul_zero]

/-- At the published block length, both half-rounds restore an arbitrary
encoded logical/reference vector. The dit and phase weights have their
respective linear-code radii. -/
theorem coherentPolynomialCorrection_encoded (α : Word) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (e z : Word) (ψ : R × ZMod p → ℂ)
    (he : 2 * hammingNorm e ≤ 2 * d) (hz : 2 * hammingNorm z ≤ d) :
    let c := polynomialFourierWeights p α hα hα₀
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let v := polynomialJointKet α hα₀ d ψ
    (coherentPolynomialCorrection c C D).mulVec
        ((forwardMatrix (dataTranslation e)).mulVec ((referencePhaseError z).mulVec v)) =
      fun out => (v out.1.1 * syndromeTarget D.toAddSubgroup
        (out.1.2 - weightedFourierPhaseShift p c z)) *
        syndromeTarget C.toAddSubgroup (out.2 - e) := by
  dsimp only
  apply coherentPolynomialCorrection_recovers
  · exact polynomialJointKet_support α hα₀ d ψ
  · simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomialJointKet_rotated_support α hα hα₀ (d := d) (by omega) ψ
  · exact reedSolomon_correctable_radius α hα (by omega) (by omega) (by omega)
  · rw [hammingNorm_weightedFourierPhaseShift]
    exact reedSolomon_correctable_radius α hα (by omega) (by omega) (by omega)

private theorem partialTrace_productKet {A E : Type} [Fintype E]
    (ψ : A → ℂ) (t : E → ℂ) (ht : ∑ i, star (t i) * t i = 1) :
    Matrix.partialTraceRight
      (Matrix.vecMulVec (fun s : A × E => ψ s.1 * t s.2)
        (star (fun s : A × E => ψ s.1 * t s.2))) = Matrix.vecMulVec ψ (star ψ) := by
  ext a b
  simp only [Matrix.partialTraceRight_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul']
  calc
    _ = (ψ a * star (ψ b)) * ∑ i, star (t i) * t i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [ht, mul_one]

theorem shiftedSyndromeTarget_normalized (C : LinearCode (ZMod p) I) (e : Word) :
    ∑ r : Word, star (syndromeTarget C.toAddSubgroup (r - e)) *
      syndromeTarget C.toAddSubgroup (r - e) = 1 := by
  calc
    _ = ∑ r : Word, star (syndromeTarget C.toAddSubgroup r) *
        syndromeTarget C.toAddSubgroup r := by
      symm
      apply Fintype.sum_equiv (Equiv.addRight e)
      intro r
      change _ = star (syndromeTarget C.toAddSubgroup (r + e - e)) *
        syndromeTarget C.toAddSubgroup (r + e - e)
      rw [add_sub_cancel_right]
    _ = _ := syndromeTarget_normalized _

/-- Discard both coherent records. The complete joint density matrix of
an encoded logical/reference ket is restored, including off-diagonal terms. -/
theorem coherentPolynomialCorrection_encoded_trace (α : Word) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (e z : Word) (ψ : R × ZMod p → ℂ)
    (he : 2 * hammingNorm e ≤ 2 * d) (hz : 2 * hammingNorm z ≤ d) :
    let c := polynomialFourierWeights p α hα hα₀
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let v := polynomialJointKet α hα₀ d ψ
    let out := (coherentPolynomialCorrection c C D).mulVec
      ((forwardMatrix (dataTranslation e)).mulVec ((referencePhaseError z).mulVec v))
    Matrix.partialTraceRight (Matrix.partialTraceRight (Matrix.vecMulVec out (star out))) =
      Matrix.vecMulVec v (star v) := by
  dsimp only
  rw [coherentPolynomialCorrection_encoded α hα hα₀ hm e z ψ he hz]
  let v := polynomialJointKet α hα₀ d ψ
  let ex := weightedFourierPhaseShift p (polynomialFourierWeights p α hα hα₀) z
  let tx := fun r => syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup (r - e)
  let tz := fun r => syndromeTarget (reedSolomon α (2 * d + 1)).toAddSubgroup (r - ex)
  exact (congrArg Matrix.partialTraceRight
    (partialTrace_productKet (fun s : (R × Word) × Word => v s.1 * tz s.2) tx
      (shiftedSyndromeTarget_normalized (reedSolomon α (d + 1)) e))).trans
    (partialTrace_productKet v tz (shiftedSyndromeTarget_normalized (reedSolomon α (2 * d + 1)) ex))

end Feedback

end FTQCLean.AharonovBenOr

end

/-!
## The all-input range of ideal polynomial recovery

The fixed coset-leader table selects a representative for every syndrome.
The dit check restricts the output to the first classical code. In the
rotated basis, that restriction is invariance under the complementary
zero-label subcode. The second check preserves this invariance while
restricting support to the complementary classical code. Each retained
record slice is therefore a joint encoded vector.
-/

section

open scoped Matrix Kronecker ComplexOrder
open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {R : Type} [Fintype R] [DecidableEq R]

local notation "Word" => (I → ZMod p)

open scoped Classical in
/-- Exact record slice after the existing coherent feedback. This uses the
coset property of the table, with no radius hypothesis. -/
theorem coherentDitCorrection_slice (C : LinearCode (ZMod p) I) (ψ : R × Word → ℂ)
    (r : R) (x raw : Word) :
    (coherentDitCorrection C).mulVec ψ ((r, x), raw) =
      if x ∈ C then syndromeAmplitude C.toAddSubgroup * ψ (r, x + correctionLeader C raw)
      else 0 := by
  classical
  rw [coherentDitCorrection, ← Matrix.mulVec_mulVec, forwardMatrix_mulVec]
  change (∑ y, coherentSyndromeOp Prod.snd C.toAddSubgroup
    ((r, x + correctionLeader C raw), raw) y * ψ y) = _
  simp only [coherentSyndromeOp_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hraw := correctionLeader_same_coset C raw
  have hmem : raw - (x + correctionLeader C raw) ∈ C.toAddSubgroup ↔ x ∈ C := by
    change raw - (x + correctionLeader C raw) ∈ C ↔ x ∈ C
    rw [show raw - (x + correctionLeader C raw) = (raw - correctionLeader C raw) - x by abel]
    constructor
    · intro h
      simpa using C.sub_mem hraw h
    · exact C.sub_mem hraw
  simp [syndromeTarget, hmem, ite_mul]

/-- Translation invariance along a classical subcode, with an arbitrary
reference at each amplitude. -/
def JointTranslationInvariant (B : LinearCode (ZMod p) I) (ψ : R × Word → ℂ) : Prop :=
  ∀ r x t, t ∈ B → ψ (r, x + t) = ψ (r, x)

/-- The second feedback keeps invariance along any subcode of its
classical code. The record slice restricts support to that code. -/
theorem coherentDitCorrection_slice_invariant {B C : LinearCode (ZMod p) I} (hBC : B ≤ C)
    (ψ : R × Word → ℂ) (hψ : JointTranslationInvariant B ψ) (raw : Word) :
    JointTranslationInvariant B (fun w => (coherentDitCorrection C).mulVec ψ (w, raw)) := by
  intro r x t ht
  change (coherentDitCorrection C).mulVec ψ ((r, x + t), raw) =
    (coherentDitCorrection C).mulVec ψ ((r, x), raw)
  rw [coherentDitCorrection_slice, coherentDitCorrection_slice]
  have hmem : x + t ∈ C ↔ x ∈ C :=
    C.toAddSubgroup.add_mem_cancel_right (show t ∈ C.toAddSubgroup from hBC ht)
  by_cases hx : x ∈ C
  · rw [ite_eq_left (hmem.mpr hx), ite_eq_left hx,
      show x + t + correctionLeader C raw = (x + correctionLeader C raw) + t by abel,
      hψ r _ t ht]
  · rw [ite_eq_right (mt hmem.mp hx), ite_eq_right hx]

/-- Restricting a reference-extended matrix to one reference value. -/
theorem referenceWord_mulVec (V : Matrix Word Word ℂ) (ψ : R × Word → ℂ)
    (r : R) (x : Word) :
    ((1 : Matrix R R ℂ) ⊗ₖ V).mulVec ψ (r, x) = V.mulVec (fun y => ψ (r, y)) x := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A supported input is invariant under the phase associated with each
word in the weighted annihilator. Its Fourier image is consequently
translation invariant along those words. -/
theorem referenceFourier_invariant_of_support (c : I → (ZMod p)ˣ)
    (B C : LinearCode (ZMod p) I)
    (horth : ∀ t ∈ B, ∀ x ∈ C, x ⬝ᵥ weightedFourierWord c t = 0)
    (ψ : R × Word → ℂ) (hψ : ∀ w, ψ w ≠ 0 → w.2 ∈ C) :
    JointTranslationInvariant B ((referenceWeightedFourier c).mulVec ψ) := by
  intro r x t ht
  let z : Word := fun i => -((c i : ZMod p) * t i)
  have hshift : weightedFourierPhaseShift p c z = t := by
    funext i
    simp [weightedFourierPhaseShift, z, mul_div_cancel_left₀, (c i).ne_zero]
  have hfixed : (referencePhaseError z).mulVec ψ = ψ := by
    funext ⟨r', x'⟩
    rw [referencePhaseError, referenceWord_mulVec, syndromePhaseError, Matrix.mulVec_diagonal]
    by_cases h0 : ψ (r', x') = 0
    · rw [h0, mul_zero]
    · have hprod : (∏ i, QuditPauli.phaseChar p (z i * x' i)) = 1 := by
        rw [← AddChar.map_sum_eq_prod]
        have hsum : (∑ i, z i * x' i) = -(x' ⬝ᵥ weightedFourierWord c t) := by
          rw [dotProduct, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          change -((c i : ZMod p) * t i) * x' i = -(x' i * ((c i : ZMod p) * t i))
          ring
        rw [hsum, horth t ht x' (hψ _ h0), neg_zero, AddChar.map_zero_eq_one]
      rw [hprod, one_mul]
  have htransfer := congrArg (fun M : Matrix (R × Word) (R × Word) ℂ => M.mulVec ψ)
    (referenceWeightedFourier_phaseError (R := R) c z)
  simp only [hshift, ← Matrix.mulVec_mulVec, hfixed] at htransfer
  have h := congrFun htransfer (r, x + t)
  rw [forwardMatrix_mulVec] at h
  change (referenceWeightedFourier c).mulVec ψ (r, x + t) =
    (referenceWeightedFourier c).mulVec ψ (r, (Equiv.addRight t).symm ((Equiv.addRight t) x)) at h
  simpa only [Equiv.symm_apply_apply] using h

private theorem fiber_label_sum (α : Word) (hα : Function.Injective α) {d : ℕ}
    (hd : d < Fintype.card I) {a : ZMod p} (f : PolyFiber (ZMod p) d a)
    {x : Word} (hx : ∀ i, f.poly.eval (α i) = x i) :
    ∑ i, zeroWeight α i * x i = a := by
  have hf := (Polynomial.degree_le_of_natDegree_le f.natDegree_le).trans_lt
    (show (d : WithBot ℕ) < Fintype.card I by exact_mod_cast hd)
  simpa only [hx, f.eval_zero] using sum_zeroWeight_eval α hα f.poly hf

private theorem syndromeAmplitude_ne_zero {W : Type} [Finite W] [AddCommGroup W]
    (C : AddSubgroup W) : syndromeAmplitude C ≠ 0 := by
  have hc : 0 < Nat.card C := Nat.card_pos
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hc)))

omit [DecidableEq I] [Fintype R] [DecidableEq R] in
/-- A supported vector invariant under the zero-label code is a joint
encoded vector, with amplitudes read on constant words. -/
theorem exists_jointKet_of_invariant (α : Word) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I)
    (ψ : R × Word → ℂ) (hψ : ∀ w, ψ w ≠ 0 → w.2 ∈ reedSolomon α (d + 1))
    (ht : JointTranslationInvariant (zeroLabelCode α hα₀ d) ψ) :
    ∃ ξ : R × ZMod p → ℂ, ψ = polynomialJointKet α hα₀ d ξ := by
  classical
  let B := zeroLabelCode α hα₀ d
  let s := syndromeAmplitude B.toAddSubgroup
  let ξ : R × ZMod p → ℂ := fun ra => ψ (ra.1, fun _ => ra.2) / s
  refine ⟨ξ, ?_⟩
  funext ⟨r, x⟩
  change ψ (r, x) = ∑ a : ZMod p, ξ (r, a) * polynomialLabelKet α hα₀ d a x
  by_cases hx : x ∈ reedSolomon α (d + 1)
  · obtain ⟨g, hg, hgx⟩ := mem_reedSolomon.mp hx
    let a := g.eval 0
    let f : PolyFiber (ZMod p) d a := ⟨⟨g, Polynomial.mem_degreeLT.mpr hg⟩, rfl⟩
    have ha : x - (fun _ => a) ∈ B :=
      (mem_polynomialLabelFiber_iff α hα₀ d a x).mpr ⟨f, hgx⟩
    rw [Finset.sum_eq_single a]
    · rw [polynomialLabelKet, syndromeTarget,
        ite_eq_left (show x - (fun _ => a) ∈ B.toAddSubgroup from ha)]
      change ψ (r, x) = (ψ (r, fun _ => a) / s) * s
      rw [div_mul_cancel₀ _ (syndromeAmplitude_ne_zero B.toAddSubgroup)]
      calc
        _ = ψ (r, (fun _ => a) + (x - fun _ => a)) := by
          rw [show (fun _ => a) + (x - fun _ => a) = x by abel]
        _ = _ := ht r (fun _ => a) _ ha
    · intro b _ hb
      have hn : x - (fun _ => b) ∉ B := by
        intro h
        obtain ⟨g₁, hg₁⟩ := (mem_polynomialLabelFiber_iff α hα₀ d b x).mp h
        exact hb ((fiber_label_sum α hα hd g₁ hg₁).symm.trans (fiber_label_sum α hα hd f hgx))
      have hzero : polynomialLabelKet α hα₀ d b x = 0 :=
        ite_eq_right (show x - (fun _ => b) ∉ B.toAddSubgroup from hn)
      rw [hzero, mul_zero]
    · simp
  · rw [not_ne_iff.mp (mt (hψ (r, x)) hx)]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hn : x - (fun _ => b) ∉ B := by
      intro h
      obtain ⟨f, hf⟩ := (mem_polynomialLabelFiber_iff α hα₀ d b x).mp h
      exact hx (mem_reedSolomon.mpr ⟨f.poly,
        (Polynomial.degree_le_of_natDegree_le f.natDegree_le).trans_lt
          (by exact_mod_cast Nat.lt_succ_self d), hf⟩)
    have hzero : polynomialLabelKet α hα₀ d b x = 0 :=
      ite_eq_right (show x - (fun _ => b) ∉ B.toAddSubgroup from hn)
    rw [hzero, mul_zero]

private theorem referenceFourier_jointKet (α : Word) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (ξ : R × ZMod p → ℂ) :
    (referenceWeightedFourier (polynomialFourierWeights p α hα hα₀)).mulVec
      (polynomialJointKet α hα₀ d ξ) =
      polynomialJointKet α hα₀ (Fintype.card I - d - 1)
        (fun s => (Qudit.fourier p).mulVec (fun a => ξ (s.1, a)) s.2) := by
  funext ⟨r, x⟩
  rw [referenceWeightedFourier, referenceWord_mulVec]
  have hx :
      (fun y => polynomialJointKet α hα₀ d ξ (r, y)) =
        ∑ a : ZMod p, ξ (r, a) • polynomialLabelKet α hα₀ d a := by
    funext y
    simp only [polynomialJointKet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hx, Matrix.mulVec_sum, Finset.sum_apply]
  simp_rw [Matrix.mulVec_smul, polynomialFourier_labelKet_eq_sum α hα hα₀ hd,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ b, ∑ a, ξ (r, a) * (Qudit.fourier p b a * polynomialLabelKet α hα₀ _ b x)) =
    ∑ b, (Qudit.fourier p).mulVec (fun a => ξ (r, a)) b * polynomialLabelKet α hα₀ _ b x
  apply Finset.sum_congr rfl
  intro b _
  change _ = (∑ a, Qudit.fourier p b a * ξ (r, a)) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem logicalFourier_unitary (p : ℕ) [Fact p.Prime] :
    Qudit.fourier p ∈ Matrix.unitaryGroup (ZMod p) ℂ := by
  convert weightedFourier_unitary p 1 using 1
  ext y x
  rw [weightedFourier_apply]
  simp [Qudit.fourier]

/-- The inverse onsite Fourier layer maps the complementary code back
to the original code with the same external reference. -/
theorem referenceInverseFourier_jointKet (α : Word) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (η : R × ZMod p → ℂ) :
    ∃ ξ : R × ZMod p → ℂ,
      (referenceWeightedInverseFourier (polynomialFourierWeights p α hα hα₀)).mulVec
        (polynomialJointKet α hα₀ (Fintype.card I - d - 1) η) =
        polynomialJointKet α hα₀ d ξ := by
  let ξ : R × ZMod p → ℂ := fun s => (Qudit.fourier p)ᴴ.mulVec (fun a => η (s.1, a)) s.2
  refine ⟨ξ, ?_⟩
  have hlogical :
      (fun s : R × ZMod p => (Qudit.fourier p).mulVec (fun a => ξ (s.1, a)) s.2) = η := by
    funext ⟨r, a⟩
    change ((Qudit.fourier p).mulVec ((Qudit.fourier p)ᴴ.mulVec (fun b => η (r, b)))) a = _
    have hu : Qudit.fourier p * (Qudit.fourier p)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (logicalFourier_unitary p)
    rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  have hforward := referenceFourier_jointKet α hα hα₀ hd ξ
  rw [hlogical] at hforward
  let U := referenceWeightedFourier (R := R) (polynomialFourierWeights p α hα hα₀)
  have hu : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (referenceWeightedFourier_unitary _)
  rw [← hforward, ← referenceWeightedFourier_adjoint, Matrix.mulVec_mulVec]
  change (Uᴴ * U).mulVec _ = _
  rw [hu, Matrix.one_mulVec]

private theorem recordwise_mulVec {A B E : Type} [Fintype A] [Fintype E] [DecidableEq E]
    (M : Matrix B A ℂ) (v : A × E → ℂ) (b : B) (r : E) :
    ((M ⊗ₖ (1 : Matrix E E ℂ)).mulVec v) (b, r) = M.mulVec (fun a => v (a, r)) b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- On every pair of retained records, the actual corrected state is a
joint polynomial encoding. The input may be arbitrary and entangled.
This theorem uses the existing correction table on every coset. -/
theorem coherentPolynomialCorrection_slice_encoded (α : Word) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (ψ : R × Word → ℂ)
    (rx rz : Word) :
    let c := polynomialFourierWeights p α hα hα₀
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (Fintype.card I - d)
    ∃ ξ : R × ZMod p → ℂ,
      (fun a => (coherentPolynomialCorrection c C D).mulVec ψ ((a, rz), rx)) =
        polynomialJointKet α hα₀ d ξ := by
  dsimp only
  let e := Fintype.card I - d - 1
  let c := polynomialFourierWeights p α hα hα₀
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (Fintype.card I - d)
  let B := zeroLabelCode α hα₀ e
  let u : R × Word → ℂ := fun a => (coherentDitCorrection C).mulVec ψ (a, rx)
  have he : e < Fintype.card I := by dsimp [e]; omega
  have hD : reedSolomon α (e + 1) = D := by dsimp [D, e]; congr 1; omega
  have hB : B ≤ D := (zeroLabelCode_le α hα₀ e).trans hD.le
  have hu : ∀ a, u a ≠ 0 → a.2 ∈ C := by
    rintro ⟨r, x⟩ h
    by_contra hx
    apply h
    change (coherentDitCorrection C *ᵥ ψ) ((r, x), rx) = 0
    rw [coherentDitCorrection_slice, ite_eq_right hx]
  have horth : ∀ t ∈ B, ∀ x ∈ C, x ⬝ᵥ weightedFourierWord c t = 0 := by
    intro t ht x hx
    have hx' : x ∈ reedSolomon α (Fintype.card I - e) := by
      have hcard : Fintype.card I - e = d + 1 := by dsimp [e]; omega
      rwa [hcard]
    have htx := (weightedAnnihilator_iff_reedSolomon α hα hα₀ he x).mpr hx' t ht
    calc
      _ = t ⬝ᵥ weightedFourierWord c x := by
        apply Finset.sum_congr rfl
        intro i _
        change x i * ((c i : ZMod p) * t i) = t i * ((c i : ZMod p) * x i)
        ring
      _ = 0 := htx
  let v := (referenceWeightedFourier c).mulVec u
  have hv : JointTranslationInvariant B v := referenceFourier_invariant_of_support c B C horth u hu
  let S : R × Word → ℂ := fun a => (coherentDitCorrection D).mulVec v (a, rz)
  have hS : ∀ a, S a ≠ 0 → a.2 ∈ reedSolomon α (e + 1) := by
    rintro ⟨r, x⟩ h
    rw [hD]
    by_contra hx
    apply h
    change (coherentDitCorrection D *ᵥ v) ((r, x), rz) = 0
    rw [coherentDitCorrection_slice, ite_eq_right hx]
  obtain ⟨η, hη⟩ := exists_jointKet_of_invariant α hα hα₀ he S hS
    (coherentDitCorrection_slice_invariant hB v hv rz)
  obtain ⟨ξ, hξ⟩ := referenceInverseFourier_jointKet α hα hα₀ hd η
  refine ⟨ξ, ?_⟩
  funext a
  rw [← hξ, coherentPolynomialCorrection, ← Matrix.mulVec_mulVec, recordwise_mulVec]
  change (coherentPhaseCorrection c D).mulVec u (a, rz) =
    (referenceWeightedInverseFourier c).mulVec (polynomialJointKet α hα₀ e η) a
  rw [coherentPhaseCorrection, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, recordwise_mulVec]
  change (referenceWeightedInverseFourier c).mulVec S a = _
  rw [hη]

private theorem isometry_mul {A B E : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableEq E] {U : Matrix A B ℂ} {V : Matrix B E ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  calc
    _ = Vᴴ * (Uᴴ * U) * V := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, hV]

private theorem isometry_kronecker_one {A B E : Type} [Fintype A] [DecidableEq B]
    [Fintype E] [DecidableEq E] {U : Matrix A B ℂ} (hU : Uᴴ * U = 1) :
    (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (U ⊗ₖ (1 : Matrix E E ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hU, Matrix.one_mul, Matrix.one_kronecker_one]

private theorem forwardMatrix_isometry {A : Type} [Fintype A] [DecidableEq A]
    (σ : Equiv.Perm A) : (forwardMatrix σ)ᴴ * forwardMatrix σ = 1 := by
  simp only [forwardMatrix, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

theorem coherentPolynomialCorrection_isometry (c : I → (ZMod p)ˣ)
    (C D : LinearCode (ZMod p) I) :
    (coherentPolynomialCorrection (R := R) c C D)ᴴ *
      coherentPolynomialCorrection (R := R) c C D = 1 := by
  have hdit (B : LinearCode (ZMod p) I) :
      (coherentDitCorrection (R := R) B)ᴴ * coherentDitCorrection (R := R) B = 1 :=
    isometry_mul (forwardMatrix_isometry (correctionFeedback (R := R) B))
      (coherentSyndromeOp_isometry (Prod.snd : R × Word → Word) B.toAddSubgroup)
  let U := referenceWeightedFourier (R := R) c
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (referenceWeightedFourier_unitary c)
  have hU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (referenceWeightedFourier_unitary c)
  have hinv : (referenceWeightedInverseFourier (R := R) c)ᴴ *
      referenceWeightedInverseFourier c = 1 := by
    rw [← referenceWeightedFourier_adjoint, Matrix.conjTranspose_conjTranspose]
    exact hU'
  rw [coherentPolynomialCorrection]
  apply isometry_mul _ (hdit C)
  apply isometry_kronecker_one
  rw [coherentPhaseCorrection]
  exact isometry_mul (isometry_mul (isometry_kronecker_one hinv) (hdit D)) hU

/-- The unconditional channel of the existing coherent recovery. Both
retained records are traced out through the QICLean channel. -/
noncomputable def unconditionalPolynomialRecovery (c : I → (ZMod p)ˣ)
    (C D : LinearCode (ZMod p) I) :
    Matrix (R × Word) (R × Word) ℂ →ₗ[ℂ] Matrix (R × Word) (R × Word) ℂ :=
  (KrausFamily.traceRight (R × Word) Word).map ∘ₗ
    (KrausFamily.traceRight ((R × Word) × Word) Word).map ∘ₗ
      (KrausFamily.single (coherentPolynomialCorrection c C D)).map

theorem unconditionalPolynomialRecovery_isKrausCPTP (c : I → (ZMod p)ˣ)
    (C D : LinearCode (ZMod p) I) :
    IsKrausCPTP (unconditionalPolynomialRecovery (R := R) c C D) := by
  apply isKrausCPTP_comp _ (KrausFamily.isKrausCPTP_map KrausFamily.isTP_traceRight)
  apply isKrausCPTP_comp _ (KrausFamily.isKrausCPTP_map KrausFamily.isTP_traceRight)
  apply KrausFamily.isKrausCPTP_map
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  exact coherentPolynomialCorrection_isometry c C D

/-- The encoder matrix for polynomial labels with an arbitrary reference. -/
noncomputable def polynomialJointEncoderMatrix (α : Word) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) :
    Matrix (R × Word) (R × ZMod p) ℂ :=
  (1 : Matrix R R ℂ) ⊗ₖ Matrix.of fun x a => polynomialLabelKet α hα₀ d a x

omit [Fintype I] [DecidableEq I] in
theorem polynomialJointEncoderMatrix_mulVec (α : Word) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ξ : R × ZMod p → ℂ) :
    (polynomialJointEncoderMatrix α hα₀ d).mulVec ξ = polynomialJointKet α hα₀ d ξ := by
  classical
  funext ⟨r, x⟩
  simp only [polynomialJointEncoderMatrix, polynomialJointKet, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private def recordMatrix {A E : Type} (V : Matrix ((A × E) × E) A ℂ) (rx rz : E) :
    Matrix A A ℂ := Matrix.of fun a b => V ((a, rz), rx) b

private theorem trace_recordMatrix {A E : Type} [Fintype A] [Fintype E]
    (V : Matrix ((A × E) × E) A ℂ) (ρ : Matrix A A ℂ) :
    Matrix.partialTraceRight (Matrix.partialTraceRight (V * ρ * Vᴴ)) =
      ∑ rx : E, ∑ rz : E, recordMatrix V rx rz * ρ * (recordMatrix V rx rz)ᴴ := by
  ext a b
  simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, recordMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]

/-- The actual unconditional recovery on every joint input matrix factors
through the encoded subspace. In particular it holds for all density
matrices, including arbitrary reference entanglement and all syndromes. -/
theorem unconditionalPolynomialRecovery_encoded_range (α : Word) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I)
    (ρ : Matrix (R × Word) (R × Word) ℂ) :
    let c := polynomialFourierWeights p α hα hα₀
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (Fintype.card I - d)
    let E := polynomialJointEncoderMatrix (R := R) α hα₀ d
    ∃ σ : Matrix (R × ZMod p) (R × ZMod p) ℂ,
      unconditionalPolynomialRecovery c C D ρ = E * σ * Eᴴ ∧
      (ρ.PosSemidef → σ.PosSemidef) := by
  classical
  dsimp only
  let c := polynomialFourierWeights p α hα hα₀
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (Fintype.card I - d)
  let V := coherentPolynomialCorrection (R := R) c C D
  let E := polynomialJointEncoderMatrix (R := R) α hα₀ d
  have hcolumns (rx rz : Word) (b : R × Word) :
      ∃ ξ : R × ZMod p → ℂ, (fun a => recordMatrix V rx rz a b) = E.mulVec ξ := by
    obtain ⟨ξ, hξ⟩ := coherentPolynomialCorrection_slice_encoded α hα hα₀ hd
      (Pi.single b 1 : R × Word → ℂ) rx rz
    rw [Matrix.mulVec_single_one, ← polynomialJointEncoderMatrix_mulVec] at hξ
    exact ⟨ξ, hξ⟩
  choose ξ hξ using hcolumns
  let J (rx rz : Word) : Matrix (R × ZMod p) (R × Word) ℂ :=
    Matrix.of fun j b => ξ rx rz b j
  have hrecord (rx rz : Word) : recordMatrix V rx rz = E * J rx rz := by
    ext a b
    exact congrFun (hξ rx rz b) a
  refine ⟨∑ rx : Word, ∑ rz : Word, J rx rz * ρ * (J rx rz)ᴴ, ?_, ?_⟩
  · change unconditionalPolynomialRecovery c C D ρ = E * _ * Eᴴ
    rw [unconditionalPolynomialRecovery, LinearMap.comp_apply, LinearMap.comp_apply,
      KrausFamily.map_single, KrausFamily.map_traceRight, KrausFamily.map_traceRight,
      trace_recordMatrix]
    change (∑ rx : Word, ∑ rz : Word, recordMatrix V rx rz * ρ * (recordMatrix V rx rz)ᴴ) = _
    simp only [hrecord, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  · intro hρ
    apply Matrix.posSemidef_sum
    intro rx _
    exact Matrix.posSemidef_sum _ fun rz _ => hρ.mul_mul_conjTranspose_same (J rx rz)

end FTQCLean.AharonovBenOr

end

/-!
## Ideal multiplication, degree reduction, and uncomputation

The polynomial-code Toffoli procedure uses a high-degree scratch word
for transversal multiplication before applying the degree-reduction
permutation. This is the exact reversible basis calculation. It does
not verify the noisy scratch and correction schedule.
-/

section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace FTQCLean.AharonovBenOr

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Two control words, followed by scratch, opening columns and target. -/
abbrev ToffoliBasis (K I J : Type) :=
  ((I → K) × (I → K)) × ReductionBasis K I J

/-- Transversal multiplication-add into the scratch word. -/
def multiplyIntoScratch : ToffoliBasis K I J ≃ ToffoliBasis K I J :=
  ReversibleArithmetic.controlledAddWithRest (fun xy i => xy.1 i * xy.2 i)

/-- Compute the product, add its degree-reduced word into the target,
and uncompute the multiplication. -/
noncomputable def polynomialToffoliPerm (c : I → K) :
    ToffoliBasis K I J ≃ ToffoliBasis K I J :=
  multiplyIntoScratch.trans
    ((Equiv.prodCongr (Equiv.refl _) (degreeReductionPerm c)).trans multiplyIntoScratch.symm)

/-- Build a physical basis label from a polynomial for each register
and each opening column. The scratch polynomial can have higher degree
than the outgoing target. -/
def toffoliWord (α : I → K) (β : J → K) (x y w : K[X])
    (a : I → K[X]) (z : K[X]) : ToffoliBasis K I J :=
  ((fun i => x.eval (α i), fun i => y.eval (α i)), fun i => w.eval (α i),
    fun i j => (a j).eval (β i), fun i => z.eval (β i))

/-- The controls, the initial scratch and the initial opening columns are
returned exactly. Only the target is changed. -/
theorem polynomialToffoliPerm_word (α : I → K) (hα : Function.Injective α)
    (β : J → K) (x y w : K[X]) (a : I → K[X]) (z : K[X])
    (hdeg : (w + x * y).degree < Fintype.card I) :
    polynomialToffoliPerm (zeroWeight α) (toffoliWord α β x y w a z) =
      toffoliWord α β x y w a (reducedTarget α (w + x * y) z a) := by
  have he := degreeReductionPerm_eval α hα β (w + x * y) z a hdeg
  rw [polynomialToffoliPerm]
  simp only [Equiv.trans_apply, toffoliWord]
  change multiplyIntoScratch.symm
    (((fun i => x.eval (α i)), (fun i => y.eval (α i))),
      degreeReductionPerm (zeroWeight α)
        (fun i => w.eval (α i) + x.eval (α i) * y.eval (α i),
          fun i j => (a j).eval (β i), fun i => z.eval (β i))) = _
  rw [← show (fun i => (w + x * y).eval (α i)) =
    (fun i => w.eval (α i) + x.eval (α i) * y.eval (α i)) from by simp, he]
  simp [multiplyIntoScratch, ← Pi.add_def]

/-- The logical target undergoes Toffoli when the scratch and opening
columns initially have label zero. -/
theorem polynomialToffoli_target_label (α : I → K)
    (x y w z : K[X]) (a : I → K[X])
    (hw : w.eval 0 = 0) (ha : ∀ j, (a j).eval 0 = 0) :
    (reducedTarget α (w + x * y) z a).eval 0 = z.eval 0 + x.eval 0 * y.eval 0 := by
  rw [reducedTarget_eval_zero α _ _ a ha]
  simp [hw]

omit [DecidableEq I] in
/-- The exact degree requirement before reconstruction: using bounded
control degrees and bounded scratch degree is enough, including zero
polynomials. -/
theorem polynomialToffoli_scratch_in_range (x y w : K[X]) {d e : Nat}
    (hx : x.natDegree ≤ d) (hy : y.natDegree ≤ d)
    (hw : w.natDegree ≤ e) (hprod : d + d < Fintype.card I)
    (hscratch : e < Fintype.card I) :
    (w + x * y).degree < Fintype.card I := by
  have h₁ : w.degree < Fintype.card I :=
    (degree_le_of_natDegree_le hw).trans_lt (by exact_mod_cast hscratch)
  have h₂ := poly_mul_in_range (I := I) hx hy hprod
  exact (degree_add_le w (x * y)).trans_lt (max_lt h₁ h₂)

end FTQCLean.AharonovBenOr

end
