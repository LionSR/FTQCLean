/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Decoding
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFourierDual

/-!
# Ideal coherent correction from polynomial-code syndromes

The minimum-weight decoder is fixed on each syndrome. Its reversible
feedback subtracts the chosen error from the data and keeps the raw
target word. This verifies the ideal channel on correctable inputs,
using supplied ancillas and an ideal reversible feedback permutation.
-/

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
