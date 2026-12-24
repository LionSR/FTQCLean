/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanPhase

/-!
# The clean correction preserves the logical state

The native correction without faults preserves the encoded state, also after an incoming Weyl error.
-/

/-!
## Logical preservation for a clean native correction half

Correctable inputs are promises only on the classical coset supporting the
data indices. No measurement of a logical label or ideal terminal syndrome
is introduced, and the reference indices may be off diagonal.
-/

namespace FTQCLean.AharonovBenOr.CleanLogicalPreservation

open Matrix FeedbackGate AddressedFaultSupport QuantumCircuit
open scoped BigOperators Matrix Kronecker
open CleanRawSyndromeInstrument CleanReserveOutput CleanNativeReportTrace
open RecoveryCosetReserve CleanPhaseRange CleanNativeReserve

section Raw

variable {W S B R : Type*} [AddCommGroup W] [AddCommGroup S] [Fintype B]

variable (check : W →+ S)

/-- The reference is untouched when reindexing after a classical correction. -/
def shiftBack (e : W) (ρ : Matrix (W × R) (W × R) ℂ) :
    Matrix (W × R) (W × R) ℂ :=
  fun u v => ρ (u.1 + e, u.2) (v.1 + e, v.2)

@[simp] theorem shiftBack_zero (ρ : Matrix (W × R) (W × R) ℂ) :
    shiftBack (0 : W) ρ = ρ := by
  ext u v
  simp [shiftBack]

/-- At fixed raw record, the repeated physical SUM amplitude is one
scalar on the entire input coset, even before tracing any register. -/
theorem raw_amplitude_on_coset (c : ℂ) (raw : B → W) (e : W)
    (ψ : W × R → ℂ) (hψ : ∀ u, check u.1 ≠ check e → ψ u = 0)
    (u : W × R) :
    rawMultiplier check c raw u.1 * ψ u =
      rawMultiplier check c raw e * ψ u := by
  classical
  by_cases hu : check u.1 = check e
  · simp only [rawMultiplier_eq, hu]
  · simp [hψ u hu]

/-- The matching scalar acts on both indices of the entire joint operator,
including coherences between distinct codewords. -/
theorem branch_on_coset (c : ℂ) (raw : B → W) (e : W)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : Supported {x | check x = check e} ρ) (u v : W × R) :
    branch check c raw ρ u v =
      (rawMultiplier check c raw e * star (rawMultiplier check c raw e)) * ρ u v := by
  classical
  by_cases hu : check u.1 = check e
  · by_cases hv : check v.1 = check e
    · have hleft : rawMultiplier check c raw u.1 = rawMultiplier check c raw e := by
        simp only [rawMultiplier_eq, hu]
      have hright : rawMultiplier check c raw v.1 = rawMultiplier check c raw e := by
        simp only [rawMultiplier_eq, hv]
      simp only [branch, hleft, hright]
      ring
    · simp [branch, hρ u v (Or.inr hv)]
  · simp [branch, hρ u v (Or.inl hu)]

/-- A tuple of bank words can depend on the input coset, but not on an
individual data word within that coset. -/
theorem raw_amplitude_translate (c : ℂ) (raw : B → W) (e x : W)
    (hx : check x = 0) :
    rawMultiplier check c raw (x + e) = rawMultiplier check c raw e := by
  rw [add_comm, rawMultiplier_shift check c raw e x hx]

end Raw

section Physical

variable {I : Type} {S R : Type*} [Fintype I] [DecidableEq I] [AddCommGroup S]

variable {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

variable (check : (I → ZMod p) →+ S) (C : LinearCode (ZMod p) I)

variable (hker : ∀ w, check w = 0 ↔ w ∈ C)

variable (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)

variable (c : ℂ) (j : I) (reserve : (I → ZMod p) → ℂ)

variable (hv : ∑ w : I → ZMod p, reserve w * star (reserve w) = 1)

omit [DecidableEq I] in
include hker in
/-- At every nonzero raw report the actual private correction subtracts
exactly the promised error, rather than a merely syndrome-equivalent word. -/
theorem physical_leader_of_multiplier
    {D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    {e : W} (he : hammingNorm e ≤ q) (hb : hammingNorm e + q < D)
    {raw : I → W} (hm : rawMultiplier check c raw e ≠ 0) (i : I) :
    correctionLeader C (raw i) = e := by
  have hh : check (raw i - e) = 0 := common_coset_of_ne_zero check hm i
  have hcos := (hker _).mp hh
  exact accepted_eq_error C hD hcos ((leader_weight_le C hcos).trans he) hb

/-- Branch factorization holds at the amplitude of the actual addressed
SUM schedule, before a physical trace erases off-diagonal bank entries. -/
theorem native_extraction_coset_amplitude {R₀ : Type} [Fintype R₀] [DecidableEq R₀]
    (check : W →+ S) (c : ℂ) (visits : List (I × I)) (hn : visits.Nodup)
    (hall : ∀ a, a ∈ visits) (e : W) (ψ : W × R₀ → ℂ)
    (hψ : ∀ u, check u.1 ≠ check e → ψ u = 0)
    (r : R₀) (x : W) (raw : I → W) :
    (((1 : Matrix R₀ R₀ ℂ) ⊗ₖ eval (RepeatedExtraction.addressedExtraction visits)).mulVec
      (fun z =>
        let y := RepeatedExtraction.wordBasis z.2
        (∏ i : I, target check c (y.2 i)) * ψ (y.1, z.1)))
      (r, RepeatedExtraction.wordBasis.symm (x, raw)) =
      rawMultiplier check c raw e * ψ (x, r) := by
  rw [native_raw_amplitude check c visits hn hall]
  exact raw_amplitude_on_coset check c raw e ψ hψ (x, r)

include hker hn hall j hv in
/-- Each clean addressed output branch is an input-independent scalar
times the translated joint operator. This includes the zero-probability
reports, so normalization does not postselect anything. -/
theorem physicalBranch_correctable
    {D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    {e : W} (he : hammingNorm e ≤ q) (hb : hammingNorm e + q < D)
    (raw : I → W) (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : Supported {x | check x = check e} ρ) :
    physicalBranch check C q order c raw reserve ρ =
      (rawMultiplier check c raw e * star (rawMultiplier check c raw e)) •
        shiftBack e ρ := by
  classical
  rw [native_report_trace check C hker q order hn hall c raw j]
  by_cases hm : rawMultiplier check c raw e = 0
  · have hzero : branch check c raw ρ = 0 := by
      ext u v
      rw [branch_on_coset check c raw e ρ hρ]
      simp [hm]
    rw [hzero]
    ext u v
    simp [hm, output]
  · have hl := physical_leader_of_multiplier check C hker q c hD he hb hm j
    rw [hl, decide_eq_false (not_lt.mpr he)]
    ext u v
    rw [output_accept _ _ _ hv]
    exact branch_on_coset check c raw e ρ hρ _ _

include hker hn hall j hv in
/-- After all reports are discarded, a clean half acts as deterministic
inverse translation. No finite-dimensional assumption on the spectator
reference is needed for this entrywise identity. -/
theorem sum_physicalBranch_correctable
    {D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    {e : W} (he : hammingNorm e ≤ q) (hb : hammingNorm e + q < D)
    (hc : ∑ w : W, target check c w * star (target check c w) = 1)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : Supported {x | check x = check e} ρ) :
    (∑ raw : I → W, physicalBranch check C q order c raw reserve ρ) =
      shiftBack e ρ := by
  classical
  simp_rw [physicalBranch_correctable check C hker q order hn hall c j reserve hv
    hD he hb _ ρ hρ]
  rw [← Finset.sum_smul, total_multiplier_norm check c e hc, one_smul]

include hker hn hall j hv in
/-- In particular, a clean half fixes every reference-extended operator
supported on its classical extraction code. -/
theorem sum_physicalBranch_kernel
    {D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) (hq : q < D)
    (hc : ∑ w : W, target check c w * star (target check c w) = 1)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : Supported (C : Set W) ρ) :
    (∑ raw : I → W, physicalBranch check C q order c raw reserve ρ) = ρ := by
  have hs : Supported {x | check x = check (0 : W)} ρ := by
    intro u v h
    apply hρ
    change u.1 ∉ C ∨ v.1 ∉ C
    exact h.imp (fun hu huC => hu ((hker _).mpr huC |>.trans (map_zero check).symm))
      (fun hv' hvC => hv' ((hker _).mpr hvC |>.trans (map_zero check).symm))
  simpa only [shiftBack_zero] using sum_physicalBranch_correctable check C hker q
    order hn hall c j reserve hv hD (e := 0) (by simp) (by simpa using hq) hc ρ hs

end Physical

section Phase

variable {I S R : Type} [Fintype I] [DecidableEq I] [AddCommGroup S]

variable {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

/-- The forward Fourier columns transform by the character of the same
weighted pairing used for the inverse Fourier layer. -/
theorem forwardFourier_col_add (c : I → (ZMod p)ˣ) (y x k : W) :
    (weightedFourierCircuit p c).op y (x + k) =
      QuditPauli.phaseChar p (weightedPair c y k) * (weightedFourierCircuit p c).op y x := by
  have h (z : W) : (weightedFourierCircuit p c).op y z =
      (((Real.sqrt p : ℝ) : ℂ)⁻¹) ^ Fintype.card I *
        QuditPauli.phaseChar p (weightedPair c y z) := by
    rw [weightedFourierCircuit_op, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← AddChar.map_sum_eq_prod, weightedPair]
  rw [h, h, weightedPair_add_right, AddChar.map_add_eq_mul]
  ring

/-- Original-frame zero-label invariance is exactly the missing
hypothesis for the forward-transformed joint operator to have
zero rotated syndrome. Mere dit support would not suffice. -/
theorem rotated_supported (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    {ρ : Matrix (W × R) (W × R) ℂ}
    (hρ : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    Supported (reedSolomon α (2 * d + 1) : Set W)
      (conjData (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op ρ) := by
  classical
  let c := polynomialFourierWeights p α hα hα₀
  have hd : d < Fintype.card I := by omega
  have hdim : Fintype.card I - d = 2 * d + 1 := by omega
  apply conjData_supported _ _ _ hρ
  intro u hu
  have hn : ¬ ∀ k ∈ zeroLabelCode α hα₀ d, weightedPair c k u = 0 := by
    intro h
    apply hu
    rw [← hdim]
    exact (weightedAnnihilator_iff_reedSolomon α hα hα₀ hd u).mp h
  push Not at hn
  obtain ⟨k, hk, hk'⟩ := hn
  refine ⟨k, hk, QuditPauli.phaseChar p (weightedPair c u k), ?_, fun x => ?_⟩
  · intro he
    apply hk'
    rw [weightedPair_comm]
    exact QuditPauli.phaseChar_injective p (he.trans (AddChar.map_zero_eq_one _).symm)
  · exact forwardFourier_col_add c u x k

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
/-- Cancellation is valid on the entire referenced operator. -/
theorem conjData_adjoint_left_inverse {A E : Type*}
    [Fintype A] [DecidableEq A] [Finite E]
    (U : Matrix A A ℂ) (hU : Uᴴ * U = 1) (ρ : Matrix (A × E) (A × E) ℂ) :
    conjData Uᴴ (conjData U ρ) = ρ := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let V := U ⊗ₖ (1 : Matrix E E ℂ)
  have hv : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]
  have hleft : Uᴴ ⊗ₖ (1 : Matrix E E ℂ) = Vᴴ := by
    dsimp only [V]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [conjData_eq_kronecker, conjData_eq_kronecker, hleft]
  change Vᴴ * (V * ρ * Vᴴ) * Vᴴᴴ = ρ
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = (Vᴴ * V) * ρ * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [hv]

/-- In a clean phase half, zero-label invariance of the incoming joint
operator guarantees that all physical reports preserve it in aggregate,
with the native forward and inverse layers executed. -/
theorem sum_phaseBranch_preserves [Finite R]
    (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (check : W →+ S) (hker : ∀ w, check w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (j : I) (reserve : W → ℂ)
    (hv : ∑ w : W, reserve w * star (reserve w) = 1)
    (hc : ∑ w : W, target check c w * star (target check c w) = 1)
    {D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    (hq : q < D) (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    let U := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
    conjData U.adjoint.op (∑ raw : I → W,
      physicalBranch check (reedSolomon α (2 * d + 1)) q order c raw reserve
        (conjData U.op ρ)) = ρ := by
  dsimp only
  rw [sum_physicalBranch_kernel check _ hker q order hn hall c j reserve hv
    hD hq hc _ (rotated_supported α hα hα₀ hm hρ), UnitaryCircuit.op_adjoint]
  apply conjData_adjoint_left_inverse
  exact Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p _).op_mem_unitaryGroup

/-- The two clean halves correct a fixed dit coset and preserve the
resulting encoded/reference operator, when there is no remaining phase
error. The syndrome sums are unconditional; the reserves are not used
on any branch with nonzero weight. -/
theorem sum_twoPhysicalHalves_correct_dit {T : Type} [AddCommGroup T]
    [Finite R]
    (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hdit : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hphase : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order) (j : I)
    (cx cz : ℂ) (reserveDit reservePhase : W → ℂ)
    (hreserveDit : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hreservePhase : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcx : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcz : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set W))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    {e : W} (he : hammingNorm e ≤ qx) (hb : hammingNorm e + qx < DX) (hqz : qz < DZ)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : Supported {x | checkDit x = checkDit e} ρ)
    (hphaseInput : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup (shiftBack e ρ)) :
    let U := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
    let σ := ∑ raw : I → W,
      physicalBranch checkDit (reedSolomon α (d + 1)) qx order cx raw reserveDit ρ
    conjData U.adjoint.op (∑ raw : I → W,
      physicalBranch checkPhase (reedSolomon α (2 * d + 1)) qz order cz raw reservePhase
        (conjData U.op σ)) = shiftBack e ρ := by
  dsimp only
  rw [sum_physicalBranch_correctable checkDit _ hdit qx order hn hall cx j reserveDit
    hreserveDit hDX he hb hcx ρ hρ]
  exact sum_phaseBranch_preserves α hα hα₀ hm checkPhase hphase qz order hn hall
    cz j reservePhase hreservePhase hcz hDZ hqz _ hphaseInput

end Phase

end FTQCLean.AharonovBenOr.CleanLogicalPreservation

/-!
## Clean physical recovery of a fixed incoming Weyl error

Positive-exponent modulation becomes a negative displacement in the native
weighted Fourier frame. The actual private report and correction is then
applied to the displaced coset, without discarding accepted or rejected
records selectively. The fixed incoming error is not a model of faults
inserted during the recovery.
-/

namespace FTQCLean.AharonovBenOr.CleanWeylPreservation

open Matrix QuantumCircuit FeedbackGate
open scoped BigOperators Matrix
open CleanRawSyndromeInstrument CleanNativeReportTrace CleanPhaseRange CleanLogicalPreservation

section Translation

variable {W S R : Type*} [AddCommGroup W] [AddCommGroup S]

/-- Row and column shifts act identically on the data but leave each
reference index in its original position. -/
theorem shiftBack_comp (a b : W) (ρ : Matrix (W × R) (W × R) ℂ) :
    shiftBack a (shiftBack b ρ) = shiftBack (a + b) ρ := by
  ext u v
  simp only [shiftBack, add_assoc]

/-- An incoming shift by e moves a kernel-supported operator to exactly
the syndrome of e. No constraints on reference coherences are imposed. -/
theorem shifted_kernel_coset (check : W →+ S) (e : W)
    {ρ : Matrix (W × R) (W × R) ℂ} (hρ : Supported {x | check x = 0} ρ) :
    Supported {x | check x = check e} (shiftBack (-e) ρ) := by
  intro u v h
  change ρ (u.1 + -e, u.2) (v.1 + -e, v.2) = 0
  apply hρ
  have hcheck (x : W) (hx : check (x + -e) = 0) : check x = check e := by
    rwa [← sub_eq_add_neg, map_sub, sub_eq_zero] at hx
  exact h.imp (fun hu hr => hu (hcheck _ hr)) (fun hv hr => hv (hcheck _ hr))

/-- Multiplication by a diagonal amplitude on one data register only,
with its conjugate on the other register. -/
def modulate (f : W → ℂ) (ρ : Matrix (W × R) (W × R) ℂ) :
    Matrix (W × R) (W × R) ℂ :=
  fun u v => f u.1 * ρ u v * star (f v.1)

omit [AddCommGroup W] in
theorem modulate_supported (f : W → ℂ) (E : Set W)
    {ρ : Matrix (W × R) (W × R) ℂ} (hρ : Supported E ρ) :
    Supported E (modulate f ρ) := by
  intro u v h
  simp [modulate, hρ u v h]

/-- A raw report in a nonempty bank index cannot be compatible with
two different syndromes. This statement does not assert independence
between different fault paths. -/
theorem branch_cross_cosets_zero {B : Type*} [Fintype B] [Nonempty B]
    (check : W →+ S) (c : ℂ) (raw : B → W) {a b : S} (hab : a ≠ b)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : ∀ u v, check u.1 ≠ a ∨ check v.1 ≠ b → ρ u v = 0) :
    branch check c raw ρ = 0 := by
  classical
  let j : B := Classical.choice inferInstance
  ext u v
  by_cases hu : check u.1 = a
  · by_cases hv : check v.1 = b
    · have hreport : check (raw j) ≠ check u.1 ∨ check (raw j) ≠ check v.1 := by
        by_cases h : check (raw j) = check u.1
        · exact Or.inr (fun h' => hab (hu.symm.trans (h.symm.trans (h'.trans hv))))
        · exact Or.inl h
      simpa only [Matrix.zero_apply] using branch_support check c raw ρ j hreport
    · simp [branch, hρ u v (Or.inr hv)]
  · simp [branch, hρ u v (Or.inl hu)]

omit [AddCommGroup W] in
/-- Conjugation of the data register is linear in the joint operator,
including an unnormalized postmeasurement branch. -/
theorem conjData_smul [Fintype W] (U : Matrix W W ℂ) (a : ℂ)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    conjData U (a • ρ) = a • conjData U ρ := by
  ext u v
  change (∑ x : W, ∑ y : W, U u.1 x * (a * ρ (x, u.2) (y, v.2)) * star (U v.1 y)) =
    a * ∑ x : W, ∑ y : W, U u.1 x * ρ (x, u.2) (y, v.2) * star (U v.1 y)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

end Translation

section Fourier

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {R : Type*}

local notation "W" => I → ZMod p

/-- A diagonal Weyl phase with argument given in rotated coordinates.
Its physical coefficient on site i is c_i z_i, not z_i itself. -/
noncomputable def phaseModulate (c : I → (ZMod p)ˣ) (z : W)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    Matrix (W × R) (W × R) ℂ :=
  modulate (fun x => QuditPauli.phaseChar p (weightedPair c z x)) ρ

/-- The modulation is the joint operator conjugation by the physical
phase-error matrix, with onsite exponents obtained by the Fourier weights. -/
theorem phaseModulate_eq_phaseError (c : I → (ZMod p)ˣ) (z : W)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    phaseModulate c z ρ =
      conjData (syndromePhaseError p (fun i => (c i : ZMod p) * z i)) ρ := by
  classical
  have hc (x : W) :
      QuditPauli.phaseChar p (weightedPair c z x) =
        ∏ i, QuditPauli.phaseChar p (((c i : ZMod p) * z i) * x i) := by
    rw [weightedPair, AddChar.map_sum_eq_prod]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  ext u v
  simp [phaseModulate, modulate, conjData, syndromePhaseError, Matrix.diagonal_apply,
    hc, apply_ite, ite_mul]

/-- The weighted Fourier kernel is symmetric; the coefficients are
local field scalars in both arguments. -/
theorem weightedFourier_row_swap (c : I → (ZMod p)ˣ) (x y : W) :
    (weightedFourierCircuit p c).op x y = (weightedFourierCircuit p c).op y x := by
  simp only [weightedFourierCircuit_op]
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  ring

/-- For the positive-exponent Fourier convention, modulation in the
original frame reindexes the rotated matrix at y+z, so the displaced
rotated ket has error -z. -/
theorem forwardFourier_row_phase (c : I → (ZMod p)ˣ) (y z x : W) :
    (weightedFourierCircuit p c).op (y + z) x =
      QuditPauli.phaseChar p (weightedPair c z x) * (weightedFourierCircuit p c).op y x := by
  rw [weightedFourier_row_swap c (y + z) x]
  rw [forwardFourier_col_add c x y z, weightedPair_comm c x z,
    weightedFourier_row_swap c x y]

/-- The measured rotated syndrome is that of the negative displacement,
including for off-diagonal data/reference operators. -/
theorem forward_phaseModulate (c : I → (ZMod p)ˣ) (z : W)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    conjData (weightedFourierCircuit p c).op (phaseModulate c z ρ) =
      shiftBack z (conjData (weightedFourierCircuit p c).op ρ) := by
  ext u v
  unfold conjData shiftBack
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [forwardFourier_row_phase, phaseModulate, modulate, star_mul']
  ring

end Fourier

section Native

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {S T R : Type} [AddCommGroup S] [AddCommGroup T]

local notation "W" => I → ZMod p

/-- After native forward Fourier, a known incoming phase error is
supported on a single displaced complementary-code coset. -/
theorem rotated_modulation_coset
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (check : W →+ S) (hker : ∀ w, check w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (z : W) {ρ : Matrix (W × R) (W × R) ℂ}
    (hρ : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    let c := polynomialFourierWeights p α hα hα₀
    Supported {x | check x = check (-z)}
      (conjData (weightedFourierCircuit p c).op (phaseModulate c z ρ)) := by
  dsimp only
  rw [forward_phaseModulate]
  have hh := rotated_supported α hα hα₀ hm hρ
  have hk : Supported {x | check x = 0}
      (conjData (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op ρ) := by
    intro u v huv
    exact hh u v (huv.imp (fun hu huC => hu ((hker _).mpr huC))
      (fun hv hvC => hv ((hker _).mpr hvC)))
  simpa only [neg_neg] using shifted_kernel_coset check (-z) hk

/-- Even when the raw phase report is retained, the reduced output on
a correctable fixed Weyl sector is proportional to the original
logical/reference operator. The proportionality factor depends on the
sector and the raw record, not on the logical input. -/
theorem phaseBranch_correct_modulation [Finite R]
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (check : W →+ S) (hker : ∀ w, check w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (j : I) (reserve : W → ℂ)
    (hreserve : ∑ w : W, reserve w * star (reserve w) = 1)
    {D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    {z : W} (hz : hammingNorm (-z) ≤ q) (hb : hammingNorm (-z) + q < D)
    (raw : I → W) (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    let w := polynomialFourierWeights p α hα hα₀
    let U := weightedFourierCircuit p w
    conjData U.adjoint.op (physicalBranch check (reedSolomon α (2 * d + 1))
      q order c raw reserve (conjData U.op (phaseModulate w z ρ))) =
      (rawMultiplier check c raw (-z) * star (rawMultiplier check c raw (-z))) • ρ := by
  dsimp only
  rw [physicalBranch_correctable check _ hker q order hn hall c j reserve hreserve
    hD hz hb raw _ (rotated_modulation_coset α hα hα₀ hm check hker z hρ),
    forward_phaseModulate, shiftBack_comp, neg_add_cancel, shiftBack_zero, conjData_smul,
    UnitaryCircuit.op_adjoint,
    conjData_adjoint_left_inverse _ (Matrix.mem_unitaryGroup_iff'.mp
      (weightedFourierCircuit p _).op_mem_unitaryGroup)]

/-- The nonzero rotated coset is corrected by the same native
minimum-leader circuit as an ordinary dit error. All raw outcomes are
summed, and the final adjoint is the actual transversal inverse layer. -/
theorem sum_phaseBranch_correct_modulation [Finite R]
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (check : W →+ S) (hker : ∀ w, check w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (j : I) (reserve : W → ℂ)
    (hreserve : ∑ w : W, reserve w * star (reserve w) = 1)
    (hc : ∑ w : W, target check c w * star (target check c w) = 1)
    {D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    {z : W} (hz : hammingNorm (-z) ≤ q) (hb : hammingNorm (-z) + q < D)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    let w := polynomialFourierWeights p α hα hα₀
    let U := weightedFourierCircuit p w
    conjData U.adjoint.op (∑ raw : I → W,
      physicalBranch check (reedSolomon α (2 * d + 1)) q order c raw reserve
        (conjData U.op (phaseModulate w z ρ))) = ρ := by
  dsimp only
  rw [sum_physicalBranch_correctable check _ hker q order hn hall c j reserve hreserve
    hD hz hb hc _ (rotated_modulation_coset α hα hα₀ hm check hker z hρ),
    forward_phaseModulate, shiftBack_comp, neg_add_cancel, shiftBack_zero,
    UnitaryCircuit.op_adjoint]
  apply conjData_adjoint_left_inverse
  exact Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p _).op_mem_unitaryGroup

/-- The full clean addressed recovery corrects a fixed incoming Weyl
translation and modulation on an encoded state. The shifted and modulated
input may be entangled with the reference. -/
theorem sum_twoPhysicalHalves_correct_weyl [Finite R]
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hdit : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hphase : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order) (j : I)
    (cx cz : ℂ) (reserveDit reservePhase : W → ℂ)
    (hreserveDit : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hreservePhase : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcx : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcz : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set W))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    {e z : W} (he : hammingNorm e ≤ qx) (hex : hammingNorm e + qx < DX)
    (hz : hammingNorm (-z) ≤ qz) (hzz : hammingNorm (-z) + qz < DZ)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : Supported (reedSolomon α (d + 1) : Set W) ρ)
    (hfixed : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    let w := polynomialFourierWeights p α hα hα₀
    let U := weightedFourierCircuit p w
    let σ := ∑ raw : I → W, physicalBranch checkDit (reedSolomon α (d + 1))
      qx order cx raw reserveDit (shiftBack (-e) (phaseModulate w z ρ))
    conjData U.adjoint.op (∑ raw : I → W,
      physicalBranch checkPhase (reedSolomon α (2 * d + 1)) qz order cz raw reservePhase
        (conjData U.op σ)) = ρ := by
  dsimp only
  have hs : Supported {x | checkDit x = 0} ρ := by
    intro u v huv
    exact hρ u v (huv.imp (fun hu huC => hu ((hdit _).mpr huC))
      (fun hv hvC => hv ((hdit _).mpr hvC)))
  have ht : Supported {x | checkDit x = checkDit e}
      (shiftBack (-e) (phaseModulate (polynomialFourierWeights p α hα hα₀) z ρ)) :=
    shifted_kernel_coset checkDit e (modulate_supported _ _ hs)
  rw [sum_physicalBranch_correctable checkDit _ hdit qx order hn hall cx j reserveDit
    hreserveDit hDX he hex hcx _ ht, shiftBack_comp, add_neg_cancel, shiftBack_zero]
  exact sum_phaseBranch_correct_modulation α hα hα₀ hm checkPhase hphase qz order hn hall
    cz j reservePhase hreservePhase hcz hDZ hz hzz ρ hfixed

end Native

end FTQCLean.AharonovBenOr.CleanWeylPreservation
