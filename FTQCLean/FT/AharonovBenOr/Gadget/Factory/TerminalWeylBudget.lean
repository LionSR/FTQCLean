/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SingleTargetBudget

/-!
# Separate dit and phase budgets for a terminal data Weyl

After a native one-source fault and clean complementary source, a fixed
component of the exact prefix has a data translation on the marked
diagonal and no data phase label. A following one-site data Weyl can
therefore occupy two dit coordinates, but only one phase coordinate.
-/

open Finset Matrix

namespace FTQCLean.AharonovBenOr.FactoryTerminalWeylBudget

open FactorySingleTargetBudget FactoryCompiledRecovery CompiledRecoveryAttachment
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultSets
open RecoveryLaneFault RecoveryFaultLocations RecoveryMultiTargetWeyl FactoryTargetPair
open RecoveryPairWeylBank (profile)
open ManyBody

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "P" => QuditPauli p I
local notation "Small" => {U : P // GenPauli.weight U ≤ 1}
local notation "Banks" => OtherPorts I p × OtherPorts I p
local notation "Joint" => R × W → ℂ
local notation "Out" => (R × OtherPorts I p) × JointExtractionFault.Output I p → ℂ

/-- Fixing both raw banks does not measure or normalize the retained state. -/
def bankKet (η : Out) (u : Banks) : Joint :=
  fun y => dataSlice p η y.1 u y.2

/-- The final dit label includes the prefix shift and the later Weyl shift. -/
def ditLabel (j k : I) (a b : ZMod p) : W :=
  Pi.single k a + Pi.single j b

/-- A one-dit phase profile costs at most one phase error. -/
theorem phaseLabel_weight (k : I) (z : ZMod p) :
    hammingNorm (Pi.single k z : W) ≤ 1 := by
  by_cases h : z = 0 <;> simp [h, hammingNorm_single]

/-- The two shifts may collide, but the cost never exceeds two. -/
theorem ditLabel_weight (j k : I) (a b : ZMod p) :
    hammingNorm (ditLabel j k a b) ≤ 2 := by
  unfold ditLabel
  exact (hammingNorm_add_le _ _).trans
    (Nat.add_le_add (phaseLabel_weight k a) (phaseLabel_weight j b))

variable [Fintype R]

/-- This is the complex coefficient of a fixed prefix component, not its probability. -/
noncomputable def bankAmplitude (C D : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (j k : I) (U : Small) (u : Banks) : ℂ :=
  let a := profile j k U.val.x 0
  let t := profile j k U.val.z 0
  let f := weightedFourierPhaseShift p c (phaseKick t)
  let x := Pi.single j (-(U.val.x j))
  (QuditPauli.phaseChar p U.val.phase * QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ f)) *
    (outputBank C qX bX 0 a t u.1 * idealSpectator D qZ f bZ u.2)

theorem bankKet_nativeTerm (C D : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (j k : I)
    (B : R → R → Small → ℂ) (v : Joint) (U : Small) (u : Banks) :
    bankKet (nativeTerm C D qX qZ c bX bZ j k B v U) u =
      bankAmplitude C D qX qZ c bX bZ j k U u •
        dataWeyl (Pi.single j (-(U.val.x j))) 0 (transfer B U v) := by
  funext ⟨r, y⟩
  exact congrFun (nativeTerm_dataSlice C D qX qZ c bX bZ j k B v U r u) y

omit [Fintype R] in
/-- A data-only Weyl leaves the fixed reports alone. Its phase convention
agrees with the physical word matrix, including the overall phase label. -/
theorem wordAction_pauli (Q : P) (v : Joint) :
    wordAction (QuditPauli.toMatrix Q) v =
      QuditPauli.phaseChar p Q.phase • dataWeyl Q.x Q.z v := by
  funext ⟨r, y⟩
  change (QuditPauli.toMatrix Q *ᵥ (fun x => v (r,x))) y = _
  rw [pauli_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, dataWeyl, mul_assoc]

omit [DecidableEq I] [Fintype R] in
theorem dataWeyl_smul (a z : W) (b : ℂ) (v : Joint) :
    dataWeyl a z (b • v) = b • dataWeyl a z v := by
  funext ⟨r, y⟩
  simp only [dataWeyl, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact terminal Weyl product, before the trailing recovery. The
phase from commuting the old translation past the new phase is retained. -/
theorem terminal_component (C D : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (j k l : I)
    (B : R → R → Small → ℂ) (v : Joint) (U : Small) (u : Banks)
    (a z h : ZMod p) :
    let Q : P := ⟨Pi.single l a, Pi.single l z, h⟩
    let x := Pi.single j (-(U.val.x j))
    let ω := QuditPauli.phaseChar p h
    let γ := QuditPauli.phaseChar p (Q.z ⬝ᵥ x)
    wordAction (QuditPauli.toMatrix Q)
      (bankKet (nativeTerm C D qX qZ c bX bZ j k B v U) u) =
        (ω * bankAmplitude C D qX qZ c bX bZ j k U u * γ) •
          dataWeyl (ditLabel j l a (-(U.val.x j))) Q.z (transfer B U v) := by
  dsimp only
  rw [wordAction_pauli, bankKet_nativeTerm, dataWeyl_smul, dataWeyl_mul, add_zero]
  simp only [smul_smul, mul_assoc, ditLabel]

omit [DecidableEq I] in
/-- The reference transfer may be performed before polynomial encoding.
This is stronger than a support statement and does not suppose the
reference is separable from the logical input. -/
theorem transfer_polynomial (B : R → R → Small → ℂ) (U : Small) (α : W)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × ZMod p → ℂ) :
    transfer B U (polynomialJointKet α h₀ d ψ) =
      polynomialJointKet α h₀ d (fun y => ∑ r : R, B r y.1 U * ψ (r, y.2)) := by
  funext ⟨r, x⟩
  simp only [transfer, polynomialJointKet, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The two asymmetric radii for the polynomial block. The dit proof
does not require the two locations to be distinct. -/
theorem polynomial_radii (α : W) (ha : Function.Injective α) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (j l : I) (a b z : ZMod p) :
    ((2 * hammingNorm (ditLabel j l a b) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (d + 1) : Set W) ∧
    ((2 * hammingNorm (Pi.single l z : W) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W) := by
  have he := ditLabel_weight j l a b
  have hz := phaseLabel_weight l z
  exact ⟨radius_le_minDist p α ha (k := d + 1) (q := hammingNorm (ditLabel j l a b))
      (by omega) (by omega),
    radius_le_minDist p α ha (k := 2 * d + 1) (q := hammingNorm (Pi.single l z : W))
      (by omega) (by omega)⟩

/-- All coefficients of a component after the final data Weyl and two
ideal raw correction branches. In particular it retains the Weyl
commutator phase and both freshly extracted syndrome amplitudes. -/
noncomputable def recoveredAmplitude (C D : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ rX rZ : W) (j k l : I)
    (U : Small) (u : Banks) (a z h : ZMod p) : ℂ :=
  let x := Pi.single j (-(U.val.x j))
  let e := ditLabel j l a (-(U.val.x j))
  let f := weightedFourierPhaseShift p c (Pi.single l z)
  (QuditPauli.phaseChar p h * bankAmplitude C D qX qZ c bX bZ j k U u *
    QuditPauli.phaseChar p ((Pi.single l z : W) ⬝ᵥ x)) *
    syndromeTarget C.toAddSubgroup (rX - e) * syndromeTarget D.toAddSubgroup (rZ - f)

omit [DecidableEq I] in
/-- Two nonzero raw coefficients in the correctable radius have the
same error label. This uses the code distance, not agreement of copies. -/
theorem same_label_of_raw (C : LinearCode (ZMod p) I) (raw e e' : W)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (he' : ((2 * hammingNorm e' + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hn : syndromeTarget C.toAddSubgroup (raw - e) ≠ 0)
    (hn' : syndromeTarget C.toAddSubgroup (raw - e') ≠ 0) : e = e' := by
  have hmem (v : W) (h : syndromeTarget C.toAddSubgroup (raw - v) ≠ 0) :
      raw - v ∈ C := by
    by_contra hh
    apply h
    exact ite_eq_right (show raw - v ∉ C.toAddSubgroup from hh)
  exact (correctionLeader_eq_error C raw e (hmem e hn) he).symm.trans
    (correctionLeader_eq_error C raw e' (hmem e' hn') he')

/-- Even when the full amplitude contains many source and final-operator
terms, the fresh raw record distinguishes the combined shift and
rotated phase labels of all nonzero terms. It need not identify how
a common label was assembled. -/
theorem recoveredAmplitude_same_labels (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ rX rZ : W) (j k l : I) (u : Banks)
    (U V : Small) (a z h a' z' h' : ZMod p) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h ≠ 0 →
    recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l V u a' z' h' ≠ 0 →
    ditLabel j l a (-(U.val.x j)) = ditLabel j l a' (-(V.val.x j)) ∧
      weightedFourierPhaseShift p c (Pi.single l z) =
        weightedFourierPhaseShift p c (Pi.single l z') := by
  intro C D c hn hn'
  obtain ⟨he, hz⟩ := polynomial_radii α ha hm hd j l a (-(U.val.x j)) z
  obtain ⟨he', hz'⟩ := polynomial_radii α ha hm hd j l a' (-(V.val.x j)) z'
  have hcoeff (T : Small) (a₀ z₀ h₀' : ZMod p)
      (ht : recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l T u a₀ z₀ h₀' ≠ 0) :
      syndromeTarget C.toAddSubgroup (rX - ditLabel j l a₀ (-(T.val.x j))) ≠ 0 ∧
      syndromeTarget D.toAddSubgroup
        (rZ - weightedFourierPhaseShift p c (Pi.single l z₀)) ≠ 0 := by
    constructor
    · intro H
      exact ht (by simp only [recoveredAmplitude, H, mul_zero, zero_mul])
    · intro H
      exact ht (by simp only [recoveredAmplitude, H, mul_zero])
  obtain ⟨hX, hZ⟩ := hcoeff U a z h hn
  obtain ⟨hX', hZ'⟩ := hcoeff V a' z' h' hn'
  exact ⟨same_label_of_raw C rX _ _ he he' hX hX',
    same_label_of_raw D rZ _ _
      (by rwa [hammingNorm_weightedFourierPhaseShift])
      (by rwa [hammingNorm_weightedFourierPhaseShift]) hZ hZ'⟩

/-- At length `3*d+1`, ideal trailing correction removes both errors
on every raw branch of the codified component. The logical input is
unchanged; the reference transfer is kept as a linear map. -/
theorem terminal_component_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ rX rZ : W) (j k l : I) (B : R → R → Small → ℂ)
    (ψ : R × ZMod p → ℂ) (U : Small) (u : Banks) (a z h : ZMod p) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    let v := polynomialJointKet α h₀ d ψ
    let Q : P := ⟨Pi.single l a, Pi.single l z, h⟩
    idealPhaseBranch c D rZ (idealDitBranch C rX
      (wordAction (QuditPauli.toMatrix Q)
        (bankKet (nativeTerm C D d (d / 2) c bX bZ j k B v U) u))) =
      recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h • transfer B U v := by
  intro C D c v Q
  let e := ditLabel j l a (-(U.val.x j))
  let q : W := Pi.single l z
  have hC : ∀ y, transfer B U v y ≠ 0 → y.2 ∈ C :=
    transfer_supported B U v (C : Set W) (polynomialJointKet_support α h₀ d ψ)
  have hD : ∀ y, wordAction (weightedFourierCircuit p c).op (transfer B U v) y ≠ 0 →
      y.2 ∈ D := by
    rw [transfer_fourier]
    have hr : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D := by
      simpa only [v, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
        polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
    exact transfer_supported B U _ (D : Set W) hr
  obtain ⟨he, hz⟩ := polynomial_radii α ha hm hd j l a (-(U.val.x j)) z
  have hterm := terminal_component C D d (d / 2) c bX bZ j k l B v U u a z h
  change wordAction (QuditPauli.toMatrix Q) (bankKet
      (nativeTerm C D d (d / 2) c bX bZ j k B v U) u) = _ at hterm
  rw [hterm, map_smul, map_smul]
  change _ = recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h • _
  dsimp only [Q]
  rw [idealDitBranch_dataWeyl C rX e q _ hC he, map_smul,
    idealPhaseBranch_dataWeyl c D rZ 0 q _ hD hz,
    dataWeyl_zero]
  have h0 : forwardPhase c (0 : W) = 0 := by
    funext i
    simp [forwardPhase]
  simp only [recoveredAmplitude, h0, zero_dotProduct, AddChar.map_zero_eq_one,
    one_mul, smul_smul, mul_assoc, e, q]

omit [Fintype R] in
/-- Taking fixed-bank slices preserves finite coherent sums. -/
theorem bankKet_sum {T : Type} (s : Finset T) (v : T → Out) (u : Banks) :
    bankKet (∑ i ∈ s, v i) u = ∑ i ∈ s, bankKet (v i) u := by
  funext y
  simp only [bankKet, dataSlice, Finset.sum_apply]

omit [Fintype I] [DecidableEq I] [Fintype R] in
/-- Encoding is linear in the joint logical/reference amplitudes.
Keeping the summation outside the encoder avoids expanding either
polynomial basis or syndrome amplitudes in downstream proofs. -/
theorem polynomialJointKet_weightedSum {T : Type} [Fintype T]
    (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (c : T → ℂ) (ψ : T → R × ZMod p → ℂ) :
    (∑ i, c i • polynomialJointKet α h₀ d (ψ i)) =
      polynomialJointKet α h₀ d (fun y => ∑ i, c i * ψ i y) := by
  funext ⟨r, x⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polynomialJointKet,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

set_option maxHeartbeats 700000 in
-- The raw-record and word indices are nested dependent types.
/-- The actual fine-branch input has a coherent recovered logical
state with a single combined linear update on the reference. No
fine source, terminal-Weyl or raw record is resampled. -/
theorem terminal_expansion_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ rX rZ : W) (j k l : I) (B : R → R → Small → ℂ)
    (ψ : R × ZMod p → ℂ) (u : Banks) (a z h : ZMod p) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    let v := polynomialJointKet α h₀ d ψ
    let Q : P := ⟨Pi.single l a, Pi.single l z, h⟩
    idealPhaseBranch c D rZ (idealDitBranch C rX
      (wordAction (QuditPauli.toMatrix Q)
        (bankKet (nativeExpansion C D d (d / 2) c bX bZ j k B v) u))) =
      polynomialJointKet α h₀ d (fun y => ∑ U : Small,
        recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h *
          ∑ r : R, B r y.1 U * ψ (r, y.2)) := by
  intro C D c v Q
  rw [nativeExpansion, bankKet_sum, map_sum, map_sum, map_sum]
  simp_rw [show ∀ U : Small, idealPhaseBranch c D rZ (idealDitBranch C rX
      (wordAction (QuditPauli.toMatrix Q)
        (bankKet (nativeTerm C D d (d / 2) c bX bZ j k B v U) u))) =
      recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h • transfer B U v
    from fun U => terminal_component_recovered α ha h₀ hm hd bX bZ rX rZ j k l B ψ U u a z h]
  rw [← polynomialJointKet_weightedSum]
  apply Finset.sum_congr rfl
  intro U _
  change _ • transfer B U (polynomialJointKet α h₀ d ψ) = _
  rw [transfer_polynomial]



/-- The matrix of a labeled terminal Weyl on a single data coordinate. -/
noncomputable def terminalMatrix (l : I) (a z h : ZMod p) : Matrix W W ℂ :=
  QuditPauli.toMatrix (⟨Pi.single l a, Pi.single l z, h⟩ : P)

/-- Any matrix supported on this single data coordinate admits a
coherent sum of terminal Weyls. In particular the matrix may be a
single nonunitary Kraus operator. -/
theorem terminalMatrix_span (l : I) (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) {l}) :
    ∃ β : (ZMod p × ZMod p × ZMod p) → ℂ,
      M = ∑ t, β t • terminalMatrix l t.1 t.2.1 t.2.2 := by
  let T := fun t : ZMod p × ZMod p × ZMod p => terminalMatrix l t.1 t.2.1 t.2.2
  have hs := GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) ({l} : Finset I)
  have h' : M ∈ Submodule.span ℂ ((fun Q : P => QuditPauli.toMatrix Q) ''
      {Q | Q.support ⊆ {l}}) := by
    rw [hs]
    exact hM
  have hsub : (fun Q : P => QuditPauli.toMatrix Q) '' {Q | Q.support ⊆ {l}} ⊆
      Set.range T := by
    rintro _ ⟨Q, hQ, rfl⟩
    refine ⟨(Q.x l, Q.z l, Q.phase), ?_⟩
    have hx : Pi.single l (Q.x l) = Q.x := by
      funext i
      by_cases hi : i = l
      · subst i
        simp
      · rw [Pi.single_eq_of_ne hi]
        apply Eq.symm
        by_contra hn
        exact hi (Finset.mem_singleton.mp (hQ (GenPauli.mem_support.mpr (Or.inl hn))))
    have hz : Pi.single l (Q.z l) = Q.z := by
      funext i
      by_cases hi : i = l
      · subst i
        simp
      · rw [Pi.single_eq_of_ne hi]
        apply Eq.symm
        by_contra hn
        exact hi (Finset.mem_singleton.mp (hQ (GenPauli.mem_support.mpr (Or.inr hn))))
    change QuditPauli.toMatrix (⟨Pi.single l (Q.x l), Pi.single l (Q.z l), Q.phase⟩ : P) = _
    rw [hx, hz]
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (Submodule.span_mono hsub h')
  exact ⟨β, hβ.symm⟩

/-- Linearity in the data-only operator is distinct from coherence
of the vector already present in the prefix. -/
def terminalAction (v : Joint) : Matrix W W ℂ →ₗ[ℂ] (R × W → ℂ) where
  toFun M := wordAction M v
  map_add' M N := by
    funext ⟨r, x⟩
    exact congrFun (Matrix.add_mulVec M N (fun y => v (r, y))) x
  map_smul' a M := by
    funext ⟨r, x⟩
    exact congrFun (Matrix.smul_mulVec a M (fun y => v (r, y))) x

/-- A complex matrix on the reference acts the same way on every
logical basis amplitude. It need not be normalized branchwise. -/
noncomputable def referenceAction (T : Matrix R R ℂ) (ψ : R × ZMod p → ℂ) :
    R × ZMod p → ℂ := fun y => ∑ r : R, T y.1 r * ψ (r, y.2)

/-- The order of the sums can be reorganized into a single reference
matrix; no logical basis label enters any matrix entry. -/
theorem referenceAction_coeff {S T L : Type} [Fintype S] [Fintype T]
    (a : S → T → ℂ) (B : R → R → T → ℂ) (ψ : R × L → ℂ) (r : R) (x : L) :
    (∑ i : S × T, a i.1 i.2 * ∑ r₀, B r₀ r i.2 * ψ (r₀, x)) =
      ∑ r₀, (∑ i : S × T, a i.1 i.2 * B r₀ r i.2) * ψ (r₀, x) := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  exact Finset.sum_comm

set_option maxHeartbeats 700000 in
-- The raw-record and word indices are nested dependent types.
/-- Uniform in the logical input: for fixed prefix coefficients and
a fixed fine terminal operator and record, one reference matrix
accounts for the whole branch. It would be weaker to choose such a
matrix anew for each logical vector. -/
theorem terminal_matrix_referenceOnly (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ rX rZ : W) (j k l : I) (B : R → R → Small → ℂ)
    (u : Banks) (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) {l}) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ A : Matrix R R ℂ, ∀ ψ : R × ZMod p → ℂ,
      idealPhaseBranch c D rZ (idealDitBranch C rX (wordAction M
        (bankKet (nativeExpansion C D d (d / 2) c bX bZ j k B
          (polynomialJointKet α h₀ d ψ)) u))) =
        polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C D c
  obtain ⟨β, hβ⟩ := terminalMatrix_span l M hM
  let r (t : ZMod p × ZMod p × ZMod p) (U : Small) :=
    recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u t.1 t.2.1 t.2.2
  refine ⟨fun b a => ∑ i : (ZMod p × ZMod p × ZMod p) × Small,
    (β i.1 * r i.1 i.2) * B a b i.2, fun ψ => ?_⟩
  let w := bankKet (nativeExpansion C D d (d / 2) c bX bZ j k B
    (polynomialJointKet α h₀ d ψ)) u
  change idealPhaseBranch c D rZ (idealDitBranch C rX (terminalAction w M)) = _
  rw [hβ, map_sum]
  simp only [map_smul, map_sum]
  have ht (t : ZMod p × ZMod p × ZMod p) :
      idealPhaseBranch c D rZ (idealDitBranch C rX
        (terminalAction w (terminalMatrix l t.1 t.2.1 t.2.2))) =
        polynomialJointKet α h₀ d (fun y => ∑ U : Small,
          r t U * ∑ a : R, B a y.1 U * ψ (a, y.2)) :=
    terminal_expansion_recovered α ha h₀ hm hd bX bZ rX rZ j k l B ψ u t.1 t.2.1 t.2.2
  simp only [ht]
  have hsum (y : R × ZMod p) :
      (∑ t, β t * ∑ U : Small, r t U * ∑ a : R, B a y.1 U * ψ (a, y.2)) =
        referenceAction (fun b a => ∑ i : (ZMod p × ZMod p × ZMod p) × Small,
          (β i.1 * r i.1 i.2) * B a b i.2) ψ y := by
    calc
      _ = ∑ t, ∑ U : Small, (β t * r t U) * ∑ a : R, B a y.1 U * ψ (a, y.2) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ i : (ZMod p × ZMod p × ZMod p) × Small,
          (β i.1 * r i.1 i.2) * ∑ a : R, B a y.1 i.2 * ψ (a, y.2) :=
        (Fintype.sum_prod_type (fun i : (ZMod p × ZMod p × ZMod p) × Small =>
          (β i.1 * r i.1 i.2) * ∑ a : R, B a y.1 i.2 * ψ (a, y.2))).symm
      _ = _ := referenceAction_coeff (fun t U => β t * r t U) B ψ y.1 y.2
  rw [polynomialJointKet_weightedSum,
    show (fun y : R × ZMod p => ∑ t, β t * ∑ U : Small,
      r t U * ∑ a : R, B a y.1 U * ψ (a, y.2)) = _ from funext hsum]


variable [DecidableEq R]

open FactoryInitialization FactoryTargetPair RecoveryFaultLocations

set_option maxHeartbeats 700000 in
-- The raw-record and word indices are nested dependent types.
/-- The uniform statement for the two *actual* source alternatives,
with the second initialized cleanly, and an arbitrary supported final
data matrix. The extra recovery is ideal and both new raw records are
fixed. This does not include faults in the original correction tail. -/
theorem native_terminal_referenceOnly (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit (ZMod p)) (j k l : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ rX rZ : W) (u : Banks) (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) {l}) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ A : Matrix R R ℂ, ∀ ψ : R × ZMod p → ℂ,
      idealPhaseBranch c D rZ (idealDitBranch C rX (wordAction M
        (bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
          j k hjk bX bZ ψ (i₁, i₂)) u))) =
        polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C D c
  obtain ⟨B, hB⟩ := one_native_polynomial_uniform sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂
    K j k hjk i₁ i₂ bX bZ
  obtain ⟨A, hA⟩ := terminal_matrix_referenceOnly α ha h₀ hm hd bX bZ rX rZ j k l B u M hM
  refine ⟨A, fun ψ => ?_⟩
  have h : polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ ψ (i₁, i₂) =
      nativeExpansion C D d (d / 2) c bX bZ j k B (polynomialJointKet α h₀ d ψ) := hB ψ
  rw [h]
  exact hA ψ

end FTQCLean.AharonovBenOr.FactoryTerminalWeylBudget
