/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FaultLocations

/-!
# Location semantics for the weighted Fourier pair

A location replaces one onsite factor in the evaluated native layer.
The forward and inverse replacements both have exact pre- and
post-layer one-site forms. A faulty inverse layer acts on the
factored ideal output of the compiled complementary half.
-/

open Matrix QuantumCircuit

namespace FTQCLean.AharonovBenOr.RecoveryFaultLocations

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p

/-- Coordinates of the two weighted Fourier layers. Both directions use
exactly one weighted Fourier matrix per data site. -/
inductive FourierDirection
  | forward
  | inverse
  deriving DecidableEq

noncomputable def FourierDirection.factor (d : FourierDirection) (c : (ZMod p)ˣ) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  match d with
  | .forward => weightedFourier p c
  | .inverse => (weightedFourier p c)ᴴ

theorem FourierDirection.factor_unitary (d : FourierDirection) (c : (ZMod p)ˣ) :
    d.factor c ∈ Matrix.unitaryGroup (ZMod p) ℂ := by
  cases d with
  | forward => exact weightedFourier_unitary p c
  | inverse =>
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change ((weightedFourier p c)ᴴ)ᴴ * (weightedFourier p c)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (weightedFourier_unitary p c)

noncomputable def fourierLayer (d : FourierDirection) (c : I → (ZMod p)ˣ) : Matrix W W ℂ :=
  Matrix.piKronecker (fun j => d.factor (c j))

theorem fourierLayer_forward (c : I → (ZMod p)ˣ) :
    fourierLayer .forward c = (weightedFourierCircuit p c).op := by
  rw [weightedFourierCircuit, UnitaryCircuit.op_onsite]
  rfl

theorem fourierLayer_inverse (c : I → (ZMod p)ˣ) :
    fourierLayer .inverse c = (weightedFourierCircuit p c).adjoint.op := by
  rw [UnitaryCircuit.op_adjoint, ← fourierLayer_forward]
  exact (conjTranspose_piKronecker (fun j => weightedFourier p (c j))).symm

/-- A replacement of the single native gate at `i` in one of the two
layers. `F` can be any one-dit matrix, such as an individual Kraus term. -/
noncomputable def fourierReplacement (d : FourierDirection) (c : I → (ZMod p)ˣ)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) : Matrix W W ℂ :=
  Matrix.piKronecker (Function.update (fun j => d.factor (c j)) i F)

theorem fourierReplacement_post (d : FourierDirection) (c : I → (ZMod p)ˣ)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) :
    fourierReplacement d c i F =
      ManyBody.placeAt i (F * (d.factor (c i))ᴴ) * fourierLayer d c := by
  rw [fourierReplacement, fourierLayer, ManyBody.placeAt_eq_piKronecker, piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, mul_assoc]
    have hu : (d.factor (c i))ᴴ * d.factor (c i) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (d.factor_unitary (c i))
    rw [hu, mul_one]
  · simp only [Function.update_of_ne h, one_mul]

theorem fourierReplacement_pre (d : FourierDirection) (c : I → (ZMod p)ˣ)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) :
    fourierReplacement d c i F =
      fourierLayer d c * ManyBody.placeAt i ((d.factor (c i))ᴴ * F) := by
  rw [fourierReplacement, fourierLayer, ManyBody.placeAt_eq_piKronecker, piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, ← mul_assoc]
    have hu : d.factor (c i) * (d.factor (c i))ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (d.factor_unitary (c i))
    rw [hu, one_mul]
  · simp only [Function.update_of_ne h, mul_one]

/-- Data matrix multiplication also composes on the actual output layout. -/
theorem onData_mul {R : Type} (A B : Matrix W W ℂ) (ψ : R × Output I p → ℂ) :
    onData (A * B) ψ = onData A (onData B ψ) := by
  funext ⟨r, y⟩
  have hd (x : W) : readData (setData y x) = x := by
    funext j
    simp [readData, setData]
  have hs (x v : W) : setData (setData y x) v = setData y v := by
    funext ⟨j, s⟩
    by_cases h : s = .inr 0 <;> simp [setData, h]
  change ((A * B).mulVec (fun x => ψ (r, setData y x))) (readData y) =
    A.mulVec (fun x => B.mulVec (fun v => ψ (r, setData (setData y x) v))
      (readData (setData y x))) (readData y)
  simp only [hd, hs, Matrix.mulVec_mulVec]

/-- A data-local matrix is placed at the same named physical site
in the output bank. -/
theorem onData_placeAt {R : Type} (i : I) (A : Matrix (ZMod p) (ZMod p) ℂ)
    (ψ : R × Output I p → ℂ) :
    onData (ManyBody.placeAt i A) ψ =
      outputAction (ManyBody.placeAt (i, .inr 0) A) ψ := by
  funext ⟨r, y⟩
  change (ManyBody.placeAt i A).mulVec (fun x => ψ (r, setData y x)) (readData y) =
    (ManyBody.placeAt (i, .inr 0) A).mulVec (fun x => ψ (r, x)) y
  rw [ManyBody.placeAt_mulVec_apply, ManyBody.placeAt_mulVec_apply]
  apply Finset.sum_congr rfl
  intro b _
  have he : setData y (Function.update (readData y) i b) = Function.update y (i, .inr 0) b := by
    funext ⟨j, s⟩
    by_cases hs : s = .inr 0
    · subst s
      by_cases hj : j = i
      · subst j
        simp [setData]
      · simp [setData, readData, hj]
    · have hne : (j, s) ≠ (i, .inr 0) := fun h => hs (congrArg Prod.snd h)
      simp [setData, hs, hne]
  rw [he]
  rfl

/-- A single replacement in the inverse Fourier layer after ideal
repeated extraction and terminal use needs only the ordinary phase
radius. The raw branch keeps its exact, unnormalized coefficients. -/
theorem inverse_fourier_replacement_recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order)
    (c : I → (ZMod p)ˣ) (z b : W) (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) (raw : Record) :
    let ψ' : R × C → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψ (y.1, y.2.val)
    selectRaw raw (onData (fourierReplacement .inverse c i F)
      (runTail C visits (weightedFourierPhaseShift p c z) b ψ' (eval (tailGates C q order)))) ∈
      laneWeylSpan i ψ := by
  intro ψ'
  apply selectRaw_laneWeylSpan
  have he : hammingNorm (weightedFourierPhaseShift p c z) ≤ q := by
    simpa only [hammingNorm_weightedFourierPhaseShift] using hz
  have hde : ((2 * hammingNorm (weightedFourierPhaseShift p c z) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set W) := by
    simpa only [hammingNorm_weightedFourierPhaseShift] using hd
  rw [fourierReplacement_post, fourierLayer_inverse, onData_mul, onData_placeAt,
    runTail_ideal C q visits hn hall order ho hoa _ b he hde ψ',
    show extendCode C ψ' = _ from extendCode_restrict C _ hψ, onData_dataSpectator,
    wordFourier_cancel]
  apply outputAction_mem_laneWeylSpan
  apply ManyBody.supportedOperators_mono _ (ManyBody.placeAt_mem_supportedOperators _ _)
  exact Finset.singleton_subset_iff.mpr ((PrivateReports.mem_laneSites i _).mpr rfl)

private theorem wordAction_pauli {R : Type} (P : QuditPauli p I) (ψ : R × W → ℂ) :
    wordAction (QuditPauli.toMatrix P) ψ =
      QuditPauli.phaseChar p P.phase • dataWeyl P.x P.z ψ := by
  funext ⟨r, y⟩
  change (QuditPauli.toMatrix P).mulVec (fun x => ψ (r, x)) y = _
  rw [pauli_mulVec]
  simp only [dataWeyl, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem wordPauli_single {i : I} (P : QuditPauli p I) (h : P.support ⊆ {i}) :
    P.x = Pi.single i (P.x i) ∧ P.z = Pi.single i (P.z i) := by
  have hz (j : I) (hj : j ≠ i) : P.x j = 0 ∧ P.z j = 0 := by
    have hp : j ∉ P.support := fun hj' => hj (Finset.mem_singleton.mp (h hj'))
    simpa only [GenPauli.mem_support, not_or, not_not] using hp
  constructor
  · funext j
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, (hz j hj).1]
  · funext j
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, (hz j hj).2]

private theorem forward_ideal_weyl {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order)
    (c : I → (ZMod p)ˣ) (a z b : W) (ψ : R × W → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) :
    let e := weightedFourierPhaseShift p c z
    onData (weightedFourierCircuit p c).adjoint.op
      (runInput C q visits order b (wordAction (weightedFourierCircuit p c).op
        (dataWeyl a z ψ))) =
      QuditPauli.phaseChar p (forwardPhase c a ⬝ᵥ e) •
        dataSpectator (dataWeyl a 0 ψ) (idealSpectator C q e b) := by
  intro e
  have he : hammingNorm e ≤ q := by simpa only [e, hammingNorm_weightedFourierPhaseShift] using hz
  have hdist : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
    simpa only [e, hammingNorm_weightedFourierPhaseShift] using hd
  have hforward := forwardFourier_dataWeyl c a z ψ
  dsimp only at hforward
  rw [hforward]
  simp only [map_smul]
  have hrec := runInput_dataWeyl C q visits hn hall order ho hoa e (forwardPhase c a) b he hdist
    (wordAction (weightedFourierCircuit p c).op ψ) hψ
  rw [hrec, onData_dataSpectator, inverseFourier_dataWeyl, wordFourier_cancel]
  have hshift : inverseShift c (forwardPhase c a) = a := by
    funext j
    change (c j : ZMod p) * a j / (c j : ZMod p) = a j
    field_simp [(c j).ne_zero]
  have hphase : inversePhase c (0 : W) = 0 := funext fun j => mul_zero _
  rw [hshift, hphase]
  simp only [dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rfl

/-- A forward Fourier replacement can introduce one extra phase before
the layer. After the ideal repeated correction, the residual is confined
to the faulty coordinate. The extra unit of phase weight is charged to
that Fourier location. -/
theorem forward_fourier_replacement_recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order)
    (c : I → (ZMod p)ˣ) (z b : W) (hz : hammingNorm z + 1 ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) (raw : Record) :
    selectRaw raw (onData (weightedFourierCircuit p c).adjoint.op
      (runInput C q visits order b (wordAction (fourierReplacement .forward c i F)
        (dataWeyl 0 z ψ)))) ∈ laneWeylSpan i ψ := by
  classical
  apply selectRaw_laneWeylSpan
  rw [fourierReplacement_pre, fourierLayer_forward, wordAction_mul]
  let A := ManyBody.placeAt (X := fun _ : I => ZMod p) i
    ((FourierDirection.forward.factor (c i))ᴴ * F)
  let V := wordAction (R := R) (weightedFourierCircuit p c).op
  let T := (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((runInput C q visits order b).comp V)
  let L : Matrix W W ℂ →ₗ[ℂ] (R × Output I p → ℂ) :=
    { toFun := fun M => T (wordAction M (dataWeyl 0 z ψ))
      map_add' := by
        intro M N
        rw [show wordAction (M + N) (dataWeyl 0 z ψ) =
            wordAction M (dataWeyl 0 z ψ) + wordAction N (dataWeyl 0 z ψ) by
          funext ⟨r, x⟩
          exact congrFun (Matrix.add_mulVec _ _ _) x, map_add]
      map_smul' := by
        intro a M
        rw [show wordAction (a • M) (dataWeyl 0 z ψ) = a • wordAction M (dataWeyl 0 z ψ) by
          funext ⟨r, x⟩
          exact congrFun (Matrix.smul_mulVec _ _ _) x, map_smul]
        rfl }
  have hspan := GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) ({i} : Finset I)
  have hA : A ∈ Submodule.span ℂ ((fun P : QuditPauli p I => QuditPauli.toMatrix P) ''
      {P | P.support ⊆ {i}}) := by
    rw [hspan]
    exact ManyBody.placeAt_mem_supportedOperators _ _
  change A ∈ (laneWeylSpan i ψ).comap L
  refine (Submodule.span_le.mpr ?_) hA
  rintro _ ⟨P, hP, rfl⟩
  let a := P.x i
  let s := P.z i
  have ha : P.x = Pi.single i a := (wordPauli_single P hP).1
  have hs : P.z = Pi.single i s := (wordPauli_single P hP).2
  let z' := Pi.single i s + z
  have hw : hammingNorm z' ≤ q := (hammingNorm_add_single_le z i s).trans hz
  have hw' : 2 * hammingNorm z' + 1 ≤ 2 * q + 1 := by omega
  have hcast : ((2 * hammingNorm z' + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast hw'
  have hev : wordAction (QuditPauli.toMatrix P) (dataWeyl 0 z ψ) =
      QuditPauli.phaseChar p P.phase • dataWeyl (Pi.single i a) (Pi.single i s + z) ψ := by
    rw [wordAction_pauli, dataWeyl_phase_dataWeyl]
    rw [ha, hs]
  change T (wordAction (QuditPauli.toMatrix P) (dataWeyl 0 z ψ)) ∈ laneWeylSpan i ψ
  rw [hev, map_smul]
  apply Submodule.smul_mem
  have hterm :
      T (dataWeyl (Pi.single i a) z' ψ) =
        QuditPauli.phaseChar p (forwardPhase c (Pi.single i a) ⬝ᵥ
          weightedFourierPhaseShift p c z') •
        dataSpectator (dataWeyl (Pi.single i a) 0 ψ)
          (idealSpectator C q (weightedFourierPhaseShift p c z') b) :=
    forward_ideal_weyl C q visits hn hall order ho hoa c (Pi.single i a) z' b ψ hψ hw
      (hcast.trans hd)
  rw [hterm]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨((a, 0), idealSpectator C q (weightedFourierPhaseShift p c z') b), ?_⟩
  change dataSpectator (dataWeyl (Pi.single i a) (Pi.single i 0) ψ) _ = _
  rw [Pi.single_zero]

end FTQCLean.AharonovBenOr.RecoveryFaultLocations
