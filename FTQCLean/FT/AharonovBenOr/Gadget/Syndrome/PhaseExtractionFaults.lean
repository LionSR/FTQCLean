/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.JointExtractionFault
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanCorrection

/-!
# Joint faults in the phase extraction

Joint faults of the copies and the SUM gates in the complementary extraction, and extraction banks
with shifts and phases.
-/

/-!
## Joint copy-SUM faults in the complementary recovery half

A weighted inverse Fourier layer transports the coherent fixed-record
Weyl span of the repeated-extraction circuit back to the original data
basis. The Fourier layers act on the data, with all report, reserve,
workspace and reference sites retained.
-/

section

open Matrix QuantumCircuit
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.JointPhaseExtractionFault

open JointExtractionFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Apply a data matrix while the reference labels are spectators. -/
def wordAction {R : Type} (M : Matrix (Word I p) (Word I p) ℂ) :
    (R × Word I p → ℂ) →ₗ[ℂ] (R × Word I p → ℂ) where
  toFun ψ y := M.mulVec (fun x => ψ (y.1, x)) y.2
  map_add' ψ φ := by
    funext ⟨r, y⟩
    exact congrFun (Matrix.mulVec_add _ _ _) y
  map_smul' c ψ := by
    funext ⟨r, y⟩
    exact congrFun (Matrix.mulVec_smul _ _ _) y

theorem wordAction_mul {R : Type} (M N : Matrix (Word I p) (Word I p) ℂ)
    (ψ : R × Word I p → ℂ) :
    wordAction (M * N) ψ = wordAction M (wordAction N ψ) := by
  funext ⟨r, y⟩
  exact (congrFun (Matrix.mulVec_mulVec _ _ _) y).symm

private theorem wordAction_one {R : Type} (ψ : R × Word I p → ℂ) :
    wordAction 1 ψ = ψ := by
  funext ⟨r, y⟩
  exact congrFun (Matrix.one_mulVec _) y

/-- The phase-free Weyl acts by first phasing the input then translating it. -/
noncomputable def dataWeyl {R : Type} (a z : Word I p) (ψ : R × Word I p → ℂ) :
    R × Word I p → ℂ :=
  fun y => QuditPauli.phaseChar p (z ⬝ᵥ (y.2 - a)) * ψ (y.1, y.2 - a)

/-- Shift and phase labels of the inverse Fourier image. -/
def inverseShift (c : I → (ZMod p)ˣ) (z : Word I p) : Word I p :=
  fun i => z i / (c i : ZMod p)

/-- Phase label of the inverse Fourier image of a shift. -/
def inversePhase (c : I → (ZMod p)ˣ) (a : Word I p) : Word I p :=
  fun i => -(c i : ZMod p) * a i

omit [Fintype I] [DecidableEq I] in
private theorem inverseShift_mul (c : I → (ZMod p)ˣ) (z : Word I p) (i : I) :
    inverseShift c z i * (c i : ZMod p) = z i :=
  div_mul_cancel₀ _ (c i).ne_zero

/-- Exact inverse Fourier transport of a phase-free Weyl. The scalar
records the order of the Weyl factors and is part of the coherent ket. -/
theorem inverseFourier_dataWeyl {R : Type} (c : I → (ZMod p)ˣ)
    (a z : Word I p) (ψ : R × Word I p → ℂ) :
    wordAction (weightedFourierCircuit p c).adjoint.op (dataWeyl a z ψ) =
      QuditPauli.phaseChar p (-(z ⬝ᵥ a)) •
        dataWeyl (inverseShift c z) (inversePhase c a)
          (wordAction (weightedFourierCircuit p c).adjoint.op ψ) := by
  classical
  let F := (weightedFourierCircuit p c).adjoint.op
  funext ⟨r, y⟩
  change (∑ x, F y x * dataWeyl a z ψ (r, x)) =
    QuditPauli.phaseChar p (-(z ⬝ᵥ a)) *
      (QuditPauli.phaseChar p (inversePhase c a ⬝ᵥ (y - inverseShift c z)) *
        ∑ x, F (y - inverseShift c z) x * ψ (r, x))
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => F y x * dataWeyl a z ψ (r, x))]
  simp only [Finset.mul_sum]
  have hadd (x : Word I p) : Equiv.addRight a x = x + a := rfl
  apply Finset.sum_congr rfl
  intro x _
  rw [hadd, dataWeyl, add_sub_cancel_right]
  rw [show F y (x + a) = _ from weightedFourierCircuit_adjoint_op p c y (x + a),
    show F (y - inverseShift c z) x = _ from
      weightedFourierCircuit_adjoint_op p c (y - inverseShift c z) x]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← AddChar.map_sum_eq_prod]
  let K : ℂ := (((Real.sqrt p : ℝ) : ℂ)⁻¹) ^ Fintype.card I
  change (K * _) * (_ * ψ (r, x)) = _ * (_ * (K * _ * ψ (r, x)))
  rw [show (K * _) * (_ * ψ (r, x)) = K *
    (QuditPauli.phaseChar p (∑ i, -(y i * ((c i : ZMod p) * (x + a) i))) *
      QuditPauli.phaseChar p (z ⬝ᵥ x)) * ψ (r, x) by ring]
  rw [show _ * (_ * (K * _ * ψ (r, x))) = K *
    (QuditPauli.phaseChar p (-(z ⬝ᵥ a)) *
      QuditPauli.phaseChar p (inversePhase c a ⬝ᵥ (y - inverseShift c z)) *
      QuditPauli.phaseChar p (∑ i, -((y - inverseShift c z) i * ((c i : ZMod p) * x i)))) *
      ψ (r, x) by ring]
  simp only [← AddChar.map_add_eq_mul]
  congr 3
  simp only [dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -(y i * ((c i : ZMod p) * (x i + a i))) + z i * x i =
    -(z i * a i) + (-(c i : ZMod p) * a i) * (y i - inverseShift c z i) +
      -((y i - inverseShift c z i) * ((c i : ZMod p) * x i))
  linear_combination -(x i + a i) * inverseShift_mul c z i

/-- Read the data coordinates from the compiled recovery's physical basis. -/
def readData (y : Output I p) : Word I p := fun i => y (i, .inr 0)

/-- Set exactly the data coordinates, retaining the other physical registers. -/
def setData (y : Output I p) (x : Word I p) : Output I p :=
  fun (i, s) => if s = .inr 0 then x i else y (i, s)

/-- Replacing the reported data word keeps every spectator port. -/
theorem setData_reported (C : LinearCode (ZMod p) I) (q : ℕ)
    (x d b : Word I p) (raw : Raw I p) :
    setData (PrivateReports.reported C q ((d, b), raw)) x =
      PrivateReports.reported C q ((x, b), raw) := by
  funext ⟨i, s⟩
  by_cases h : s = .inr 0
  · subst s
    simp [setData]
    rfl
  · rw [setData, ite_eq_right h]
    cases s with
    | inl s => rfl
    | inr k =>
      have hk : k ≠ 0 := fun h' => h (congrArg Sum.inr h')
      change (if k = 0 then d i else if k = 1 then b i else 0) =
        (if k = 0 then x i else if k = 1 then b i else 0)
      simp only [ite_eq_right hk]

private theorem readData_setData (y : Output I p) (x : Word I p) :
    readData (setData y x) = x := by
  funext i
  simp [readData, setData]

private theorem setData_readData (y : Output I p) : setData y (readData y) = y := by
  funext ⟨i, s⟩
  by_cases h : s = .inr 0
  · subst s
    simp [setData, readData]
  · simp [setData, h]

private theorem setData_setData (y : Output I p) (x d : Word I p) :
    setData (setData y x) d = setData y d := by
  funext ⟨i, s⟩
  by_cases h : s = .inr 0 <;> simp [setData, h]

/-- Apply a data operator on the physical output of the compiled schedule.
The other physical ports and the live reference are spectators. -/
def onData {R : Type} (M : Matrix (Word I p) (Word I p) ℂ) :
    (R × Output I p → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun ψ y := M.mulVec (fun x => ψ (y.1, setData y.2 x)) (readData y.2)
  map_add' ψ φ := by
    funext ⟨r, y⟩
    exact congrFun (Matrix.mulVec_add _ _ _) (readData y)
  map_smul' c ψ := by
    funext ⟨r, y⟩
    exact congrFun (Matrix.mulVec_smul _ _ _) (readData y)

/-- The physical ports other than data in the compiled output. -/
abbrev OtherPorts (I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  {s : PrivateReports.Site I p // s.2 ≠ .inr 0} → ZMod p

/-- Reindex output basis words into data and all other physical ports. -/
def outputSplit : Output I p ≃ Word I p × OtherPorts I p where
  toFun y := (readData y, fun s => y s.val)
  invFun y := fun s => if h : s.2 = .inr 0 then y.1 s.1 else y.2 ⟨s, h⟩
  left_inv y := by
    funext ⟨i, s⟩
    by_cases h : s = .inr 0
    · subst s
      rfl
    · exact dite_eq_right h
  right_inv y := by
    apply Prod.ext
    · funext i
      rfl
    · funext s
      exact dite_eq_right s.property

private theorem outputSplit_setData (y : Output I p) (x : Word I p) :
    outputSplit (setData y x) = (x, (outputSplit y).2) := by
  apply Prod.ext (readData_setData y x)
  funext s
  exact ite_eq_right s.property

/-- The data action is exactly the given circuit matrix tensored with
identity on the named remaining ports. -/
theorem onData_eq_tensor {R : Type} (M : Matrix (Word I p) (Word I p) ℂ)
    (ψ : R × Output I p → ℂ) (r : R) (y : Output I p) :
    onData M ψ (r, y) = ((M ⊗ₖ (1 : Matrix (OtherPorts I p) (OtherPorts I p) ℂ)).reindex
      outputSplit.symm outputSplit.symm).mulVec (fun x => ψ (r, x)) y := by
  classical
  let K := M ⊗ₖ (1 : Matrix (OtherPorts I p) (OtherPorts I p) ℂ)
  change _ = ∑ x, ((K.reindex outputSplit.symm outputSplit.symm) y x) * ψ (r, x)
  rw [← Equiv.sum_comp outputSplit.symm
    (fun x => ((K.reindex outputSplit.symm outputSplit.symm) y x) * ψ (r, x))]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Fintype.sum_prod_type, K, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (∑ x, M (readData y) x * ψ (r, setData y x)) = _
  apply Finset.sum_congr rfl
  intro x _
  rw [← outputSplit_setData y x, Equiv.symm_apply_apply]
  rfl

/-- Reading a retained raw record commutes with an arbitrary data matrix. -/
theorem selectRaw_onData {R : Type} (M : Matrix (Word I p) (Word I p) ℂ)
    (raw : Raw I p) (ψ : R × Output I p → ℂ) :
    selectRaw raw (onData M ψ) = onData M (selectRaw raw ψ) := by
  classical
  funext ⟨r, y⟩
  have hr (x : Word I p) : PrivateReports.readRaw (setData y x) = PrivateReports.readRaw y := rfl
  change (if PrivateReports.readRaw y = raw then
      M.mulVec (fun x => ψ (r, setData y x)) (readData y) else 0) =
    M.mulVec (fun x => if PrivateReports.readRaw (setData y x) = raw then
      ψ (r, setData y x) else 0) (readData y)
  simp only [hr]
  split_ifs
  · rfl
  · exact (congrFun (Matrix.mulVec_zero M) _).symm

/-- Embed one raw branch into its actual physical report, reserve and
workspace ports, with an arbitrary coherent data/reference vector. -/
noncomputable def atRaw {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (raw : Raw I p) :
    (R × Word I p → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun ψ y := if y.2 = PrivateReports.reported C q ((readData y.2, b), raw) then
    ψ (y.1, readData y.2) else 0
  map_add' ψ φ := by
    funext ⟨r, y⟩
    change (if y = PrivateReports.reported C q ((readData y, b), raw) then
      ψ (r, readData y) + φ (r, readData y) else 0) = _
    change _ =
      (if y = PrivateReports.reported C q ((readData y, b), raw) then
        ψ (r, readData y) else 0) +
      (if y = PrivateReports.reported C q ((readData y, b), raw) then
        φ (r, readData y) else 0)
    by_cases h : y = PrivateReports.reported C q ((readData y, b), raw)
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, add_zero]
  map_smul' c ψ := by
    funext ⟨r, y⟩
    change (if y = PrivateReports.reported C q ((readData y, b), raw) then
      c * ψ (r, readData y) else 0) = _
    change _ = c * (if y = PrivateReports.reported C q ((readData y, b), raw) then
      ψ (r, readData y) else 0)
    by_cases h : y = PrivateReports.reported C q ((readData y, b), raw)
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, mul_zero]

theorem onData_atRaw {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (raw : Raw I p) (M : Matrix (Word I p) (Word I p) ℂ)
    (ψ : R × Word I p → ℂ) :
    onData M (atRaw C q b raw ψ) = atRaw C q b raw (wordAction M ψ) := by
  classical
  funext ⟨r, y⟩
  have hset (x : Word I p) :
      setData y x = PrivateReports.reported C q ((x, b), raw) ↔
        y = PrivateReports.reported C q ((readData y, b), raw) := by
    constructor
    · intro h
      have hh := congrArg (fun s => setData s (readData y)) h
      rwa [setData_setData, setData_readData, setData_reported] at hh
    · intro h
      exact (congrArg (fun s => setData s x) h).trans (setData_reported _ _ _ _ _ _)
  change M.mulVec (fun x => if setData y x =
        PrivateReports.reported C q ((readData (setData y x), b), raw) then
      ψ (r, readData (setData y x)) else 0) (readData y) = _
  simp only [readData_setData, hset]
  change _ = if y = PrivateReports.reported C q ((readData y, b), raw) then
    M.mulVec (fun x => ψ (r, x)) (readData y) else 0
  split_ifs with h
  · rfl
  · exact congrFun (Matrix.mulVec_zero M) _

/-- Extend a ket on codewords to the ambient physical data word space. -/
noncomputable def extendCode {R : Type} (C : LinearCode (ZMod p) I)
    (ψ : R × C → ℂ) : R × Word I p → ℂ := by
  classical
  exact fun (r, x) => if hx : x ∈ C then ψ (r, ⟨x, hx⟩) else 0

omit [Fintype I] [DecidableEq I] in
theorem extendCode_restrict {R : Type} (C : LinearCode (ZMod p) I)
    (ψ : R × Word I p → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    extendCode C (fun y => ψ (y.1, y.2.val)) = ψ := by
  classical
  funext ⟨r, x⟩
  by_cases h : x ∈ C
  · simp [extendCode, h]
  · rw [show ψ (r, x) = 0 from not_not.mp (fun hne => h (hψ (r, x) hne))]
    simp [extendCode, h]

section

noncomputable local instance codeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- A fixed raw branch is the coherent sum over codewords translated
by a physical data Weyl. -/
theorem atRaw_weyl_sum {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (ψ : R × C → ℂ) (raw : Raw I p) (a z : Word I p) :
    (fun y : R × Output I p => ∑ t : C,
      if y.2 = PrivateReports.reported C q ((t.val + a, b), raw) then
        QuditPauli.phaseChar p (z ⬝ᵥ t.val) * ψ (y.1, t) else 0) =
      atRaw C q b raw (dataWeyl a z (extendCode C ψ)) := by
  classical
  funext ⟨r, y⟩
  let x := readData y - a
  have htag (t : C) :
      y = PrivateReports.reported C q ((t.val + a, b), raw) ↔
        y = PrivateReports.reported C q ((readData y, b), raw) ∧ t.val = x := by
    constructor
    · intro h
      have hread : readData y = t.val + a := congrArg readData h
      exact ⟨by rw [hread, h], eq_sub_of_add_eq hread.symm⟩
    · rintro ⟨h, hx⟩
      rwa [hx, sub_add_cancel]
  change (∑ t : C, if y = PrivateReports.reported C q ((t.val + a, b), raw) then
    QuditPauli.phaseChar p (z ⬝ᵥ t.val) * ψ (r, t) else 0) = _
  simp_rw [htag]
  change _ = if y = PrivateReports.reported C q ((readData y, b), raw) then
    QuditPauli.phaseChar p (z ⬝ᵥ x) * extendCode C ψ (r, x) else 0
  by_cases h : y = PrivateReports.reported C q ((readData y, b), raw)
  · rw [ite_eq_left h]
    have ht (t : C) : (y = PrivateReports.reported C q ((readData y, b), raw) ∧
        t.val = x) ↔ t.val = x := ⟨And.right, fun hv => ⟨h, hv⟩⟩
    simp_rw [ht]
    by_cases hx : x ∈ C
    · let t : C := ⟨x, hx⟩
      have hf (s : C) : s.val = x ↔ s = t :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      rw [extendCode, dite_eq_left hx]
      simp only [hf, Finset.sum_ite_eq', Finset.mem_univ, ite_true, t]
    · rw [extendCode, dite_eq_right hx, mul_zero]
      apply Finset.sum_eq_zero
      intro t _
      apply ite_eq_right
      intro hv
      exact hx (hv ▸ t.property)
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro t _
    exact ite_eq_right fun hv => h hv.1

end

theorem rawContribution_atRaw {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (i : I) (ψ : R × C → ℂ) (raw : Raw I p) (a z : ZMod p) :
    rawContribution C q b i ψ raw a z =
      atRaw C q b raw (dataWeyl (Pi.single i a) (Pi.single i z) (extendCode C ψ)) := by
  rw [← atRaw_weyl_sum]
  simp only [single_dotProduct]
  rfl

omit [Fintype I] in
/-- Weighted inverse shift keeps a single coordinate. -/
theorem inverseShift_single (c : I → (ZMod p)ˣ) (i : I) (z : ZMod p) :
    inverseShift c (Pi.single i z) = Pi.single i (z / (c i : ZMod p)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [inverseShift]
  · simp [inverseShift, Pi.single_eq_of_ne h]

omit [Fintype I] in
/-- Weighted inverse phase keeps a single coordinate. -/
theorem inversePhase_single (c : I → (ZMod p)ˣ) (i : I) (a : ZMod p) :
    inversePhase c (Pi.single i a) = Pi.single i (-(c i : ZMod p) * a) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [inversePhase]
  · simp [inversePhase, Pi.single_eq_of_ne h]

/-- Undo the native data rotation with the reference untouched. -/
theorem wordFourier_cancel {R : Type} (c : I → (ZMod p)ˣ)
    (ψ : R × Word I p → ℂ) :
    wordAction (weightedFourierCircuit p c).adjoint.op
      (wordAction (weightedFourierCircuit p c).op ψ) = ψ := by
  have h : (weightedFourierCircuit p c).opᴴ * (weightedFourierCircuit p c).op = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p c).op_mem_unitaryGroup
  rw [← wordAction_mul, UnitaryCircuit.op_adjoint, h, wordAction_one]

private theorem wordFourier_cancel_forward {R : Type} (c : I → (ZMod p)ˣ)
    (ψ : R × Word I p → ℂ) :
    wordAction (weightedFourierCircuit p c).op
      (wordAction (weightedFourierCircuit p c).adjoint.op ψ) = ψ := by
  have h : (weightedFourierCircuit p c).op * (weightedFourierCircuit p c).opᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (weightedFourierCircuit p c).op_mem_unitaryGroup
  rw [← wordAction_mul, UnitaryCircuit.op_adjoint, h, wordAction_one]

/-- The phase label created in the rotated basis by a dit shift. -/
def forwardPhase (c : I → (ZMod p)ˣ) (a : Word I p) : Word I p :=
  fun i => (c i : ZMod p) * a i

theorem forwardFourier_dataWeyl {R : Type} (c : I → (ZMod p)ˣ)
    (a z : Word I p) (ψ : R × Word I p → ℂ) :
    let e := weightedFourierPhaseShift p c z
    let t := forwardPhase c a
    wordAction (weightedFourierCircuit p c).op (dataWeyl a z ψ) =
      QuditPauli.phaseChar p (t ⬝ᵥ e) •
        dataWeyl e t (wordAction (weightedFourierCircuit p c).op ψ) := by
  intro e t
  have ha : inverseShift c t = a := by
    funext i
    change (c i : ZMod p) * a i / (c i : ZMod p) = a i
    field_simp [(c i).ne_zero]
  have hz : inversePhase c e = z := by
    funext i
    change -(c i : ZMod p) * (-z i / (c i : ZMod p)) = z i
    field_simp [(c i).ne_zero]
  let U := wordAction (R := R) (weightedFourierCircuit p c).op
  have h := congrArg U (inverseFourier_dataWeyl c e t (U ψ))
  change U (wordAction (weightedFourierCircuit p c).adjoint.op (dataWeyl e t (U ψ))) = _ at h
  rw [show U _ = dataWeyl e t (U ψ) from wordFourier_cancel_forward c _,
    map_smul, ha, hz, show wordAction (weightedFourierCircuit p c).adjoint.op (U ψ) = ψ
      from wordFourier_cancel c ψ] at h
  change U (dataWeyl a z ψ) = _
  rw [h, smul_smul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_smul]

theorem phase_dataWeyl {R : Type} (z : Word I p) (ψ : R × Word I p → ℂ) :
    wordAction (syndromePhaseError p z) ψ = dataWeyl 0 z ψ := by
  funext ⟨r, x⟩
  change (syndromePhaseError p z).mulVec (fun y => ψ (r, y)) x = _
  rw [syndromePhaseError, Matrix.mulVec_diagonal, ← AddChar.map_sum_eq_prod]
  simp [dataWeyl, dotProduct]

omit [DecidableEq I] in
theorem dataWeyl_phase_dataWeyl {R : Type} (a s z : Word I p) (ψ : R × Word I p → ℂ) :
    dataWeyl a s (dataWeyl 0 z ψ) = dataWeyl a (s + z) ψ := by
  funext ⟨r, x⟩
  simp only [dataWeyl, sub_zero, add_dotProduct, AddChar.map_add_eq_mul, mul_assoc]

/-- The physical fixed-record span of one-coordinate data Weyls. -/
noncomputable def recordedDataSpan {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (raw : Raw I p) (i : I) (ψ : R × Word I p → ℂ) :
    Submodule ℂ (R × Output I p → ℂ) :=
  Submodule.span ℂ (Set.range fun az : ZMod p × ZMod p =>
    atRaw C q b raw (dataWeyl (Pi.single i az.1) (Pi.single i az.2) ψ))

/-- Transport the joint fixed-record Weyl span through the native inverse
Fourier layer. Each basis coefficient keeps the exact Weyl-order phase. -/
theorem inverseFourier_recordedDataSpan {R : Type} (c : I → (ZMod p)ˣ)
    (C : LinearCode (ZMod p) I) (q : ℕ) (b : Word I p) (raw : Raw I p) (i : I)
    (ψ : R × Word I p → ℂ) (w : R × Output I p → ℂ)
    (hw : w ∈ recordedDataSpan C q b raw i (wordAction (weightedFourierCircuit p c).op ψ)) :
    onData (weightedFourierCircuit p c).adjoint.op w ∈ recordedDataSpan C q b raw i ψ := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a, z⟩, rfl⟩ := hy
    change onData _ (atRaw C q b raw (dataWeyl (Pi.single i a) (Pi.single i z)
      (wordAction (weightedFourierCircuit p c).op ψ))) ∈ _
    rw [onData_atRaw, inverseFourier_dataWeyl, wordFourier_cancel,
      inverseShift_single, inversePhase_single, map_smul]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(z / (c i : ZMod p), -(c i : ZMod p) * a), rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ t hx

/-- For an input phase error, the actual initial native Fourier layer yields
the dit shift loaded into the repeated-extraction schedule. -/
theorem forwardFourier_phaseInput {R : Type} (c : I → (ZMod p)ˣ) (z : Word I p)
    (ψ : R × Word I p → ℂ) :
    wordAction (weightedFourierCircuit p c).op (wordAction (syndromePhaseError p z) ψ) =
      wordAction (ReversibleArithmetic.forwardMatrix
        (Equiv.addRight (weightedFourierPhaseShift p c z)))
        (wordAction (weightedFourierCircuit p c).op ψ) := by
  rw [← wordAction_mul, ← wordAction_mul, weightedFourierCircuit_phaseError]

/-- One arbitrary physical replacement inside the Fourier-conjugate
repeated recovery. The raw record is retained through both layers.
The supplied targets and reserve are the same resident resources as in
dit recovery, in the rotated basis. -/
theorem phase_replacement_raw_recovered {R : Type} (f : Cut I)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : RepeatedExtraction.Site I I => ZMod p) f.ports)
    (hn : f.visits.Nodup) (hall : ∀ v, v ∈ f.visits)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (c : I → (ZMod p)ˣ) (z b : Word I p) (hz : hammingNorm z + 1 ≤ q)
    (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order)
    (ψ : R × Word I p → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 →
      y.2 ∈ reedSolomon α k) (raw : Raw I p) :
    let C := reedSolomon α k
    let g := FeedbackGate.addressed (RepeatedExtraction.extractionGate (p := p) (f.report, f.wire))
    let e := weightedFourierPhaseShift p c z
    let ψ' : R × C → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψ (y.1, y.2.val)
    onData (weightedFourierCircuit p c).adjoint.op
      (selectRaw raw (faultMap C q order e b f ψ' (F * g.opᴴ))) ∈
      recordedDataSpan C q b raw f.wire ψ := by
  classical
  intro C g e ψ'
  apply inverseFourier_recordedDataSpan
  have he : hammingNorm e + 1 ≤ q := by
    simpa [e, hammingNorm_weightedFourierPhaseShift] using hz
  have h := replacement_raw_recovered f F hF hn hall α hα hk hkm hq e b he order ho hoa ψ' raw
  change selectRaw raw (faultMap C q order e b f ψ' (F * g.opᴴ)) ∈
    Submodule.span ℂ (Set.range fun az : ZMod p × ZMod p =>
      rawContribution C q b f.wire ψ' raw az.1 az.2) at h
  have hspan : (Set.range fun az : ZMod p × ZMod p =>
      rawContribution C q b f.wire ψ' raw az.1 az.2) ⊆
      recordedDataSpan C q b raw f.wire (wordAction (weightedFourierCircuit p c).op ψ) := by
    rintro _ ⟨⟨a, s⟩, rfl⟩
    change rawContribution C q b f.wire ψ' raw a s ∈ _
    rw [rawContribution_atRaw, show extendCode C ψ' = _ from extendCode_restrict C _ hψ]
    exact Submodule.subset_span ⟨(a, s), rfl⟩
  exact (Submodule.span_le.mpr hspan) h

/-- The actual polynomial weights rotate encoded logical/reference kets
into the complementary evaluation code. This uses the exact evaluated
Fourier amplitudes of each logical basis ket. -/
theorem polynomial_rotated_support {R : Type} (α : Word I p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (ψ : R × ZMod p → ℂ) :
    ∀ y, wordAction (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op
      (polynomialJointKet α hα₀ d ψ) y ≠ 0 → y.2 ∈ reedSolomon α (Fintype.card I - d) := by
  classical
  rintro ⟨r, x⟩ h
  by_contra hcode
  apply h
  let U := (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op
  change U.mulVec (fun y => polynomialJointKet α hα₀ d ψ (r, y)) x = 0
  have hs : (fun y => polynomialJointKet α hα₀ d ψ (r, y)) =
      ∑ a : ZMod p, ψ (r, a) • polynomialLabelKet α hα₀ d a := by
    funext y
    simp only [polynomialJointKet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hs, Matrix.mulVec_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [Matrix.mulVec_smul, Pi.smul_apply, polynomialFourier_labelKet_apply α hα hα₀ hd,
    ite_eq_right hcode, smul_zero]

/-- The published phase half at block length `3*d+1`. Each repeated
copy target is supplied in the rotation of the degree-`d` zero-label
state, which evaluates to the required degree-`2*d` uniform target. -/
theorem polynomial_phase_replacement {R : Type} (f : Cut I)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : RepeatedExtraction.Site I I => ZMod p) f.ports)
    (hn : f.visits.Nodup) (hall : ∀ v, v ∈ f.visits)
    (α : Word I p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (z b : Word I p) (hz : hammingNorm z + 1 ≤ d / 2)
    (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order)
    (ψ : R × ZMod p → ℂ) (raw : Raw I p) :
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α hα hα₀
    let g := FeedbackGate.addressed (RepeatedExtraction.extractionGate (p := p) (f.report, f.wire))
    let v := polynomialJointKet α hα₀ d ψ
    let ψ' : R × D → ℂ := fun y => wordAction (weightedFourierCircuit p c).op v (y.1, y.2.val)
    selectRaw raw (onData (weightedFourierCircuit p c).adjoint.op
      (faultMap D (d / 2) order (weightedFourierPhaseShift p c z) b f ψ' (F * g.opᴴ))) ∈
      recordedDataSpan D (d / 2) b raw f.wire v := by
  intro D c g v ψ'
  rw [selectRaw_onData]
  apply phase_replacement_raw_recovered f F hF hn hall α hα (by omega) (by omega) (by omega)
    c z b hz order ho hoa v _ raw
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using
    polynomial_rotated_support α hα hα₀ (d := d) (by omega) ψ

end FTQCLean.AharonovBenOr.JointPhaseExtractionFault

end

/-!
## Shifted and phase-twisted extraction banks

Different banks can carry different displacements. At each raw record the
displacements determine the report cosets, not the logical input word.
Phases on pre-extraction bank words are split into a record factor and a
data factor; discarding the latter would in general change the channel.
-/

namespace FTQCLean.AharonovBenOr.ShiftedExtraction

open Matrix FeedbackGate AddressedFaultSupport QuantumCircuit
open CleanRawSyndromeInstrument CleanNativeReserve
open RecoveryCosetReserve CleanPhaseRange
open scoped BigOperators Matrix Kronecker

section Algebra

variable {W S B R : Type*} [AddCommGroup W] [AddCommGroup S] [Fintype B]

/-- At fixed bank report, ignore the scalar phase for the moment. -/
noncomputable def amp (check : W →+ S) (c : ℂ) (raw a : B → W) (x : W) : ℂ :=
  ∏ j, target check c (raw j - x - a j)

theorem amp_eq (check : W →+ S) (c : ℂ) (raw a : B → W) {x y : W}
    (h : check x = check y) :
    amp check c raw a x = amp check c raw a y := by
  classical
  unfold amp
  apply Finset.prod_congr rfl
  intro j hj
  simp [CleanRawSyndromeInstrument.target, map_sub, h]

theorem check_of_amp_ne_zero (check : W →+ S) (c : ℂ) (raw a : B → W) {e : W}
    (h : amp check c raw a e ≠ 0) (j : B) :
    check (raw j - (e + a j)) = 0 := by
  classical
  by_contra hn
  apply h
  unfold amp
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  have he : raw j - e - a j = raw j - (e + a j) := by abel
  rw [he, CleanRawSyndromeInstrument.target, ite_eq_right hn]

/-- A nonzero common raw report on a cross term constrains the sum of
the syndrome and the bank shift, not either contribution separately. -/
theorem shared_report_forces_total (check : W →+ S) (c₁ c₂ : ℂ) (raw a b : B → W)
    {e f : W} (h₁ : amp check c₁ raw a e ≠ 0)
    (h₂ : amp check c₂ raw b f ≠ 0) (j : B) :
    check (e + a j) = check (f + b j) := by
  have ha := check_of_amp_ne_zero check c₁ raw a h₁ j
  have hb := check_of_amp_ne_zero check c₂ raw b h₂ j
  rw [map_sub, sub_eq_zero] at ha hb
  exact ha.symm.trans hb

/-- Independent input-bank characters induce a common diagonal data
factor as well as a raw-record factor. This is an amplitude identity. -/
theorem factored_product (check : W →+ S) (c : ℂ) (raw a : B → W)
    (χ : B → W → ℂ) (hχ : ∀ j x y, χ j (x + y) = χ j x * χ j y) (x : W) :
    (∏ j, χ j (raw j - x) * target check c (raw j - x - a j)) =
      (∏ j, χ j (raw j)) * (∏ j, χ j (-x)) * amp check c raw a x := by
  classical
  simp only [sub_eq_add_neg, hχ, amp, Finset.prod_mul_distrib]

/-- The factor even holds when the input word lies outside the coset,
where the amplitudes on both sides are zero. -/
theorem factored_on_coset (check : W →+ S) (c : ℂ) (raw a : B → W)
    (χ : B → W → ℂ) (hχ : ∀ j x y, χ j (x + y) = χ j x * χ j y)
    (e : W) (ψ : W × R → ℂ) (hψ : ∀ u, check u.1 ≠ check e → ψ u = 0)
    (x : W) (r : R) :
    (∏ j, χ j (raw j - x) * target check c (raw j - x - a j)) * ψ (x, r) =
      ((∏ j, χ j (raw j)) * amp check c raw a e) *
        ((∏ j, χ j (-x)) * ψ (x, r)) := by
  rw [factored_product check c raw a χ hχ]
  by_cases hx : check x = check e
  · rw [amp_eq check c raw a hx]
    ring
  · have hz := hψ (x, r) hx
    simp [hz]

/-- Cross-syndrome raw branches can be discarded only when the total
syndromes differ on some bank. The two fault paths may share a report. -/
theorem shifted_cross_zero (check : W →+ S) (c₁ c₂ : ℂ) (raw a b : B → W)
    {e f : W} (j : B) (h : check (e + a j) ≠ check (f + b j)) :
    amp check c₁ raw a e * star (amp check c₂ raw b f) = 0 := by
  by_cases h₁ : amp check c₁ raw a e = 0
  · simp [h₁]
  by_cases h₂ : amp check c₂ raw b f = 0
  · simp [h₂]
  exact (h (shared_report_forces_total check c₁ c₂ raw a b h₁ h₂ j)).elim

/-- Contraction of a shared raw record on two coherent paths keeps
the cross coefficient from the two amplitudes, not a product of
probabilities. The reference indices are arbitrary and independent. -/
theorem retained_cross_entry (check : W →+ S) (c₁ c₂ : ℂ) (raw a b : B → W)
    (χ η : B → W → ℂ)
    (hχ : ∀ j x y, χ j (x + y) = χ j x * χ j y)
    (hη : ∀ j x y, η j (x + y) = η j x * η j y)
    (e f : W) (ψ ξ : W × R → ℂ)
    (hψ : ∀ u, check u.1 ≠ check e → ψ u = 0)
    (hξ : ∀ u, check u.1 ≠ check f → ξ u = 0) (u v : W × R) :
    ((∏ j, χ j (raw j - u.1) * target check c₁ (raw j - u.1 - a j)) * ψ u) *
      star ((∏ j, η j (raw j - v.1) * target check c₂ (raw j - v.1 - b j)) * ξ v) =
    (((∏ j, χ j (raw j)) * amp check c₁ raw a e) *
      star ((∏ j, η j (raw j)) * amp check c₂ raw b f)) *
    (((∏ j, χ j (-u.1)) * ψ u) * star ((∏ j, η j (-v.1)) * ξ v)) := by
  rcases u with ⟨x, r⟩
  rcases v with ⟨y, s⟩
  rw [factored_on_coset check c₁ raw a χ hχ e ψ hψ x r,
    factored_on_coset check c₂ raw b η hη f ξ hξ y s]
  simp only [star_mul]
  ring

end Algebra

section Native

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {S : Type*} [AddCommGroup S]

variable {R : Type} [Fintype R] [DecidableEq R]

local notation "W" => I → ZMod p

omit [DecidableEq I] in
/-- The physical weighted Fourier phase pairing is a character in
the bank word, so the abstract phase factorization applies to a Weyl term. -/
theorem weighted_character_mul (c : I → (ZMod p)ˣ) (z x y : W) :
    QuditPauli.phaseChar p (weightedPair c z (x + y)) =
      QuditPauli.phaseChar p (weightedPair c z x) *
        QuditPauli.phaseChar p (weightedPair c z y) := by
  rw [weightedPair_add_right, AddChar.map_add_eq_mul]

omit [DecidableEq I] in
/-- The data factor is the negative sum of all the bank phase exponents
at each site. A large number of banks does not enlarge its support. -/
theorem aggregate_data_phase (c : I → (ZMod p)ˣ) {B : Type*} [Fintype B]
    (z : B → W) (x : W) :
    (∏ j, QuditPauli.phaseChar p (weightedPair c (z j) (-x))) =
      QuditPauli.phaseChar p (weightedPair c (-∑ j, z j) x) := by
  rw [← AddChar.map_sum_eq_prod]
  congr 1
  simp only [weightedPair, Pi.neg_apply, mul_neg, ← Finset.sum_neg_distrib,
    Finset.sum_apply, neg_mul, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq I] [Fintype I] in
theorem aggregate_data_phase_support {B : Type*} [Fintype B] (z : B → W)
    (A : Finset I) (h : ∀ j i, i ∉ A → z j i = 0) :
    ∀ i, i ∉ A → (-∑ j, z j) i = 0 := by
  intro i hi
  simp [Finset.sum_apply, fun j => h j i hi]

/-- Pull the native addressed SUM matrix back through the fixed shifted
and phase-twisted bank kets. Nothing measures the data or reference. -/
theorem native_amplitude (check : W →+ S) (c : ℂ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ a, a ∈ visits)
    (a : I → W) (χ : I → W → ℂ) (hχ : ∀ j x y, χ j (x + y) = χ j x * χ j y)
    (e : W) (ψ : W × R → ℂ) (hψ : ∀ u, check u.1 ≠ check e → ψ u = 0)
    (r : R) (x : W) (raw : I → W) :
    (((1 : Matrix R R ℂ) ⊗ₖ eval (RepeatedExtraction.addressedExtraction visits)).mulVec
      (fun z =>
        let y := RepeatedExtraction.wordBasis z.2
        (∏ j : I, χ j (y.2 j) * target check c (y.2 j - a j)) * ψ (y.1, z.1)))
      (r, RepeatedExtraction.wordBasis.symm (x, raw)) =
      ((∏ j, χ j (raw j)) * amp check c raw a e) *
        ((∏ j, χ j (-x)) * ψ (x, r)) := by
  rw [RepeatedExtraction.extraction_raw_branch (R := R) visits hn hall
    (fun z => (∏ j : I, χ j (z.2.2 j) * target check c (z.2.2 j - a j)) * ψ (z.2.1, z.1))]
  exact factored_on_coset check c raw a χ hχ e ψ hψ x r

omit [DecidableEq I] in
/-- Each private decoder reads its own shifted bank, with a possibly
different leader from the other banks. -/
theorem bank_leader (check : W →+ S) (C : LinearCode (ZMod p) I)
    (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (c : ℂ) {q D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    {raw a : I → W} {e : W} (hm : amp check c raw a e ≠ 0)
    (j : I) (hw : hammingNorm (e + a j) ≤ q) (hb : hammingNorm (e + a j) + q < D) :
    correctionLeader C (raw j) = e + a j := by
  have hc := (hker _).mp (check_of_amp_ne_zero check c raw a hm j)
  exact accepted_eq_error C hD hc ((leader_weight_le C hc).trans hw) hb

/-- With the actual private report and recovery schedule, each accepted
lane subtracts its own leader and leaves its reserve unchanged. -/
theorem native_lane_accept (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (x b : W) (raw : I → W) (j : I) (h : hammingNorm (correctionLeader C (raw j)) ≤ q) :
    let out := terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw)))
    out.1 j = x j - correctionLeader C (raw j) j ∧ out.2 j = b j := by
  let input : RepeatedExtraction.Basis I I p := RepeatedExtraction.wordBasis.symm (x, raw)
  let coord := RepeatedExtraction.coordinateInputs C q input b
  have terminal := PrivateReports.reportAndUse_terminal C q order hn hall input b
  have lane (t : CoordinateRecovery.Port) :
      schedulePerm (PrivateReports.reportAndUse C q order)
          (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, t)) =
        schedulePerm (CoordinateRecovery.laneSchedule j) coord (j, t) := by
    have hh := congrFun terminal (j, t)
    change _ = schedulePerm (CoordinateRecovery.recoverySchedule order) coord (j, t) at hh
    rwa [CoordinateRecovery.recoverySchedule_apply order hn j (hall j)] at hh
  have hw : coord (j, .work) = 0 := rfl
  have hr : coord (j, .reject) = 0 := by
    change (if q < hammingNorm (correctionLeader C (raw j)) then 1 else 0) = 0
    rw [ite_eq_right (not_lt.mpr h)]
  constructor
  · change schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, .data)) = _
    rw [lane, CoordinateRecovery.laneSchedule_accept j coord hr hw, Function.update_self]
    change x j + -correctionLeader C (raw j) j = _
    rw [sub_eq_add_neg]
  · change schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, .replacement)) = _
    rw [lane, CoordinateRecovery.laneSchedule_accept j coord hr hw,
      Function.update_of_ne (by simp : ((j, .replacement) : CoordinateRecovery.Site I) ≠
        (j, .data))]
    rfl

omit [DecidableEq I] in
/-- Local faults are charged by the union of affected coordinates,
not by adding the individual weights of two overlapping shifts. -/
theorem shared_radius (A : Finset I) (e a : W)
    (he : ∀ i, i ∉ A → e i = 0) (ha : ∀ i, i ∉ A → a i = 0) :
    hammingNorm (e + a) ≤ A.card := by
  exact hammingNorm_le_card_of_forall_notMem fun i hi => by
    simp [he i hi, ha i hi]

/-- If the data and that bank have no extra shift on coordinate j, the
true terminal circuit restores the original coordinate under the shared
radius budget, without requiring the observed words to be equal. -/
theorem native_clean_coordinate (check : W →+ S) (C : LinearCode (ZMod p) I)
    (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (c : ℂ) {q D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    {raw a : I → W} {e d : W} (hm : amp check c raw a e ≠ 0)
    (x b : W) (j : I) (hw : hammingNorm (e + a j) ≤ q)
    (hb : hammingNorm (e + a j) + q < D) (ha : a j j = 0) (hd : d j = 0) :
    let out := terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e + d, b), raw)))
    out.1 j = x j ∧ out.2 j = b j := by
  have hl := bank_leader check C hker c hD hm j hw hb
  have hr : hammingNorm (correctionLeader C (raw j)) ≤ q := hl.symm ▸ hw
  obtain ⟨hlane, hreserve⟩ :=
    native_lane_accept C q order hn hall (x + e + d) b raw j hr
  refine ⟨hlane.trans ?_, hreserve⟩
  rw [hl]
  simp [ha, hd]

omit [DecidableEq I] in
/-- Two fault paths using the same raw report and staying within the
decoding radius have identical total errors at every such bank, even
if their incoming and bank displacements individually differ. -/
theorem shared_report_forces_leader (check : W →+ S) (C : LinearCode (ZMod p) I)
    (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (c₁ c₂ : ℂ) {q D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    {raw a b : I → W} {e f : W}
    (h₁ : amp check c₁ raw a e ≠ 0) (h₂ : amp check c₂ raw b f ≠ 0)
    (j : I) (hw₁ : hammingNorm (e + a j) ≤ q) (hw₂ : hammingNorm (f + b j) ≤ q)
    (hbudget : 2 * q < D) :
    e + a j = f + b j := by
  have hl₁ := bank_leader check C hker c₁ hD h₁ j hw₁ (by omega)
  have hl₂ := bank_leader check C hker c₂ hD h₂ j hw₂ (by omega)
  exact hl₁.symm.trans hl₂

/-- Count a shared set of columns once for every extraction bank. The
same support controls the residual of the actual clean private suffix. -/
theorem native_clean_outside (check : W →+ S) (C : LinearCode (ZMod p) I)
    (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (c : ℂ) {q D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    {raw a : I → W} {e d : W} (hm : amp check c raw a e ≠ 0)
    (x b : W) (A : Finset I) (hA : A.card ≤ q) (hbudget : 2 * q < D)
    (he : ∀ i, i ∉ A → e i = 0) (ha : ∀ j i, i ∉ A → a j i = 0)
    (hd : ∀ i, i ∉ A → d i = 0) :
    let out := terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e + d, b), raw)))
    ∀ j, j ∉ A → out.1 j = x j ∧ out.2 j = b j := by
  intro out j hj
  have hw := (shared_radius A e (a j) he (ha j)).trans hA
  exact native_clean_coordinate check C hker c hD order hn hall hm
    x b j hw (by omega) (ha j j hj) (hd j hj)

end Native

end FTQCLean.AharonovBenOr.ShiftedExtraction
