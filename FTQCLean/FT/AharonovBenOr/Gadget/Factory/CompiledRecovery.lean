/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ResourceInstruments

/-!
# Factory output followed by compiled recovery

The initializers of the factory, read out and corrected by the compiled recovery.
-/

/-!
## Compiled recovery for the native verified-zero factory

An original factory fault is followed by both clean compiled recovery
halves. Each fixed factory slice retains its original reference and
record amplitude. Both correction banks remain live through decoding.
-/

section

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.FactoryCompiledRecovery

open CompiledRecoveryAttachment JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultLocations RecoveryFaultSets
open PreparedFactory FactoryOutputRecovery

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Env" => OtherPorts I p

/-- Read the selected data and both correction banks in the physical
output layout of the two addressed halves. -/
noncomputable def output (x : W) (u : Env × Env) :
    (Unit × Env) × JointExtractionFault.Output I p :=
  (((), u.1), outputSplit.symm (x, u.2))

/-- The compiled attachment on one fixed factory slice. The unit index
leaves the factory reference and record indices as parameters. -/
noncomputable def correctSlice (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W) (a : W → ℂ) (u : Env × Env) :
    W → ℂ :=
  fun x => run p sX sZ α hα h₀ d bX bZ (fun y => a y.2) (output p x u)

omit [Fintype I] [DecidableEq I] in
theorem jointZero_eq {R : Type} (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (c : R → ℂ) :
    polynomialJointKet α h₀ d (fun y : R × ZMod p => if y.2 = 0 then c y.1 else 0) =
      fun y => c y.1 * syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup y.2 := by
  funext y
  simp only [polynomialJointKet, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, FactoryProbes.labelZero_eq]

omit [DecidableEq I] in
private theorem pauli_radii (P : QuditPauli p I) (hP : P.support.card ≤ 1) :
    hammingNorm P.x ≤ 1 ∧ hammingNorm P.z ≤ 1 := by
  classical
  constructor
  · apply le_trans (Finset.card_le_card ?_) hP
    change Finset.univ.filter (P.x · ≠ 0) ⊆ P.support
    exact fun _ hi => GenPauli.mem_support.mpr (Or.inl (Finset.mem_filter.mp hi).2)
  · apply le_trans (Finset.card_le_card ?_) hP
    change Finset.univ.filter (P.z · ≠ 0) ⊆ P.support
    exact fun _ hi => GenPauli.mem_support.mpr (Or.inr (Finset.mem_filter.mp hi).2)

private noncomputable def onZero (S : W → ℂ) :
    Matrix W W ℂ →ₗ[ℂ] (Unit × W → ℂ) where
  toFun E y := (E *ᵥ S) y.2
  map_add' E F := by
    funext y
    exact congrFun (Matrix.add_mulVec E F S) y.2
  map_smul' a E := by
    funext y
    exact congrFun (Matrix.smul_mulVec a E S) y.2

private noncomputable def zeroTensor (S : W → ℂ) :
    (Env × Env → ℂ) →ₗ[ℂ] ((Unit × Env) × JointExtractionFault.Output I p → ℂ) where
  toFun := bothSpectators (fun y => S y.2)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- A clean compiled attachment corrects a coherent one-site error
operator. The proof is linear in the error operator on kets. -/
theorem correctSlice_siteErrors (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ : W) (E : Matrix W W ℂ) (hE : E ∈ siteErrors (fun _ : I => ZMod p) 1) :
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ η : Env × Env → ℂ, ∀ u, correctSlice p sX sZ α hα h₀ d bX bZ (E *ᵥ S) u =
      fun x => polynomialLabelKet α h₀ d 0 x * η u := by
  classical
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  let L := (run p sX sZ α hα h₀ d bX bZ).comp (onZero p S)
  let Z := LinearMap.range (zeroTensor p S)
  suffices h : L E ∈ Z by
    obtain ⟨η, hη⟩ := h
    refine ⟨η, fun u => funext fun x => ?_⟩
    rw [FactoryProbes.labelZero_eq]
    have he := (congrFun hη (output p x u)).symm
    change correctSlice p sX sZ α hα h₀ d bX bZ (E *ᵥ S) u x =
      S (outputSplit (outputSplit.symm (x, u.2))).1 *
        η (u.1, (outputSplit (outputSplit.symm (x, u.2))).2) at he
    rwa [Equiv.apply_symm_apply] at he
  rw [← GenPauli.span_toMatrix_weight_le (ι := I) (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) 1] at hE
  change E ∈ Z.comap L
  refine (Submodule.span_le.mpr ?_) hE
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨hx, hz⟩ := pauli_radii p P
    (by simpa only [Set.mem_ofPred_eq, GenPauli.weight_eq_card_support] using hP)
  let c := polynomialFourierWeights p α hα h₀
  let η : Env × Env → ℂ := fun u => idealSpectator (reedSolomon α (d + 1)) d P.x bX u.1 *
    idealSpectator (reedSolomon α (2 * d + 1)) (d / 2)
      (weightedFourierPhaseShift p c P.z) bZ u.2
  have hInput : onZero p S (QuditPauli.toMatrix P) =
      QuditPauli.phaseChar p P.phase • dataWeyl P.x P.z (fun y => S y.2) := by
    funext y
    change (QuditPauli.toMatrix P *ᵥ S) y.2 = _
    rw [pauli_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, dataWeyl, mul_assoc]
  have hRun := run_weyl p sX sZ α hα h₀ hm bX bZ P.x P.z
    (by omega) (by omega) (fun y : Unit × ZMod p => if y.2 = 0 then 1 else 0)
  rw [jointZero_eq p (R := Unit) α h₀ d (fun _ => 1)] at hRun
  simp only [one_mul] at hRun
  refine ⟨QuditPauli.phaseChar p P.phase • η, ?_⟩
  change zeroTensor p S _ = run p sX sZ α hα h₀ d bX bZ (onZero p S (QuditPauli.toMatrix P))
  rw [hInput]
  simp only [map_smul]
  rw [hRun]
  funext y
  simp only [zeroTensor, LinearMap.coe_mk, AddHom.coe_mk, bothSpectators, Pi.smul_apply,
    smul_eq_mul, η]
  ring

/-- A data slice in the common output basis. Taking a slice is merely
evaluation on fixed spectator indices, with no trace or normalization. -/
def dataSlice {T : Type} (v : (T × Env) × JointExtractionFault.Output I p → ℂ)
    (t : T) (u : Env × Env) : W → ℂ :=
  fun x => v ((t, u.1), outputSplit.symm (x, u.2))

/-- Budget A. One fault at any original declared quantum factory
location, followed by a clean supplied-resource compiled correction.
The actual code-label adjoint gives logical zero at each fixed factory
record and both correction output-bank configurations. -/
theorem factory_fault_decoded [Nonempty I] {R : Type} [Fintype R] [DecidableEq R]
    (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (bX bZ : W)
    (loc : FactoryNativeRecovery.Location p α hα h₀ e)
    (K : FactoryNativeRecovery.Replacement p loc) (ψ : R → ℂ) :
    ∃ η : FactoryOutputRecord R I p → Env × Env → ℂ,
      ∀ t u, decodeLabel p α h₀ d *ᵥ dataSlice p
        (run p sX sZ α hα h₀ d bX bZ
          (fun y => branchSlice p (loc.branch p (by omega) K) ψ y.1 y.2)) t u =
            fun l => if l = 0 then η t u else 0 := by
  classical
  have h (t : FactoryOutputRecord R I p) := loc.support p (by omega) hm K ψ t
  have hCorrect (t : FactoryOutputRecord R I p) :
      ∃ η : Env × Env → ℂ, ∀ u, correctSlice p sX sZ α hα h₀ d bX bZ
        (branchSlice p (loc.branch p (by omega) K) ψ t) u =
          fun x => polynomialLabelKet α h₀ d 0 x * η u := by
    obtain ⟨E, hE, hEq⟩ := h t
    rw [hEq]
    exact correctSlice_siteErrors p sX sZ α hα h₀ hm hd bX bZ E hE
  choose η hη using hCorrect
  exact ⟨η, fun t u => by
    have hs : dataSlice p (run p sX sZ α hα h₀ d bX bZ
        (fun y => branchSlice p (loc.branch p (by omega) K) ψ y.1 y.2)) t u =
        correctSlice p sX sZ α hα h₀ d bX bZ
          (branchSlice p (loc.branch p (by omega) K) ψ t) u := by
      funext x
      exact run_fiber p sX sZ α hα h₀ d bX bZ _ t u.1 _
    rw [hs, hη]
    exact decodeLabel_zero p α hα h₀ (by omega) _⟩

/-- The clean factory's joint selected ket is the encoded zero ket
with the original complex amplitude of each factory record intact. -/
theorem clean_factory_joint {R : Type} [Fintype R] [DecidableEq R]
    (α : W) (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (ψ : R → ℂ) :
    ∃ c : FactoryOutputRecord R I p → ℂ,
      (fun y : FactoryOutputRecord R I p × W =>
        branchSlice p (nativeFactoryBranch p R α hα h₀ e 0) ψ y.1 y.2) =
      polynomialJointKet α h₀ d (fun y => if y.2 = 0 then c y.1 else 0) := by
  classical
  have hs (t : FactoryOutputRecord R I p) := ideal_selectedScalar p α hα h₀ e hm ψ t
  choose c hc using hs
  refine ⟨c, ?_⟩
  rw [jointZero_eq]
  funext ⟨t, x⟩
  exact congrFun (hc t) x

/-- Budget B at the factory boundary. All original factory locations
are ideal and exactly one declared location in the attachment is
replaced. Both raw correction records remain unnormalized. -/
theorem correction_fault_selected {R : Type} [Fintype R] [DecidableEq R]
    (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (bX bZ : W)
    (f : Fault p sX sZ α d) (ψ : R → ℂ) :
    let v : FactoryOutputRecord R I p × W → ℂ := fun y =>
      branchSlice p (nativeFactoryBranch p R α hα h₀ e 0) ψ y.1 y.2
    ∃ i : I, ∀ rawX rawZ, selectBoth p rawX rawZ (f.run p hα h₀ bX bZ v) ∈
      stitchedWeylSpan {i} v := by
  intro v
  obtain ⟨c, hc⟩ := clean_factory_joint p α hα h₀ e hm ψ
  change v = _ at hc
  rw [hc]
  exact f.recovered p hα h₀ hm hd bX bZ _

/-- A fixed joint output configuration of a one-lane Weyl span is
a one-site error operator on encoded zero. This conclusion keeps the
coherent complex amplitude at that configuration. -/
theorem zero_span_slice {T : Type} (S : W → ℂ) (c : T → ℂ) (i : I)
    (w : (T × Env) × JointExtractionFault.Output I p → ℂ)
    (hw : w ∈ stitchedWeylSpan {i} (fun y => c y.1 * S y.2)) (t : T) (u : Env × Env) :
    SelectedSupport p S (dataSlice p w t u) := by
  let M : Matrix W W ℂ →ₗ[ℂ] (W → ℂ) :=
    { toFun := fun E => E *ᵥ S
      map_add' := fun E F => Matrix.add_mulVec E F S
      map_smul' := fun g E => Matrix.smul_mulVec g E S }
  let P : ((T × Env) × JointExtractionFault.Output I p → ℂ) →ₗ[ℂ] (W → ℂ) :=
    { toFun := fun v => dataSlice p v t u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let N := (siteErrors (fun _ : I => ZMod p) 1).map M
  suffices h : P w ∈ N by
    obtain ⟨E, hE, hEq⟩ := h
    exact ⟨E, hE, hEq.symm⟩
  change w ∈ N.comap P
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  let Q : QuditPauli p I := ⟨a, z, 0⟩
  have hQ : Q.support ⊆ {i} := by
    intro j hj
    rcases GenPauli.mem_support.mp hj with hj | hj
    · exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    · exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  refine ⟨(c t * η u) • QuditPauli.toMatrix Q, ?_, ?_⟩
  · apply Submodule.smul_mem
    exact ((GenPauli.isSupportedOn_toMatrix (QuditPauli.phaseChar p) Q).mono hQ).mem_siteErrors
      (by simp)
  · funext x
    change (((c t * η u) • QuditPauli.toMatrix Q) *ᵥ S) x =
      bothSpectators (dataWeyl a z (fun y => c y.1 * S y.2)) η
        ((t, u.1), outputSplit.symm (x, u.2))
    rw [Matrix.smul_mulVec]
    have he := (outputSplit (I := I) (p := p)).apply_symm_apply (x, u.2)
    change _ = dataWeyl a z (fun y => c y.1 * S y.2)
      (t, (outputSplit (outputSplit.symm (x, u.2))).1) *
        η (u.1, (outputSplit (outputSplit.symm (x, u.2))).2)
    rw [he]
    simp only [Pi.smul_apply, smul_eq_mul, pauli_mulVec, dataWeyl, Q,
      AddChar.map_zero_eq_one, one_mul]
    ring

/-- For budget B, the residual is exactly in the input domain of the
known ideal polynomial recovery and code-label adjoint. This is an
ideal analysis after the faulty attachment, with all reports live. -/
theorem correction_fault_ideal_decode {R : Type} [Fintype R] [DecidableEq R]
    (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (bX bZ : W)
    (f : Fault p sX sZ α d) (ψ : R → ℂ) (rawX rawZ : Raw I p) :
    let v : FactoryOutputRecord R I p × W → ℂ := fun y =>
      branchSlice p (nativeFactoryBranch p R α hα h₀ e 0) ψ y.1 y.2
    let w := selectBoth p rawX rawZ (f.run p hα h₀ bX bZ v)
    ∃ junk : FactoryOutputRecord R I p × (Env × Env) → W × W → ℂ,
      ∀ t u z y, decodedSlice p α hα h₀ d (dataSlice p w t u) z y =
        fun l => if l = 0 then junk (t, u) (z, y) else 0 := by
  intro v w
  obtain ⟨i, hi⟩ := correction_fault_selected p sX sZ α hα h₀ e hm hd bX bZ f ψ
  obtain ⟨c, hc⟩ := clean_factory_joint p α hα h₀ e hm ψ
  rw [jointZero_eq] at hc
  have hspan : w ∈ stitchedWeylSpan {i}
      (fun y => c y.1 * syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup y.2) := by
    rw [← hc]
    exact hi rawX rawZ
  obtain ⟨junk, hjunk⟩ := decoded_records p α hα h₀ hm hd
    (fun t : FactoryOutputRecord R I p × (Env × Env) => dataSlice p w t.1 t.2)
    (fun t => zero_span_slice p _ c i w hspan t.1 t.2)
  exact ⟨junk, fun t u => hjunk (t, u)⟩

/-- On any nonzero zero-label branch, a unit shift at the final
data wait puts amplitude outside the clean code support. This is
an exact branch comparison, before any subsequent recovery. -/
theorem final_shift_outside_clean_support {T : Type}
    (sX sZ : Schedule I) (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ : W) (c : T → ℂ) (t : T) (u : Env × Env) (i : I) :
    let ψ : T × ZMod p → ℂ := fun y => if y.2 = 0 then c y.1 else 0
    let v := polynomialJointKet α h₀ d ψ
    let clean := dataSlice p (run p sX sZ α hα h₀ d bX bZ v) t u
    let faulty := dataSlice p
      ((finalShift p (sX := sX) (sZ := sZ) (α := α) (d := d) i).run p hα h₀ bX bZ v) t u
    clean (Pi.single i 1) = 0 ∧ faulty (Pi.single i 1) = clean 0 := by
  intro ψ v clean faulty
  let a : W := Pi.single i 1
  have hne : a ≠ 0 := fun h => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [a] using congrFun h i)
  have han : a ∉ zeroLabelCode α h₀ d := by
    intro ha
    have hh := card_lt_hammingNorm_add_of_mem_reedSolomon hα (zeroLabelCode_le α h₀ d ha) hne
    rw [show hammingNorm a = 1 from hammingNorm_single i (one_ne_zero : (1 : ZMod p) ≠ 0)] at hh
    omega
  constructor
  · have hnorm : hammingNorm (0 : W) = 0 := by simp [hammingNorm_eq_support_card, wordSupport]
    have hr := run_weyl p sX sZ α hα h₀ hm bX bZ 0 0 (by omega) (by omega) ψ
    dsimp only at hr
    rw [dataWeyl_zero] at hr
    change run p sX sZ α hα h₀ d bX bZ v ((t, u.1), outputSplit.symm (a, u.2)) = 0
    rw [hr]
    change v (t, (outputSplit (outputSplit.symm (a, u.2))).1) * _ = 0
    rw [Equiv.apply_symm_apply]
    have hv : v (t, a) = c t * syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup a := by
      exact congrFun (jointZero_eq p α h₀ d c) (t, a)
    rw [hv, show syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup a = 0 from
      ite_eq_right han, mul_zero, zero_mul]
  · change (finalShift p (sX := sX) (sZ := sZ) (α := α) (d := d) i).run p hα h₀ bX bZ v
      ((t, u.1), outputSplit.symm (a, u.2)) =
        run p sX sZ α hα h₀ d bX bZ v ((t, u.1), outputSplit.symm (0, u.2))
    rw [finalShift_apply p hα h₀ hm bX bZ ψ i]
    let x : JointExtractionFault.Output I p := outputSplit.symm (a, u.2)
    have he : Function.update x (i, .inr 0) (x (i, .inr 0) - 1) =
        outputSplit.symm (0, u.2) := by
      funext ⟨j, s⟩
      by_cases hs : s = .inr 0
      · subst s
        by_cases hj : j = i
        · subst j
          simp [outputSplit, a, x]
        · have hji : ((j, .inr 0) : PrivateReports.Site I p) ≠ (i, .inr 0) :=
            fun h => hj (congrArg Prod.fst h)
          simp [outputSplit, a, x, Function.update_of_ne hji, Pi.single_eq_of_ne hj]
      · simp [outputSplit, x, hs]
    change run p sX sZ α hα h₀ d bX bZ v
      ((t, u.1), Function.update x (i, .inr 0) (x (i, .inr 0) - 1)) = _
    rw [he]

end FTQCLean.AharonovBenOr.FactoryCompiledRecovery

end

/-!
## Native initializer readout followed by compiled correction

Keep both correction workspaces and the live reference. Each raw
correction outcome is a projection on a bank, not a replacement of
that bank or a fresh draw of the first factory outcome.
-/

section

open Matrix
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.FactoryCompiledInstrument

open JointExtractionFault JointPhaseExtractionFault
open CompiledRecoveryAttachment FactoryCompiledRecovery
open FactoryOutputRecovery FactoryInstrumentBoundary FactoryInitialization
open PreparedFactory
open RecoveryFaultLocations (Schedule)
open FTQCLean.RecordedKraus FTQCLean.CircuitGram

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Tags" => Raw I p × Raw I p
local notation "Work" => TailOutput R I p
local notation "rpt" => report (I := I) (R := R) p
local notation "readFactory" => FactoryInstrumentBoundary.terminal (I := I) (R := R) p

/-- The two measured copy banks are still components of the final
output. No function of the data word enters their reported value. -/
def bankReport (u : Banks) : Tags :=
  (PrivateReports.readRaw (outputSplit.symm (0, u.1)),
    PrivateReports.readRaw (outputSplit.symm (0, u.2)))

omit [Fintype R] [DecidableEq R] in
theorem selectBoth_dataSlice (v : (R × Env) × JointExtractionFault.Output I p → ℂ)
    (r : R) (u : Banks) (tag : Tags) (x : W) :
    dataSlice p (selectBoth p tag.1 tag.2 v) r u x =
      if bankReport p u = tag then dataSlice p v r u x else 0 := by
  classical
  have raw_eq (w : W) (z : Env) :
      PrivateReports.readRaw (outputSplit.symm (w, z)) =
        PrivateReports.readRaw (outputSplit.symm (0, z)) := rfl
  change (if PrivateReports.readRaw (outputSplit.symm (x, u.2)) = tag.2 then
    if PrivateReports.readRaw (outputSplit.symm (readData (outputSplit.symm (x, u.2)), u.1)) =
      tag.1 then dataSlice p v r u x else 0 else 0) = _
  rw [raw_eq x u.2, raw_eq (readData (outputSplit.symm (x, u.2))) u.1]
  rcases tag with ⟨tX, tZ⟩
  by_cases hx : PrivateReports.readRaw (outputSplit.symm (0, u.1)) = tX <;>
    by_cases hz : PrivateReports.readRaw (outputSplit.symm (0, u.2)) = tZ <;>
    simp [bankReport, hx, hz]

omit [Fintype R] [DecidableEq R] in
/-- The actual circuit commutes with slicing on the reference and is
in the encoded zero line on every branch, including a raw sector with
zero amplitude. The coefficient may depend on the entire reference
slice and on both banks. -/
theorem run_dataSlice_zero (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ : W) (v : R × W → ℂ) (r : R)
    (hs : SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => v (r, x))) :
    ∃ η : Banks → ℂ, ∀ u,
      dataSlice p (run p sX sZ α ha h₀ d bX bZ v) r u =
        fun x => polynomialLabelKet α h₀ d 0 x * η u := by
  obtain ⟨E, hE, hEq⟩ := hs
  obtain ⟨η, hη⟩ := correctSlice_siteErrors p sX sZ α ha h₀ hm hd bX bZ E hE
  refine ⟨η, fun u => ?_⟩
  calc
    _ = correctSlice p sX sZ α ha h₀ d bX bZ (fun x => v (r, x)) u := by
      funext x
      exact run_fiber p sX sZ α ha h₀ d bX bZ v r u.1 _
    _ = _ := by rw [hEq]; exact hη u

omit [Fintype R] [DecidableEq R] in
/-- A fixed raw report restricts the banks, not the data; the label
adjoint therefore acts on the same encoded line in every sector. -/
theorem decode_bankedSlice_zero (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I)
    (v : (R × Env) × JointExtractionFault.Output I p → ℂ)
    (r : R) (u : Banks) (tag : Tags) (c : ℂ)
    (hv : dataSlice p v r u = fun x => polynomialLabelKet α h₀ d 0 x * c) :
    decodeLabel p α h₀ d *ᵥ dataSlice p (selectBoth p tag.1 tag.2 v) r u =
      fun l => if l = 0 then (if bankReport p u = tag then c else 0) else 0 := by
  have hsel :
      dataSlice p (selectBoth p tag.1 tag.2 v) r u =
        fun x => polynomialLabelKet α h₀ d 0 x * (if bankReport p u = tag then c else 0) := by
    funext x
    rw [selectBoth_dataSlice, hv]
    split <;> simp
  rw [hsel]
  exact decodeLabel_zero p α ha h₀ hd _

/-- The exact compiled attachment and decoding on columns of an
arbitrary factory instrument. The Kraus index is the original hidden
index together with the new raw pair, not the reference coordinate. -/
noncomputable abbrev decode (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W) (K : KrausFamily R (W × R)) :
    KrausFamily R (D × (R × Banks)) :=
  ⟨K.Index × Tags, fun k => Matrix.of fun y a =>
    (decodeLabel p α h₀ d *ᵥ dataSlice p
      (selectBoth p k.2.1 k.2.2 (run p sX sZ α ha h₀ d bX bZ
        (fun x => K.op k.1 (x.2, x.1) a))) y.2.1 y.2.2) y.1⟩

private def swapInput :
    (W × R → ℂ) →ₗ[ℂ] (R × W → ℂ) where
  toFun v x := v (x.2, x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sliceDecode (M : Matrix D W ℂ) :
    (((R × Env) × JointExtractionFault.Output I p) → ℂ) →ₗ[ℂ]
      (D × (R × Banks) → ℂ) where
  toFun v y := (M *ᵥ dataSlice p v y.2.1 y.2.2) y.1
  map_add' v w := funext fun y =>
    congrFun (Matrix.mulVec_add M (dataSlice p v y.2.1 y.2.2)
      (dataSlice p w y.2.1 y.2.2)) y.1
  map_smul' c v := funext fun y =>
    congrFun (Matrix.mulVec_smul M c (dataSlice p v y.2.1 y.2.2)) y.1

/-- The physical continuation at a fixed raw pair, before matrix
assembly. Even when the bank outcome is zero, the same linear map is
used; no conditional normalization is introduced. -/
noncomputable def continuationLin (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W)
    (tag : Tags) : (W × R → ℂ) →ₗ[ℂ] (D × (R × Banks) → ℂ) :=
  (sliceDecode p (decodeLabel p α h₀ d)).comp
    ((selectBoth p tag.1 tag.2).comp ((run p sX sZ α ha h₀ d bX bZ).comp (swapInput p)))

/-- Alternative indices are exactly the new pair of raw correction
records; input includes the untouched factory reference. -/
noncomputable abbrev continuation (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W) :
    KrausFamily (W × R) (D × (R × Banks)) :=
  ⟨Tags, fun tag => LinearMap.toMatrix' (continuationLin p sX sZ α ha h₀ d bX bZ tag)⟩

/-- Applying the continuation entry to the preserved quantum column
agrees with actual matrix multiplication in a composed instrument. -/
theorem decode_eq_bind (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W)
    (K : KrausFamily R (W × R)) (j : K.Index) (tag : Tags) (y : D × (R × Banks)) (a : R) :
    (decode p sX sZ α ha h₀ d bX bZ K).op (j, tag) y a =
      ((continuation (R := R) p sX sZ α ha h₀ d bX bZ).op tag * K.op j) y a := by
  change continuationLin p sX sZ α ha h₀ d bX bZ tag (fun x => K.op j x a) y = _
  change _ = (LinearMap.toMatrix' (continuationLin p sX sZ α ha h₀ d bX bZ tag)
    *ᵥ (fun x => K.op j x a)) y
  rw [LinearMap.toMatrix'_mulVec]

/-- The exact expansion uses the original initializer amplitude on the
native layout. The measured factory report is not sampled twice and
the two appended records do not replace the original hidden index. -/
theorem initializer_decode_entry (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e)
    (K : KrausFamily PUnit D) (bX bZ : W) (t : K.Index) (f : W) (j : Junk I p)
    (tag : Tags) (y : D × (R × Banks)) (a : R) :
    let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
    let L := decode p sX sZ α ha h₀ d bX bZ (readFactory P)
    L.op (⟨⟨t, f⟩, j⟩, tag) y a =
      ∑ z : W × R, (continuation (R := R) p sX sZ α ha h₀ d bX bZ).op tag y z *
        (FactoryInitializerInstrument.nativeBranch p α ha h₀ e l
          (fun x => K.op t x PUnit.unit) f) (layout p (z, j)) a := by
  intro P L
  refine (decode_eq_bind p sX sZ α ha h₀ d bX bZ (readFactory P) _ tag y a).trans ?_
  exact FactoryInitializerInstrument.initializerHandoff_entry p α ha h₀ e l K
    (fun _ => continuation (R := R) p sX sZ α ha h₀ d bX bZ) t f j tag y a

variable {F : Type} [DecidableEq F]

omit [DecidableEq R] in
/-- This factorization is an equality of subnormalized operators on
the joint output, not just an equality of classical report masses. -/
theorem outcome_zero (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ : W) (K : KrausFamily R (W × R)) (report₀ : K.Index → F)
    (ρ : Matrix R R ℂ) (f : F) (tag : Tags)
    (hs : ∀ k, report₀ k = f → ∀ a r, SelectedSupport p
      (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup) (fun x => K.op k (x, r) a)) :
    let L := decode p sX sZ α ha h₀ d bX bZ K
    let report₁ : L.Index → F × Tags := fun i => (report₀ i.1, i.2)
    outcome L report₁ ρ (f, tag) =
      (Matrix.single 0 0 (1 : ℂ)) ⊗ₖ outcome (restrictLabel L 0) report₁ ρ (f, tag) := by
  intro L report₁
  apply fixedLabel_outcome
  rintro ⟨k, pair⟩ hk ⟨l, r, u⟩ a hl
  have hreport : report₀ k = f := congrArg Prod.fst hk
  let v : R × W → ℂ := fun x => K.op k (x.2, x.1) a
  obtain ⟨η, hη⟩ := run_dataSlice_zero p sX sZ α ha h₀ hm hd bX bZ v r (hs k hreport a r)
  exact (congrFun
    (decode_bankedSlice_zero p α ha h₀ (by omega) _ r u pair (η u) (hη u)) l).trans
      (ite_eq_right hl)

/-- All seven initializer classes feed the same concrete compiled
attachment. The accepted and rejected factory flags both use their
actual selected output and keep the original reference matrix. -/
theorem initializer_outcome_zero (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D)
    (bX bZ : W) (ρ : Matrix R R ℂ) (f : W) (tag : Tags) :
    let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
    let L := decode p sX sZ α ha h₀ d bX bZ (readFactory P)
    let report₁ : L.Index → W × Tags := fun i => (rpt P i.1, i.2)
    outcome L report₁ ρ (f, tag) =
      (Matrix.single 0 0 (1 : ℂ)) ⊗ₖ outcome (restrictLabel L 0) report₁ ρ (f, tag) := by
  intro P L report₁
  exact outcome_zero p sX sZ α ha h₀ hm hd bX bZ (readFactory P) (rpt P) ρ f tag
    (fun j _ a r => FactoryInitializerInstrument.slice_support p α ha h₀ e
      (by omega) (by omega) l K j a r)

omit [DecidableEq R] in
/-- On two independent columns with the one-site promise, summing both
new outcomes exactly preserves the upstream mixed Gram entry. This
does not assert that the decoded continuation is complete off-code. -/
theorem continuation_dot_on_support (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (bX bZ : W) (v w : W × R → ℂ)
    (hv : ∀ r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => v (x, r)))
    (hw : ∀ r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => w (x, r))) :
    (∑ t : Tags, star (continuationLin p sX sZ α ha h₀ d bX bZ t v) ⬝ᵥ
      continuationLin p sX sZ α ha h₀ d bX bZ t w) = star v ⬝ᵥ w := by
  classical
  let V : R × W → ℂ := fun x => v (x.2, x.1)
  let W' : R × W → ℂ := fun x => w (x.2, x.1)
  let U := run (R := R) p sX sZ α ha h₀ d bX bZ
  choose η hη using fun r => run_dataSlice_zero p sX sZ α ha h₀ hm hd bX bZ V r (hv r)
  choose ζ hζ using fun r => run_dataSlice_zero p sX sZ α ha h₀ hm hd bX bZ W' r (hw r)
  have entry (a : W × R → ℂ) (g : R → Banks → ℂ)
      (hg : ∀ r u, dataSlice p (U (fun x => a (x.2, x.1))) r u =
        fun x => polynomialLabelKet α h₀ d 0 x * g r u)
      (t : Tags) (l : D) (r : R) (u : Banks) :
      continuationLin p sX sZ α ha h₀ d bX bZ t a (l, (r, u)) =
        if l = 0 then (if bankReport p u = t then g r u else 0) else 0 := by
    exact congrFun (decode_bankedSlice_zero p α ha h₀ (by omega) _ r u t
      (g r u) (hg r u)) l
  have hdec :
      (∑ t : Tags, star (continuationLin p sX sZ α ha h₀ d bX bZ t v) ⬝ᵥ
        continuationLin p sX sZ α ha h₀ d bX bZ t w) =
        ∑ r : R, ∑ u : Banks, star (η r u) * ζ r u := by
    change (∑ t : Tags, ∑ y : D × (R × Banks),
      star (continuationLin p sX sZ α ha h₀ d bX bZ t v y) *
        continuationLin p sX sZ α ha h₀ d bX bZ t w y) = _
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have term (l : D) (ru : R × Banks) :
        (∑ t : Tags, star (continuationLin p sX sZ α ha h₀ d bX bZ t v (l, ru)) *
          continuationLin p sX sZ α ha h₀ d bX bZ t w (l, ru)) =
          if l = 0 then star (η ru.1 ru.2) * ζ ru.1 ru.2 else 0 := by
      simp only [entry v η hη, entry w ζ hζ]
      by_cases hl : l = 0
      · simp only [hl, ite_true]
        refine (Finset.sum_eq_single (bankReport p ru.2) (fun t _ ht => ?_)
          (fun ht => (ht (Finset.mem_univ _)).elim)).trans ?_
        · simp [Ne.symm ht]
        · simp
      · simp [hl]
    simp_rw [term]
    rw [Finset.sum_eq_single 0]
    · simp only [ite_true, Fintype.sum_prod_type]
    · intro l _ hl
      simp [hl]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  let e : (R × Banks) × W ≃ (R × Env) × JointExtractionFault.Output I p :=
    ⟨fun z => ((z.1.1, z.1.2.1), outputSplit.symm (z.2, z.1.2.2)),
      fun y => ((y.1.1, (y.1.2, (outputSplit y.2).2)), (outputSplit y.2).1),
      by rintro ⟨⟨r, u, b⟩, x⟩; simp, by rintro ⟨⟨r, u⟩, y⟩; simp⟩
  have hrun : star (U V) ⬝ᵥ U W' = ∑ r : R, ∑ u : Banks, star (η r u) * ζ r u := by
    change (∑ y, star (U V y) * U W' y) = _
    have hsum : (∑ ru : R × Banks, star (η ru.1 ru.2) * ζ ru.1 ru.2) =
        ∑ r : R, ∑ u : Banks, star (η r u) * ζ r u := Fintype.sum_prod_type _
    rw [← hsum, ← Equiv.sum_comp e,
      Fintype.sum_prod_type (fun z : (R × Banks) × W => star (U V (e z)) * U W' (e z))]
    apply Finset.sum_congr rfl
    intro ru _
    have hnorm : ∑ x : W, star (polynomialLabelKet α h₀ d 0 x) *
        polynomialLabelKet α h₀ d 0 x = 1 := by
      simp only [FactoryProbes.labelZero_eq, syndromeTarget_normalized]
    calc
      _ = ∑ x : W, star (polynomialLabelKet α h₀ d 0 x * η ru.1 ru.2) *
          (polynomialLabelKet α h₀ d 0 x * ζ ru.1 ru.2) := by
        apply Finset.sum_congr rfl
        intro x _
        have h1 := congrFun (hη ru.1 ru.2) x
        have h2 := congrFun (hζ ru.1 ru.2) x
        change U V (e (ru, x)) = _ at h1
        change U W' (e (ru, x)) = _ at h2
        rw [h1, h2]
      _ = ∑ x : W, (star (polynomialLabelKet α h₀ d 0 x) * polynomialLabelKet α h₀ d 0 x) *
          (star (η ru.1 ru.2) * ζ ru.1 ru.2) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [star_mul]
        ring
      _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]
  rw [hdec, ← hrun]
  exact (run_dot p sX sZ α ha h₀ d bX bZ V W').trans
    (Equiv.sum_comp (Equiv.prodComm R W) (fun z => star (v z) * w z))

omit [DecidableEq R] in
/-- The exact upstream effect for each factory report is unchanged
when both correction outcomes are summed. No scalar model for a
fixed correction outcome is used. -/
theorem reportEffect_decode (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ : W) (K : KrausFamily R (W × R)) {F : Type} [DecidableEq F]
    (report₀ : K.Index → F) (f : F)
    (hs : ∀ k, report₀ k = f → ∀ a r, SelectedSupport p
      (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup) (fun x => K.op k (x, r) a)) :
    reportEffect (decode p sX sZ α ha h₀ d bX bZ K) (fun i => report₀ i.1) f =
      reportEffect K report₀ f := by
  classical
  ext a b
  simp only [reportEffect, Matrix.sum_apply, Finset.sum_filter,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : report₀ k = f
  · simp only [h, ite_true]
    exact continuation_dot_on_support p sX sZ α ha h₀ hm hd bX bZ
      (fun x => K.op k x a) (fun x => K.op k x b) (hs k h a) (hs k h b)
  · simp [h]

/-- Forget only the two new report *labels*. The earlier physical
factory flag retains its original probability on every input
operator, without measuring the live reference. -/
theorem initializer_report_trace (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D)
    (bX bZ : W) (ρ : Matrix R R ℂ) (f : W) :
    let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
    let L := decode p sX sZ α ha h₀ d bX bZ (readFactory P)
    (outcome L (fun i => rpt P i.1) ρ f).trace =
      (outcome (readFactory P) (rpt P) ρ f).trace := by
  intro P L
  have h := reportEffect_decode p sX sZ α ha h₀ hm hd bX bZ (readFactory P) (rpt P) f
    (fun j _ a r => FactoryInitializerInstrument.slice_support p α ha h₀ e
      (by omega) (by omega) l K j a r)
  exact (trace_outcome_eq_trace_effect L _ ρ f).trans
    ((congrArg (fun M : Matrix R R ℂ => (M * ρ).trace) h).trans
      (trace_outcome_eq_trace_effect (readFactory P) _ ρ f).symm)

local notation "TRef" => TailReference R I p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance

/-- Completeness follows on the actual prepared input, not by
asserting the label adjoint is globally trace preserving. -/
theorem initializer_isTP (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D) (hK : K.IsTP)
    (bX bZ : W) :
    let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
    (decode p sX sZ α ha h₀ d bX bZ (readFactory P)).IsTP := by
  intro P
  have h : P.IsTP := FactoryInitializerInstrument.prefix_isTP p α ha h₀ e l hK
  have hE := reportEffect_decode p sX sZ α ha h₀ hm hd bX bZ (readFactory P)
    (fun _ => ()) () (fun j _ a r => FactoryInitializerInstrument.slice_support p α ha h₀ e
      (by omega) (by omega) l K j a r)
  rw [KrausFamily.isTP_iff_effect_eq_one]
  have heffect :
      (decode p sX sZ α ha h₀ d bX bZ (readFactory P)).effect = (readFactory P).effect := by
    simpa [reportEffect, KrausFamily.effect] using hE
  exact heffect.trans (KrausFamily.isTP_iff_effect_eq_one.mp (terminal_isTP p P h))

end FTQCLean.AharonovBenOr.FactoryCompiledInstrument

end
