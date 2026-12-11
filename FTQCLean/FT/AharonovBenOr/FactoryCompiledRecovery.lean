/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompiledRecoveryFault
import FTQCLean.FT.AharonovBenOr.FactoryNativeRecovery

/-!
# Compiled recovery for the native verified-zero factory

An original factory fault is followed by both clean compiled recovery
halves. Each fixed factory slice retains its original reference and
record amplitude. Both correction banks remain live through decoding.
-/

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
    (bX bZ : W) (E : Matrix W W ℂ) (hE : E ∈ ManyBody.weightAtMostOperators (fun _ : I => ZMod p) 1)
        :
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
  let N := (ManyBody.weightAtMostOperators (fun _ : I => ZMod p) 1).map M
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
    exact ((GenPauli.isSupportedOn_toMatrix (QuditPauli.phaseChar p) Q).mono
        hQ).mem_weightAtMostOperators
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
