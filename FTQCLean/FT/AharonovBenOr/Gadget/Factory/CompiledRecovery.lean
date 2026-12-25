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

local notation "TRef" => TailReference R I p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance

end FTQCLean.AharonovBenOr.FactoryCompiledInstrument

end
