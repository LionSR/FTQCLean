/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionColumnRecovery
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RecoveryCosetReserve

/-!
# Exact coefficients at a retained extraction record

Resolve the recentered bank sum at a fixed observed word. In this
description each supported Weyl label contributes at most one term,
and compatible labels can interfere at the same record.
-/

open Matrix
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport RepeatedExtraction RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "Pauli" => QuditPauli p Wire

noncomputable local instance recordCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Compatibility is with the sum of incoming and propagated bank
displacements, separately for every report. -/
def RawCompatible (C : LinearCode (ZMod p) I) (P : Pauli) (e : W) (raw : Record) : Prop :=
  ∀ j, raw j - e - reportWord P.x j ∈ C

/-- The unique unshifted codeword in each bank at a compatible record. -/
def recordTargets (C : LinearCode (ZMod p) I) (P : Pauli) (e : W) (raw : Record)
    (h : RawCompatible C P e raw) : I → C :=
  fun j => ⟨raw j - e - reportWord P.x j, h j⟩

omit [Fintype I] [DecidableEq I] in
theorem columnRaw_recordTargets (C : LinearCode (ZMod p) I) (P : Pauli) (e : W)
    (raw : Record) (h : RawCompatible C P e raw) :
    columnRaw P e (recordTargets C P e raw h) = raw := by
  funext j
  change (raw j - e - reportWord P.x j) + e + reportWord P.x j = raw j
  abel

omit [Fintype I] [DecidableEq I] in
theorem recordTargets_columnRaw (C : LinearCode (ZMod p) I) (P : Pauli) (e : W)
    (t : I → C) (h : RawCompatible C P e (columnRaw P e t)) :
    recordTargets C P e (columnRaw P e t) h = t := by
  funext j
  apply Subtype.ext
  change (t j).val + e + reportWord P.x j - e - reportWord P.x j = (t j).val
  abel

omit [Fintype I] [DecidableEq I] in
theorem rawCompatible_iff (C : LinearCode (ZMod p) I) (P : Pauli) (e : W) (raw : Record) :
    RawCompatible C P e raw ↔ ∃ t : I → C, columnRaw P e t = raw := by
  constructor
  · intro h
    exact ⟨recordTargets C P e raw h, columnRaw_recordTargets C P e raw h⟩
  · rintro ⟨t, rfl⟩ j
    change (t j).val + e + reportWord P.x j - e - reportWord P.x j ∈ C
    rw [show (t j).val + e + reportWord P.x j - e - reportWord P.x j = (t j).val by abel]
    exact (t j).property

/-- Reading the actual retained raw sites annihilates a contribution
whose tagged record is different. -/
theorem selectRaw_atRaw_exact {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (raw tag : Record) (ψ : R × W → ℂ) :
    selectRaw raw (atRaw C q b tag ψ) =
      if tag = raw then atRaw C q b tag ψ else 0 := by
  funext y
  change (if PrivateReports.readRaw y.2 = raw then (atRaw C q b tag ψ) y else 0) = _
  by_cases hy : y.2 = PrivateReports.reported C q ((readData y.2, b), tag)
  · have hraw : PrivateReports.readRaw y.2 = tag := by exact congrArg PrivateReports.readRaw hy
    rw [hraw]
    split_ifs <;> rfl
  · have hz : (atRaw C q b tag ψ) y = 0 := by
      change (if y.2 = PrivateReports.reported C q ((readData y.2, b), tag) then _ else 0) = 0
      rw [ite_eq_right hy]
    by_cases h : tag = raw
    · rw [ite_eq_left h]
      simp [hz]
    · rw [ite_eq_right h]
      simp [hz]

open Classical in
/-- At fixed raw word there is exactly one compatible bank tuple, if
one exists. This keeps the complex scalar rather than its modulus. -/
theorem runHalf_fixedRaw_of_reportBudget {R : Type}
    (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (P : Pauli) (e b : W)
    (hr : ∀ j, hammingNorm (reportWord P.x j + e) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (raw : Record) :
    selectRaw raw (runHalf C e b ψ
      (QuditPauli.toMatrix P * eval (addressedExtraction s.visits))
      (eval (tailGates C q s.order))) =
    if h : RawCompatible C P e raw then
      (targetAmplitude C * columnSpectatorPhase P e (recordTargets C P e raw h)) •
        atRaw C q b raw (dataWeyl (columnResidue P) (dataWord P.z) (extendCode C ψ)) else 0 := by
  classical
  rw [runHalf_extractionWeyl_of_reportBudget C q s P e b hr hd ψ]
  simp only [map_sum, map_smul, selectRaw_atRaw_exact]
  by_cases h : RawCompatible C P e raw
  · let t₀ := recordTargets C P e raw h
    have ht₀ := columnRaw_recordTargets C P e raw h
    rw [dite_eq_left h, Finset.sum_eq_single t₀]
    · simp [t₀, ht₀]
    · intro t _ hne
      have hraw : columnRaw P e t ≠ raw := by
        intro he
        apply hne
        have h' : RawCompatible C P e (columnRaw P e t) := he.symm ▸ h
        have hh := recordTargets_columnRaw C P e t h'
        subst raw
        exact hh.symm
      simp [hraw]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro t _
    have ht : columnRaw P e t ≠ raw := fun he => h ((rawCompatible_iff C P e raw).2 ⟨t, he⟩)
    simp [ht]

open Classical in
/-- The selected ket of a single propagated Weyl term. It is zero on
incompatible raw reports, with no change to the compatible amplitudes. -/
noncomputable def fixedWeylKet {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (P : Pauli) (e b : W) (ψ : R × C → ℂ) (raw : Record) : R × Output I p → ℂ :=
  if h : RawCompatible C P e raw then
    (targetAmplitude C * columnSpectatorPhase P e (recordTargets C P e raw h)) •
      atRaw C q b raw (dataWeyl (columnResidue P) (dataWord P.z) (extendCode C ψ)) else 0

/-- Expose each coefficient of a finite Weyl expansion at a fixed raw
record. The original complex coefficients remain outside the
compatibility filter; no probabilistic averaging takes place. -/
theorem runHalf_fixedRaw_finiteExpansion {R B : Type} [Fintype B]
    (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (P : B → Pauli) (k : B → ℂ) (e b : W)
    (hr : ∀ i j, hammingNorm (reportWord (P i).x j + e) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (raw : Record) :
    selectRaw raw (runHalf C e b ψ
      ((∑ i, k i • QuditPauli.toMatrix (P i)) * eval (addressedExtraction s.visits))
      (eval (tailGates C q s.order))) =
    ∑ i, k i • fixedWeylKet C q (P i) e b ψ raw := by
  let G := eval (addressedExtraction (p := p) s.visits)
  let T := eval (tailGates C q s.order)
  let M := (runHalfLinear C e b ψ T)
  have heq : ((∑ i, k i • QuditPauli.toMatrix (P i)) * G) =
      ∑ i, k i • (QuditPauli.toMatrix (P i) * G) := by
    rw [Finset.sum_mul]
    simp only [Matrix.smul_mul]
  change selectRaw raw (M (((∑ i, k i • QuditPauli.toMatrix (P i)) * G))) = _
  rw [heq, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  congr 1
  exact runHalf_fixedRaw_of_reportBudget C q s (P i) e b (hr i) hd ψ raw

omit [DecidableEq I] [Fintype I] in
/-- If two histories are compatible with the same observed record,
the difference of their total shifts at each bank lies in the code.
This condition does not require the separate shifts to agree. -/
theorem compatible_total_difference (C : LinearCode (ZMod p) I)
    {P Q : Pauli} {e f : W} {raw : Record}
    (hP : RawCompatible C P e raw) (hQ : RawCompatible C Q f raw) (j : I) :
    (e + reportWord P.x j) - (f + reportWord Q.x j) ∈ C := by
  have hh := C.sub_mem (hQ j) (hP j)
  convert hh using 1
  abel

omit [DecidableEq I] in
/-- Inside the distance radius the relative bank shift must actually
be zero, not just a codeword. This is the common correction applied
to both coherent paths at that bank. -/
theorem compatible_total_eq (C : LinearCode (ZMod p) I)
    {P Q : Pauli} {e f : W} {raw : Record}
    (hP : RawCompatible C P e raw) (hQ : RawCompatible C Q f raw)
    (q : ℕ) (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (j : I) (hp : hammingNorm (e + reportWord P.x j) ≤ q)
    (hq : hammingNorm (f + reportWord Q.x j) ≤ q) :
    e + reportWord P.x j = f + reportWord Q.x j := by
  have hP' : raw j - (e + reportWord P.x j) ∈ C := by
    convert hP j using 1
    abel
  have hQ' : raw j - (f + reportWord Q.x j) ∈ C := by
    convert hQ j using 1
    abel
  have hlP := RecoveryCosetReserve.accepted_eq_error C hd hP'
    ((RecoveryCosetReserve.leader_weight_le C hP').trans hp)
    (by omega : hammingNorm (e + reportWord P.x j) + q < 2 * q + 1)
  have hlQ := RecoveryCosetReserve.accepted_eq_error C hd hQ'
    ((RecoveryCosetReserve.leader_weight_le C hQ').trans hq)
    (by omega : hammingNorm (f + reportWord Q.x j) + q < 2 * q + 1)
  exact hlP.symm.trans hlQ

omit [DecidableEq I] [Fintype I] in
/-- Once a record fixes the correction word, the relative output data
shift is just the difference of the two physical pre-recovery shifts. -/
theorem common_record_residue_sub {P Q : Pauli} {e f : W}
    (h : ∀ j, e + reportWord P.x j = f + reportWord Q.x j) :
    columnResidue P - columnResidue Q = (e + dataWord P.x) - (f + dataWord Q.x) := by
  funext j
  have hj := congrFun (h j) j
  change e j + reportWord P.x j j = f j + reportWord Q.x j j at hj
  change (dataWord P.x j - reportWord P.x j j) -
    (dataWord Q.x j - reportWord Q.x j j) =
    (e j + dataWord P.x j) - (f j + dataWord Q.x j)
  calc
    _ = (e j + dataWord P.x j) - (f j + dataWord Q.x j) +
      ((f j + reportWord Q.x j j) - (e j + reportWord P.x j j)) := by abel
    _ = _ := by rw [hj, sub_self, add_zero]

/-- The fixed-record span includes only labels compatible with that
observed record. It does not replace a coherent sum by a mixture. -/
noncomputable def compatibleRecordSpan {R : Type}
    (C : LinearCode (ZMod p) I) (q : ℕ) (D : Finset I) (e b : W)
    (ψ : R × C → ℂ) (raw : Record) : Submodule ℂ (R × Output I p → ℂ) :=
  Submodule.span ℂ ((fun P : Pauli =>
    atRaw C q b raw (dataWeyl (columnResidue P) (dataWord P.z) (extendCode C ψ))) ''
    {P | P.support ⊆ columns D ∧ RawCompatible C P e raw})

theorem runHalf_fixedRaw_weyl_mem {R : Type}
    (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (D : Finset I) (P : Pauli) (hp : P.support ⊆ columns D)
    (e b : W) (he : phaseBudget D e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (raw : Record) :
    selectRaw raw (runHalf C e b ψ
      (QuditPauli.toMatrix P * eval (addressedExtraction s.visits))
      (eval (tailGates C q s.order))) ∈ compatibleRecordSpan C q D e b ψ raw := by
  classical
  have hr (j : I) := (hammingNorm_add_le_phaseBudget D e _ (reportShift_support hp j)).trans he
  rw [runHalf_fixedRaw_of_reportBudget C q s P e b hr hd ψ]
  by_cases h : RawCompatible C P e raw
  · rw [dite_eq_left h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, ⟨hp, h⟩, rfl⟩)
  · rw [dite_eq_right h]
    exact Submodule.zero_mem _

/-- The compatible span contains the fixed-record amplitude for any
column-supported operator, with the full complex-linear coefficients. -/
theorem runHalf_fixedRaw_columnFactor {R : Type}
    (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (D : Finset I) (E : Matrix (Input I p) (Input I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : Wire => ZMod p) (columns D))
    (e b : W) (he : phaseBudget D e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (raw : Record) :
    selectRaw raw (runHalf C e b ψ (E * eval (addressedExtraction s.visits))
      (eval (tailGates C q s.order))) ∈ compatibleRecordSpan C q D e b ψ raw := by
  let L : Matrix (Input I p) (Input I p) ℂ →ₗ[ℂ] (R × Output I p → ℂ) :=
    (selectRaw raw).comp ((runHalfLinear C e b ψ (eval (tailGates C q s.order))).comp
      (LinearMap.mulRight ℂ (eval (addressedExtraction (p := p) s.visits))))
  have hspan := GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) (columns D)
  have hmem : E ∈ Submodule.span ℂ ((fun P : Pauli => QuditPauli.toMatrix P) ''
      {P | P.support ⊆ columns D}) := by
    rwa [hspan]
  change E ∈ (compatibleRecordSpan C q D e b ψ raw).comap L
  refine (Submodule.span_le.mpr ?_) hmem
  rintro _ ⟨P, hP, rfl⟩
  exact runHalf_fixedRaw_weyl_mem C q s D P hP e b he hd ψ raw

/-- Physical gate replacements inherit the compatible-record span via
the actual extraction history, before adding faults in the suffix. -/
theorem extractionHistory_fixedRaw {R : Type}
    (C : LinearCode (ZMod p) I) (q : ℕ) {s : Schedule I}
    (H : ExtractionHistory s p) (e b : W) (he : phaseBudget H.coordinates e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (raw : Record) :
    selectRaw raw (runHalf C e b ψ (evalHistory H.steps)
      (eval (tailGates C q s.order))) ∈ compatibleRecordSpan C q H.coordinates e b ψ raw := by
  obtain ⟨E, hE, hEq⟩ := H.factor
  rw [hEq]
  exact runHalf_fixedRaw_columnFactor C q s H.coordinates E hE e b he hd ψ raw

/-- Finite Weyl labels permitted by a set of extraction columns. -/
abbrev ColumnLabel (D : Finset I) := {P : Pauli // P.support ⊆ columns D}

open Classical in
/-- Derive an exact expansion at every record from the physical gate
history. The same coefficient function works for all records and all
input and reference amplitudes. -/
theorem extractionHistory_recordExpansion {s : Schedule I} (H : ExtractionHistory s p) :
    ∃ k : ColumnLabel (p := p) H.coordinates → ℂ,
    ∀ {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ) (e b : W)
      (_he : phaseBudget H.coordinates e ≤ q)
      (_hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
      (ψ : R × C → ℂ) (raw : Record),
    selectRaw raw (runHalf C e b ψ (evalHistory H.steps)
      (eval (tailGates C q s.order))) =
    ∑ i : ColumnLabel (p := p) H.coordinates, k i • fixedWeylKet C q i.val e b ψ raw := by
  obtain ⟨E, hE, hEq⟩ := H.factor
  have hm : E ∈ Submodule.span ℂ ((fun P : Pauli => QuditPauli.toMatrix P) ''
      {P | P.support ⊆ columns H.coordinates}) := by
    rwa [GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
      (QuditPauli.isPrimitive_phaseChar_id p)]
  obtain ⟨k, hk⟩ := (Fintype.mem_span_image_iff_exists_fun (R := ℂ)
    (s := {P : Pauli | P.support ⊆ columns H.coordinates})).mp hm
  refine ⟨k, ?_⟩
  intro R C q e b he hd ψ raw
  rw [hEq, ← hk]
  have hr (i : ColumnLabel (p := p) H.coordinates) (j : I) :=
    (hammingNorm_add_le_phaseBudget H.coordinates e _ (reportShift_support i.property j)).trans he
  exact runHalf_fixedRaw_finiteExpansion C q s Subtype.val k e b hr hd ψ raw

/-- A private suffix operator cannot change a raw bank read outside
its supported report lanes. This also applies to a coherent error on
every supported port; no Pauli expansion of the suffix is necessary. -/
theorem selectRaw_after_private_operator {R : Type}
    (C : LinearCode (ZMod p) I) (q : ℕ) (D : Finset I)
    (E : Matrix (Output I p) (Output I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (laneRegion D))
    (b : W) (raw tag : Record) (ψ : R × W → ℂ) (j : I) (hj : j ∉ D)
    (hne : raw j ≠ tag j) :
    selectRaw raw (outputAction E (atRaw C q b tag ψ)) = 0 := by
  classical
  have hn : ∃ i, raw j i ≠ tag j i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hn
  funext y
  change (if PrivateReports.readRaw y.2 = raw then
    outputAction E (atRaw C q b tag ψ) y else 0) = 0
  by_cases hy : PrivateReports.readRaw y.2 = raw
  · rw [ite_eq_left hy]
    change (∑ x : Output I p, E y.2 x * atRaw C q b tag ψ (y.1, x)) = 0
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = PrivateReports.reported C q ((readData x, b), tag)
    · have htag : PrivateReports.readRaw x = tag := congrArg PrivateReports.readRaw hx
      have hp : PrivateReports.rawSite j i ∉ laneRegion (p := p) D := by
        simpa [PrivateReports.rawSite] using hj
      have hd : y.2 (PrivateReports.rawSite j i) ≠ x (PrivateReports.rawSite j i) := by
        change PrivateReports.readRaw y.2 j i ≠ PrivateReports.readRaw x j i
        rw [hy, htag]
        exact hi
      rw [ManyBody.apply_eq_zero_of_mem_supportedOperators hE hp hd, zero_mul]
    · have hz : atRaw C q b tag ψ (y.1, x) = 0 := by
        change (if x = PrivateReports.reported C q ((readData x, b), tag) then _ else 0) = 0
        rw [ite_eq_right hx]
      rw [hz, mul_zero]
  · rw [ite_eq_right hy]

end FTQCLean.AharonovBenOr.RecoveryFaultSets
