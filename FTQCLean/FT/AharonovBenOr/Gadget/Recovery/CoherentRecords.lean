/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionFaults

/-!
# Coherent records of both recovery halves

Composition of the two halves with their private reports, and the coefficients at a retained
extraction record.
-/

section

open Matrix
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

/-!
## Exact coefficients at a retained extraction record

Resolve the recentered bank sum at a fixed observed word. In this
description each supported Weyl label contributes at most one term,
and compatible labels can interfere at the same record.
-/

section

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

end

/-!
## Coherent predecessor fibers for noisy private reports

Insert the exact resolution of the identity on the earlier raw words.
Locality restricts that sum to words agreeing with the observed record
outside the marked private lanes. It does not dephase these prefixes.
-/

section

open AddressedFaultSupport RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p
local notation "Pauli" => QuditPauli p (RepeatedExtraction.Site I I)

/-- Earlier and later tuples agree on every untouched raw bank. -/
def RawAgreeOutside (D : Finset I) (raw tag : Record) : Prop :=
  ∀ j, j ∉ D → raw j = tag j

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
theorem rawAgreeOutside_empty (raw tag : Record) :
    RawAgreeOutside ∅ raw tag ↔ raw = tag := by
  constructor
  · intro h
    exact funext fun j => h j (Finset.notMem_empty j)
  · rintro rfl j _
    rfl

omit [Fintype I] in
/-- Rebuild a full predecessor record using only the free banks in
the marked region. Untouched banks are copied from the observed tuple. -/
def plugRecord (D : Finset I) (raw : Record) (localRaw : D → W) : Record :=
  fun j => if h : j ∈ D then localRaw ⟨j, h⟩ else raw j

omit [Fintype I] [Fact p.Prime] in
theorem plugRecord_agrees (D : Finset I) (raw : Record) (localRaw : D → W) :
    RawAgreeOutside D raw (plugRecord D raw localRaw) := by
  intro j hj
  simp [plugRecord, hj]

omit [Fintype I] in
/-- There are no additional degrees of freedom in the predecessor
fiber beyond the words in the marked banks. -/
def rawFiberEquiv (D : Finset I) (raw : Record) :
    (D → W) ≃ {tag : Record // RawAgreeOutside D raw tag} where
  toFun t := ⟨plugRecord D raw t, plugRecord_agrees D raw t⟩
  invFun t j := t.val j
  left_inv t := by
    funext j
    simp [plugRecord, j.property]
  right_inv t := by
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ D
    · simp [plugRecord, hj]
    · simpa [plugRecord, hj] using t.property j hj

open Classical in
/-- The predecessor fiber has one word per marked bank. Exhausting it
does not cost a factor for the unmarked banks. -/
theorem rawFiber_card (D : Finset I) (raw : Record) :
    Fintype.card {tag : Record // RawAgreeOutside D raw tag} =
      p ^ (Fintype.card I * D.card) := by
  rw [← Fintype.card_congr (rawFiberEquiv D raw), Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_coe, pow_mul]

/-- A raw-record resolution of the identity on the joint ket. This
sum is an amplitude decomposition, not a physical measurement. -/
theorem sum_selectRaw_identity {R : Type} (w : R × Output I p → ℂ) :
    (∑ tag : Record, selectRaw tag w) = w := by
  classical
  funext y
  simp only [Finset.sum_apply]
  change (∑ tag : Record, if PrivateReports.readRaw y.2 = tag then w y else 0) = w y
  rw [Finset.sum_eq_single (PrivateReports.readRaw y.2)]
  · simp
  · intro t _ ht
    exact ite_eq_right (Ne.symm ht)
  · simp

/-- Even for an arbitrary incoming ket, the suffix has a zero block
between records that differ on an untouched raw bank. -/
theorem private_predecessor_zero {R : Type} (D : Finset I)
    (E : Matrix (Output I p) (Output I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (laneRegion D))
    (w : R × Output I p → ℂ) (raw tag : Record) (h : ¬RawAgreeOutside D raw tag) :
    selectRaw raw (outputAction E (selectRaw tag w)) = 0 := by
  classical
  have hc : ∃ j, j ∉ D ∧ raw j ≠ tag j := by
    by_contra! hno
    exact h (fun j hj => hno j hj)
  obtain ⟨j, hj, hj'⟩ := hc
  have hn : ∃ i, raw j i ≠ tag j i := by
    by_contra! hi
    exact hj' (funext hi)
  obtain ⟨i, hi⟩ := hn
  funext y
  change (if PrivateReports.readRaw y.2 = raw then outputAction E (selectRaw tag w) y else 0) = 0
  by_cases hy : PrivateReports.readRaw y.2 = raw
  · rw [ite_eq_left hy]
    change (∑ x : Output I p, E y.2 x * (selectRaw tag w) (y.1, x)) = 0
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : PrivateReports.readRaw x = tag
    · have hp : PrivateReports.rawSite j i ∉ laneRegion (p := p) D := by
        simpa [PrivateReports.rawSite] using hj
      have hd : y.2 (PrivateReports.rawSite j i) ≠ x (PrivateReports.rawSite j i) := by
        change PrivateReports.readRaw y.2 j i ≠ PrivateReports.readRaw x j i
        rw [hy, hx]
        exact hi
      rw [ManyBody.apply_eq_zero_of_mem_supportedOperators hE hp hd, zero_mul]
    · change E y.2 x * (if PrivateReports.readRaw x = tag then w (y.1, x) else 0) = 0
      rw [ite_eq_right hx, mul_zero]
  · rw [ite_eq_right hy]

open Classical in
/-- Restrict a linear sum to a predecessor fiber using only the
vanishing of its off-fiber summands. -/
theorem sum_over_rawFiber {A : Type*} [AddCommMonoid A]
    (D : Finset I) (raw : Record) (f : Record → A)
    (hf : ∀ t, ¬RawAgreeOutside D raw t → f t = 0) :
    (∑ t : Record, f t) = ∑ u : D → W, f (plugRecord D raw u) := by
  classical
  let S := Finset.univ.filter (RawAgreeOutside D raw)
  have he : (∑ t : Record, f t) = ∑ t ∈ S, f t := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ h
    exact hf t (by simpa [S] using h)
  rw [he]
  have hs : (∑ t ∈ S, f t) = ∑ t : {t : Record // RawAgreeOutside D raw t}, f t.val := by
    simpa only [Finset.subtype_univ, S] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := RawAgreeOutside D raw) f).symm
  rw [hs]
  exact (Equiv.sum_comp (rawFiberEquiv D raw) (fun t => f t.val)).symm

/-- Apply the suffix to the exact predecessor resolution before
reading the observed raw register. No assumption on the initial ket's
relative phases or normalization is used. -/
theorem private_predecessor_decomposition {R : Type} (D : Finset I)
    (E : Matrix (Output I p) (Output I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (laneRegion D)) (w : R × Output I p → ℂ) (raw : Record) :
    selectRaw raw (outputAction E w) =
      ∑ u : D → W, selectRaw raw (outputAction E (selectRaw (plugRecord D raw u) w)) := by
  let L := (selectRaw raw).comp (outputAction E : (R × Output I p → ℂ) →ₗ[ℂ] _)
  let f (tag : Record) := L (selectRaw tag w)
  have he (tag : Record) (h : ¬RawAgreeOutside D raw tag) : f tag = 0 :=
    private_predecessor_zero D E hE w raw tag h
  change L w = ∑ u : D → W, f (plugRecord D raw u)
  calc
    L w = L (∑ tag : Record, selectRaw tag w) := congrArg L (sum_selectRaw_identity w).symm
    _ = ∑ tag : Record, f tag := map_sum L _ _
    _ = _ := sum_over_rawFiber D raw f he

/-- The retained operator uses two independent predecessor indices.
It is not the diagonal sum that would result from reading the old raw
register. This entrywise statement allows off-diagonal reference data. -/
theorem private_predecessor_cross_entry {R : Type} (D : Finset I)
    (E F : Matrix (Output I p) (Output I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (laneRegion D))
    (hF : F ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (laneRegion D))
    (w z : R × Output I p → ℂ) (raw : Record) (x y : R × Output I p) :
    (selectRaw raw (outputAction E w)) x * star ((selectRaw raw (outputAction F z)) y) =
      ∑ u : D → W, ∑ v : D → W,
        (selectRaw raw (outputAction E (selectRaw (plugRecord D raw u) w))) x *
          star ((selectRaw raw (outputAction F (selectRaw (plugRecord D raw v) z))) y) := by
  rw [private_predecessor_decomposition D E hE, private_predecessor_decomposition D F hF]
  simp only [Finset.sum_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The suffix factor goes outside the predecessor projection and
the coherent sums. Only genuinely mutable banks need enumeration. -/
theorem selectRaw_private_expansion {R B : Type} [Fintype B]
    (C : LinearCode (ZMod p) I) (q : ℕ) (D : Finset I)
    (E : Matrix (Output I p) (Output I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (laneRegion D))
    (P : B → Pauli) (k : B → ℂ) (e b : W) (ψ : R × C → ℂ)
    (w : R × Output I p → ℂ)
    (hw : ∀ tag : Record, selectRaw tag w = ∑ i, k i • fixedWeylKet C q (P i) e b ψ tag)
    (raw : Record) :
    selectRaw raw (outputAction E w) =
    ∑ u : D → W, ∑ i, k i •
      selectRaw raw (outputAction E (fixedWeylKet C q (P i) e b ψ (plugRecord D raw u))) := by
  rw [private_predecessor_decomposition D E hE]
  apply Finset.sum_congr rfl
  intro u _
  rw [hw, map_sum, map_sum]
  simp only [map_smul]

open Classical in
/-- Both scheduled replacement histories feed the exact selected ket.
The coefficient choice is common across all observed records, and the
private suffix acts on the entire joint output before selection. -/
theorem extractionTail_recordFiber {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    {s : Schedule I} {waits : List (PrivateReports.Site I p)}
    (HX : ExtractionHistory s p) (HT : TailHistory C q s.order waits)
    (e b : W) (he : phaseBudget HX.coordinates e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) :
    ∃ (E : Matrix (Output I p) (Output I p) ℂ)
      (k : ColumnLabel (p := p) HX.coordinates → ℂ),
      E ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
        (laneRegion HT.coordinates) ∧
      ∀ raw : Record,
        selectRaw raw (runHalf C e b ψ (evalHistory HX.steps) (evalHistory HT.steps)) =
        ∑ u : HT.coordinates → W, ∑ i : ColumnLabel (p := p) HX.coordinates, k i •
          selectRaw raw (outputAction E
            (fixedWeylKet C q i.val e b ψ (plugRecord HT.coordinates raw u))) := by
  obtain ⟨E, hE, htail⟩ := HT.factor
  obtain ⟨k, hk⟩ := extractionHistory_recordExpansion HX
  refine ⟨E, k, hE, ?_⟩
  intro raw
  rw [htail, runHalf_tail_mul]
  exact selectRaw_private_expansion C q HT.coordinates E hE Subtype.val k e b ψ _
    (hk C q e b he hd ψ) raw

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets

end

/-!
## Coherent composition of both physical recovery halves

The second half does not act on the first half's retained workspace.
Selection of the first *final* record can therefore move to the end.
This does not authorize selecting or forgetting its predecessor records.
-/

section

open Matrix QuantumCircuit
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr

/-- A linear map acts independently at each reference index. Its
one-reference restriction determines its action on entangled inputs. -/
def Referencewise {R A B : Type*}
    (F : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ))
    (K : (Unit × A → ℂ) →ₗ[ℂ] (Unit × B → ℂ)) : Prop :=
  ∀ (w : R × A → ℂ) r b, F w (r, b) = K (fun x => w (r, x.2)) ((), b)

theorem Referencewise.comp {R A B C : Type*}
    {F : (R × B → ℂ) →ₗ[ℂ] (R × C → ℂ)}
    {G : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)}
    {K : (Unit × B → ℂ) →ₗ[ℂ] (Unit × C → ℂ)}
    {L : (Unit × A → ℂ) →ₗ[ℂ] (Unit × B → ℂ)}
    (hF : Referencewise F K) (hG : Referencewise G L) :
    Referencewise (F.comp G) (K.comp L) := by
  intro w r z
  simp only [LinearMap.comp_apply]
  rw [hF]
  apply congrArg (fun v => K v ((), z))
  funext x
  exact hG w r x.2

/-- A reference-only mask commutes with every referencewise operation.
No normalization, separability, or dimension assumption is imposed. -/
theorem Referencewise.mask {R A B : Type*}
    {F : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)}
    {K : (Unit × A → ℂ) →ₗ[ℂ] (Unit × B → ℂ)}
    (hF : Referencewise F K) (g : R → Prop) [DecidablePred g]
    (w : R × A → ℂ) (r : R) (y : B) :
    F (fun x => if g x.1 then w x else 0) (r, y) =
      if g r then F w (r, y) else 0 := by
  rw [hF]
  by_cases h : g r
  · simpa only [ite_eq_left h] using (hF w r y).symm
  · have hz : (fun x : Unit × A => if g (r, x.2).1 then w (r, x.2) else 0) = 0 := by
      funext x
      exact ite_eq_right h
    rw [ite_eq_right h, hz, map_zero]
    rfl

namespace RecoveryFaultSets

open AddressedFaultSupport RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Record" => Raw I p
local notation "Env" => OtherPorts I p
local notation "Ports" => PrivateReports.Site I p

theorem dualHalfRun_referencewise {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (HZ : ExtractionHistory s p) (TZ : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) :
    Referencewise (dualHalfRun (R := R) HZ TZ c b) (dualHalfRun (R := Unit) HZ TZ c b) := by
  unfold dualHalfRun
  exact Referencewise.comp (fun _ _ _ => rfl)
    (Referencewise.comp (fun _ _ _ => rfl) (fun _ _ _ => rfl))

/-- Read the first physical raw banks from the spectator coordinates
alone. Their values are independent of the input word of the next half. -/
def earlierRaw (u : Env) : Record :=
  fun j i => u ⟨PrivateReports.rawSite j i, by simp [PrivateReports.rawSite]⟩

theorem earlierRaw_split (x : W) (u : Env) :
    PrivateReports.readRaw (outputSplit.symm (x, u)) = earlierRaw u := rfl

theorem keepEarlierPorts_selectRaw {R : Type} (rX : Record) (w : R × Output I p → ℂ) :
    keepEarlierPorts (selectRaw rX w) =
      fun y => if earlierRaw y.1.2 = rX then keepEarlierPorts w y else 0 := by
  funext y
  change (if PrivateReports.readRaw (outputSplit.symm (y.2, y.1.2)) = rX then _ else 0) = _
  rw [earlierRaw_split]
  by_cases h : earlierRaw y.1.2 = rX <;> simp [h, keepEarlierPorts]

/-- Select both final banks, with the first bank residing in the
retained physical workspace, not in a new classical register. -/
noncomputable def selectBothFinal {R : Type} (rX rZ : Record) :
    ((R × Env) × Output I p → ℂ) →ₗ[ℂ] ((R × Env) × Output I p → ℂ) where
  toFun w y := if earlierRaw y.1.2 = rX ∧ PrivateReports.readRaw y.2 = rZ then w y else 0
  map_add' w v := by
    funext y
    by_cases h : earlierRaw y.1.2 = rX ∧ PrivateReports.readRaw y.2 = rZ <;> simp [h]
  map_smul' c w := by
    funext y
    by_cases h : earlierRaw y.1.2 = rX ∧ PrivateReports.readRaw y.2 = rZ <;> simp [h]

/-- The first final report can be selected after the entire second
physical half, including its extraction and private tail replacements. -/
theorem selectBothFinal_dualHalfRun {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (HZ : ExtractionHistory s p) (TZ : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) (rX rZ : Record) (w : R × Output I p → ℂ) :
    selectBothFinal rX rZ (dualHalfRun HZ TZ c b (keepEarlierPorts w)) =
      selectRaw rZ (dualHalfRun HZ TZ c b (keepEarlierPorts (selectRaw rX w))) := by
  rw [keepEarlierPorts_selectRaw]
  funext ⟨r, y⟩
  change (if earlierRaw r.2 = rX ∧ PrivateReports.readRaw y = rZ then
    dualHalfRun HZ TZ c b (keepEarlierPorts w) (r, y) else 0) =
    if PrivateReports.readRaw y = rZ then
      dualHalfRun HZ TZ c b (fun z => if earlierRaw z.1.2 = rX then keepEarlierPorts w z else 0)
        (r, y) else 0
  rw [(dualHalfRun_referencewise HZ TZ c b).mask (fun r : R × Env => earlierRaw r.2 = rX)]
  by_cases hX : earlierRaw r.2 = rX <;> by_cases hZ : PrivateReports.readRaw y = rZ <;>
    simp [hX, hZ]

omit [DecidableEq I] in
/-- A selected first-final record survives subsequent evolution as
an orthogonal workspace label, even for an arbitrary input operator. -/
theorem selectBothFinal_cross_eq_zero {R : Type} (rX rX' rZ rZ' : Record)
    (hne : rX ≠ rX') (w v : (R × Env) × Output I p → ℂ)
    (r r' : R) (u : Env) (y y' : Output I p) :
    selectBothFinal rX rZ w ((r, u), y) * star (selectBothFinal rX' rZ' v ((r', u), y')) = 0 := by
  change (if earlierRaw u = rX ∧ PrivateReports.readRaw y = rZ then w ((r, u), y) else 0) *
    star (if earlierRaw u = rX' ∧ PrivateReports.readRaw y' = rZ' then v ((r', u), y') else 0) = 0
  by_cases h : earlierRaw u = rX ∧ PrivateReports.readRaw y = rZ
  · have h' : ¬(earlierRaw u = rX' ∧ PrivateReports.readRaw y' = rZ') :=
      fun hh => hne (h.1.symm.trans hh.1)
    rw [ite_eq_right h', star_zero, mul_zero]
  · rw [ite_eq_right h, zero_mul]

/-- If the old workspace is traced out, off-diagonal *final* raw
records vanish. Predecessor labels inside one final record do not
satisfy this identity. The current quantum output remains untraced. -/
theorem selectBothFinal_traceEarlier_distinct {R : Type} (rX rX' rZ rZ' : Record)
    (hne : rX ≠ rX') (w v : (R × Env) × Output I p → ℂ)
    (r r' : R) (y y' : Output I p) :
    (∑ u : Env, selectBothFinal rX rZ w ((r, u), y) *
      star (selectBothFinal rX' rZ' v ((r', u), y'))) = 0 := by
  classical
  exact Finset.sum_eq_zero fun u _ =>
    selectBothFinal_cross_eq_zero rX rX' rZ rZ' hne w v r r' u y y'

/-- Forgetting just the first report is an amplitude sum before the
first workspace is traced out. The second report is still fixed. -/
theorem sum_selectBothFinal {R : Type} (w : (R × Env) × Output I p → ℂ) (rZ : Record) :
    (∑ rX : Record, selectBothFinal rX rZ w) = selectRaw rZ w := by
  classical
  funext y
  simp only [Finset.sum_apply]
  change (∑ rX : Record, if earlierRaw y.1.2 = rX ∧ PrivateReports.readRaw y.2 = rZ
    then w y else 0) = if PrivateReports.readRaw y.2 = rZ then w y else 0
  by_cases hy : PrivateReports.readRaw y.2 = rZ
  · simp only [hy, and_true, ite_true]
    rw [Finset.sum_eq_single (earlierRaw y.1.2)]
    · rw [ite_eq_left rfl]
    · intro t _ ht
      exact ite_eq_right (Ne.symm ht)
    · simp
  · simp [hy]

/-- After tracing the first workspace the first *final* record may be
forgotten as a diagonal operator sum. This is entrywise for arbitrary
reference/data cross operators, not merely equality of probabilities. -/
theorem traceEarlier_selectRaw_cross {R : Type} (rZ rZ' : Record)
    (w v : (R × Env) × Output I p → ℂ) (r r' : R) (y y' : Output I p) :
    (∑ u : Env, (selectRaw rZ w) ((r, u), y) * star ((selectRaw rZ' v) ((r', u), y'))) =
      ∑ rX : Record, ∑ u : Env,
        selectBothFinal rX rZ w ((r, u), y) * star (selectBothFinal rX rZ' v ((r', u), y')) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single (earlierRaw u)]
  · change (if PrivateReports.readRaw y = rZ then w ((r, u), y) else 0) *
      star (if PrivateReports.readRaw y' = rZ' then v ((r', u), y') else 0) =
      (if earlierRaw u = earlierRaw u ∧ PrivateReports.readRaw y = rZ then w ((r, u), y) else 0) *
      star (if earlierRaw u = earlierRaw u ∧ PrivateReports.readRaw y' = rZ'
        then v ((r', u), y') else 0)
    simp only [eq_self, true_and]
  · intro t _ ht
    change (if earlierRaw u = t ∧ PrivateReports.readRaw y = rZ then w ((r, u), y) else 0) * _ = 0
    simp only [Ne.symm ht, false_and, ite_false, zero_mul]
  · simp

noncomputable local instance ambientCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Factor a physical output operator out of the ambient half-round.
The input can be any coherent reference/data ket, not only a word in
one correctable coset. -/
theorem runHalfInput_tail_mul {R : Type} (C : LinearCode (ZMod p) I) (b : W)
    (A : Matrix (Input I p) (Input I p) ℂ) (E T : Matrix (Output I p) (Output I p) ℂ)
    (w : R × W → ℂ) :
    runHalfInput C b A (E * T) w = outputAction E (runHalfInput C b A T w) := by
  classical
  funext ⟨r, y⟩
  let U := T.submatrix id (attachTail b) * A
  let k (x : W) := targetAmplitude C * w (r, x)
  let v (x : W) (t : I → C) :=
    RepeatedExtraction.wordBasis.symm (x, fun j => (t j).val)
  change (∑ x : W, ∑ t : I → C, ((E * T).submatrix id (attachTail b) * A) y (v x t) * k x) =
    ∑ z : Output I p, E y z * ∑ x : W, ∑ t : I → C, U z (v x t) * k x
  rw [show (E * T).submatrix id (attachTail b) = E * T.submatrix id (attachTail b) from rfl,
    Matrix.mul_assoc]
  change (∑ x : W, ∑ t : I → C, (E * U) y (v x t) * k x) = _
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have h (x : W) :
      (∑ t : I → C, ∑ z : Output I p, E y z * (U z (v x t) * k x)) =
        ∑ z : Output I p, ∑ t : I → C, E y z * (U z (v x t) * k x) := Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

/-- Phase-half circuit before its marked private factor and inverse
weighted Fourier. The extraction history itself remains physical. -/
noncomputable def dualPrefix {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    {s : Schedule I} (HZ : ExtractionHistory s p) (c : I → (ZMod p)ˣ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (runHalfInput C b (evalHistory HZ.steps) (eval (tailGates C q s.order))).comp
    (wordAction (weightedFourierCircuit p c).op)

/-- One phase-half precursor passes through the noisy tail, its
final raw selection, then the inverse weighted Fourier on data. -/
noncomputable def phaseFiberTerm {R : Type}
    (c : I → (ZMod p)ˣ) (E : Matrix (Output I p) (Output I p) ℂ) (rZ tag : Record) :
    (R × Output I p → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((selectRaw rZ).comp ((outputAction E).comp (selectRaw tag)))

open Classical in
/-- The second private suffix has its own coherent record fiber.
This works on an arbitrary input, including a still-entangled earlier
workspace. No rotated code support or correctness assumption is used. -/
theorem dualHalfRun_recordFiber {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (HZ : ExtractionHistory s p) (TZ : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) :
    ∃ E : Matrix (Output I p) (Output I p) ℂ,
      E ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion TZ.coordinates) ∧
      ∀ {R : Type} (w : R × W → ℂ) (rZ : Record),
        selectRaw rZ (dualHalfRun HZ TZ c b w) =
          ∑ v : TZ.coordinates → W,
            phaseFiberTerm c E rZ (plugRecord TZ.coordinates rZ v) (dualPrefix C q HZ c b w) := by
  obtain ⟨E, hE, hT⟩ := TZ.factor
  refine ⟨E, hE, fun {R} w rZ => ?_⟩
  unfold dualHalfRun
  simp only [LinearMap.comp_apply]
  rw [hT, runHalfInput_tail_mul, selectRaw_onData,
    private_predecessor_decomposition _ E hE, map_sum]
  rfl

open Classical in
/-- Evaluate both actual halves at two final records. The coefficient
of the first extraction is shared across every record pair. The first
precursor sum goes through the entire next circuit, before any tracing. -/
theorem stitched_extractionTail_recordFiber {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e bX bZ : W)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hd : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (ψ : R × B → ℂ) :
    ∃ (E : Matrix (Output I p) (Output I p) ℂ)
      (k : ColumnLabel (p := p) HX.coordinates → ℂ),
      E ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion TX.coordinates) ∧
      ∀ rX rZ : Record,
        selectBothFinal rX rZ
          (dualHalfRun HZ TZ c bZ (keepEarlierPorts
            (runHalf B e bX ψ (evalHistory HX.steps) (evalHistory TX.steps)))) =
        ∑ u : TX.coordinates → W, ∑ i : ColumnLabel (p := p) HX.coordinates, k i •
          selectRaw rZ (dualHalfRun HZ TZ c bZ (keepEarlierPorts
            (selectRaw rX (outputAction E
              (fixedWeylKet B qX i.val e bX ψ (plugRecord TX.coordinates rX u)))))) := by
  obtain ⟨E, k, hE, hk⟩ := extractionTail_recordFiber B qX HX TX e bX he hd ψ
  refine ⟨E, k, hE, fun rX rZ => ?_⟩
  rw [selectBothFinal_dualHalfRun, hk rX]
  simp only [map_sum, map_smul]

open Classical in
/-- Both noisy tails can be expanded on their own predecessor fibers
in one ket identity. Earlier and later precursor indices in a term
are joined by the actual phase extraction, not by multiplying
marginal probabilities. -/
theorem stitched_two_recordFibers {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e bX bZ : W)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hd : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (ψ : R × B → ℂ) :
    ∃ (EX EZ : Matrix (Output I p) (Output I p) ℂ)
      (k : ColumnLabel (p := p) HX.coordinates → ℂ),
      EX ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion TX.coordinates) ∧
      EZ ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion TZ.coordinates) ∧
      ∀ rX rZ : Record,
        selectBothFinal rX rZ
          (dualHalfRun HZ TZ c bZ (keepEarlierPorts
            (runHalf B e bX ψ (evalHistory HX.steps) (evalHistory TX.steps)))) =
        ∑ u : TX.coordinates → W, ∑ i : ColumnLabel (p := p) HX.coordinates,
          ∑ v : TZ.coordinates → W,
          k i • phaseFiberTerm c EZ rZ (plugRecord TZ.coordinates rZ v)
            (dualPrefix C qZ HZ c bZ (keepEarlierPorts (selectRaw rX (outputAction EX
              (fixedWeylKet B qX i.val e bX ψ (plugRecord TX.coordinates rX u)))))) := by
  obtain ⟨EX, k, hEX, hkX⟩ := stitched_extractionTail_recordFiber HX TX HZ TZ c e bX bZ he hd ψ
  obtain ⟨EZ, hEZ, hkZ⟩ := dualHalfRun_recordFiber HZ TZ c bZ
  refine ⟨EX, EZ, k, hEX, hEZ, fun rX rZ => ?_⟩
  rw [hkX rX rZ]
  simp_rw [hkZ, Finset.smul_sum]

end RecoveryFaultSets

end FTQCLean.AharonovBenOr

end
