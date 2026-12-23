/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionRecordCoefficients

/-!
# Coherent predecessor fibers for noisy private reports

Insert the exact resolution of the identity on the earlier raw words.
Locality restricts that sum to words agreeing with the observed record
outside the marked private lanes. It does not dephase these prefixes.
-/

open Matrix
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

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

end FTQCLean.AharonovBenOr.RecoveryFaultSets
