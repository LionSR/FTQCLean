/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.PhysicalGoodRecovery
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OccurrenceMass

/-!
# Probability of the conservative physical recovery event

A footprint at one physical occurrence can contribute to several
half/tail masks. Union the contributions before checking the radii.
The resulting event is sufficient for correctness, not necessarily
the full set of recoverable patterns.
-/

open scoped BigOperators

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open FTQCLean.AharonovBenOr

variable {I : Type} {L A : Type*} [DecidableEq I]

open FeedbackGate AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

namespace RecoveryMasks

/-- Compute all four conservative masks from the same set of original
marked occurrences, not from four independently sampled sets. -/
def ofOccurrences (foot : L → RecoveryMasks I) (s : Finset L) : RecoveryMasks I :=
  ⟨s.biUnion (fun i => (foot i).ditExtract), s.biUnion (fun i => (foot i).ditTail),
    s.biUnion (fun i => (foot i).phaseExtract), s.biUnion (fun i => (foot i).phaseTail)⟩

/-- Attach one already marked location to the current mask. -/
def join (m n : RecoveryMasks I) : RecoveryMasks I :=
  ⟨m.ditExtract ∪ n.ditExtract, m.ditTail ∪ n.ditTail,
    m.phaseExtract ∪ n.phaseExtract, m.phaseTail ∪ n.phaseTail⟩

theorem ofOccurrences_insert [DecidableEq L] (foot : L → RecoveryMasks I) (i : L) (s : Finset L) :
    ofOccurrences foot (insert i s) = join (foot i) (ofOccurrences foot s) := by
  simp only [ofOccurrences, join, Finset.biUnion_insert]

theorem ofOccurrences_mono (foot : L → RecoveryMasks I) {s t : Finset L} (hst : s ⊆ t) :
    (ofOccurrences foot s).ditExtract ⊆ (ofOccurrences foot t).ditExtract ∧
    (ofOccurrences foot s).ditTail ⊆ (ofOccurrences foot t).ditTail ∧
    (ofOccurrences foot s).phaseExtract ⊆ (ofOccurrences foot t).phaseExtract ∧
    (ofOccurrences foot s).phaseTail ⊆ (ofOccurrences foot t).phaseTail := by
  exact ⟨Finset.biUnion_subset_biUnion_of_subset_left _ hst,
    Finset.biUnion_subset_biUnion_of_subset_left _ hst,
    Finset.biUnion_subset_biUnion_of_subset_left _ hst,
    Finset.biUnion_subset_biUnion_of_subset_left _ hst⟩

/-- Decidable cardinality tests with explicit incoming supports.
The second test does not include the last tail; the terminal test does. -/
def Fits (m : RecoveryMasks I) (u v : Finset I) (qX qZ : ℕ) : Prop :=
  (u ∪ m.ditExtract).card ≤ qX ∧
    (v ∪ m.beforePhaseTail).card ≤ qZ ∧ m.terminal.card ≤ min qX qZ

instance (m : RecoveryMasks I) (u v : Finset I) (qX qZ : ℕ) :
    Decidable (m.Fits u v qX qZ) := by
  unfold Fits
  infer_instance

theorem Fits.mono {m n : RecoveryMasks I} {u v : Finset I} {qX qZ : ℕ}
    (h : n.Fits u v qX qZ) (hX : m.ditExtract ⊆ n.ditExtract)
    (hT : m.ditTail ⊆ n.ditTail) (hZ : m.phaseExtract ⊆ n.phaseExtract)
    (hU : m.phaseTail ⊆ n.phaseTail) : m.Fits u v qX qZ := by
  have hP : m.beforePhaseTail ⊆ n.beforePhaseTail :=
    Finset.union_subset_union (Finset.union_subset_union hX hT) hZ
  have hF : m.terminal ⊆ n.terminal := Finset.union_subset_union hP hU
  exact ⟨(Finset.card_le_card (Finset.union_subset_union Finset.Subset.rfl hX)).trans h.1,
    (Finset.card_le_card (Finset.union_subset_union Finset.Subset.rfl hP)).trans h.2.1,
    (Finset.card_le_card hF).trans h.2.2⟩

theorem fits_iff_good [Fintype I] {p : ℕ} [Fact p.Prime] (m : RecoveryMasks I)
    (e z : Word I p) (qX qZ : ℕ) :
    m.Fits (wordSupport e) (wordSupport z) qX qZ ↔ m.Good e z qX qZ := by
  constructor
  · intro h
    exact ⟨by simpa only [phaseBudget_eq_card_union] using h.1,
      by simpa only [phaseBudget_eq_card_union] using h.2.1,
      h.2.2.trans (min_le_left _ _), h.2.2.trans (min_le_right _ _)⟩
  · intro h
    exact ⟨by simpa only [phaseBudget_eq_card_union] using h.dit,
      by simpa only [phaseBudget_eq_card_union] using h.phase,
      le_min h.terminalDit h.terminalPhase⟩

/-- Conservative fault patterns satisfying all tests. -/
def certifiedPatterns (foot : L → RecoveryMasks I) (sites : Finset L)
    (u v : Finset I) (qX qZ : ℕ) : Finset (Finset L) :=
  sites.powerset.filter fun s => (ofOccurrences foot s).Fits u v qX qZ

theorem mem_certifiedPatterns {foot : L → RecoveryMasks I} {sites s : Finset L}
    {u v : Finset I} {qX qZ : ℕ} :
    s ∈ certifiedPatterns foot sites u v qX qZ ↔
      s ⊆ sites ∧ (ofOccurrences foot s).Fits u v qX qZ := by
  simp [certifiedPatterns]

/-- A branch that already overflows can be pruned; future faults never
repair a conservative support bound. -/
theorem not_mem_certifiedPatterns_of_subset {foot : L → RecoveryMasks I}
    {sites a b : Finset L} {u v : Finset I} {qX qZ : ℕ} (hab : a ⊆ b)
    (ha : ¬ (ofOccurrences foot a).Fits u v qX qZ) :
    b ∉ certifiedPatterns foot sites u v qX qZ := by
  intro h
  obtain ⟨hX, hT, hZ, hU⟩ := ofOccurrences_mono foot hab
  exact ha ((mem_certifiedPatterns.mp h).2.mono hX hT hZ hU)

variable [DecidableEq L]

/-- Starting with previously marked footprint `m`, keep the mass of
exactly those continuations whose combined footprint passes the tests. -/
def fitsMass [CommRing A] (rate : L → A) (foot : L → RecoveryMasks I)
    (sites : Finset L) (m : RecoveryMasks I) (u v : Finset I) (qX qZ : ℕ) : A :=
  OccurrenceMass.expect rate sites fun s =>
    if (m.join (ofOccurrences foot s)).Fits u v qX qZ then 1 else 0

theorem join_assoc (m n k : RecoveryMasks I) : (m.join n).join k = m.join (n.join k) := by
  simp only [join, Finset.union_assoc]

def empty : RecoveryMasks I := ⟨∅, ∅, ∅, ∅⟩

@[simp] theorem join_empty (m : RecoveryMasks I) : m.join empty = m := by
  cases m
  simp [join, empty]

@[simp] theorem empty_join (m : RecoveryMasks I) : empty.join m = m := by
  cases m
  simp [join, empty]

omit [DecidableEq L] in
@[simp] theorem ofOccurrences_empty (foot : L → RecoveryMasks I) :
    ofOccurrences foot ∅ = empty := by
  simp [ofOccurrences, empty]

/-- No remaining occurrences: check the current mask. -/
theorem fitsMass_empty [CommRing A] (rate : L → A) (foot : L → RecoveryMasks I)
    (m : RecoveryMasks I) (u v : Finset I) (qX qZ : ℕ) :
    fitsMass rate foot ∅ m u v qX qZ = if m.Fits u v qX qZ then 1 else 0 := by
  simp [fitsMass, OccurrenceMass.expect_empty]

/-- Exact weighted two-way recurrence. The same location is charged
once even if its footprint updates all four components. -/
theorem fitsMass_insert [CommRing A] (rate : L → A) (foot : L → RecoveryMasks I)
    {sites : Finset L} {i : L} (hi : i ∉ sites) (m : RecoveryMasks I)
    (u v : Finset I) (qX qZ : ℕ) :
    fitsMass rate foot (insert i sites) m u v qX qZ =
      (1 - rate i) * fitsMass rate foot sites m u v qX qZ +
        rate i * fitsMass rate foot sites (m.join (foot i)) u v qX qZ := by
  simp only [fitsMass, OccurrenceMass.expect_insert rate hi, ofOccurrences_insert, join_assoc]

theorem fitsMass_eq_zero_of_not_fits [CommRing A] (rate : L → A)
    (foot : L → RecoveryMasks I) (sites : Finset L) (m : RecoveryMasks I)
    (u v : Finset I) (qX qZ : ℕ) (h : ¬ m.Fits u v qX qZ) :
    fitsMass rate foot sites m u v qX qZ = 0 := by
  unfold fitsMass OccurrenceMass.expect
  apply Finset.sum_eq_zero
  intro s _
  have hbad : ¬ (m.join (ofOccurrences foot s)).Fits u v qX qZ := by
    intro hgood
    exact h (hgood.mono Finset.subset_union_left Finset.subset_union_left
      Finset.subset_union_left Finset.subset_union_left)
  simp only [hbad, ite_false, mul_zero]

/-- Evaluate the exact mask recurrence on an ordered list, pruning
overflows as soon as they occur. Reuse or cache identical pairs of a
remaining suffix and a mask. Repeated entries are *not* distinct
occurrences; the correctness theorem requires a duplicate-free list. -/
def evaluate [CommRing A] (rate : L → A) (foot : L → RecoveryMasks I)
    (u v : Finset I) (qX qZ : ℕ) : List L → RecoveryMasks I → A
  | [], m => if m.Fits u v qX qZ then 1 else 0
  | i :: sites, m =>
    if m.Fits u v qX qZ then
      (1 - rate i) * evaluate rate foot u v qX qZ sites m +
        rate i * evaluate rate foot u v qX qZ sites (m.join (foot i))
    else 0

theorem evaluate_eq_fitsMass [CommRing A] (rate : L → A) (foot : L → RecoveryMasks I)
    (u v : Finset I) (qX qZ : ℕ) (sites : List L) (h : sites.Nodup) (m : RecoveryMasks I) :
    evaluate rate foot u v qX qZ sites m =
      fitsMass rate foot sites.toFinset m u v qX qZ := by
  induction sites generalizing m with
  | nil => rw [List.toFinset_nil, fitsMass_empty, evaluate]
  | cons i sites ih =>
    have hn : i ∉ sites.toFinset := by simpa using (List.nodup_cons.mp h).1
    rw [List.toFinset_cons, evaluate]
    by_cases hm : m.Fits u v qX qZ
    · rw [ite_eq_left hm, fitsMass_insert rate foot hn,
        ih (List.nodup_cons.mp h).2, ih (List.nodup_cons.mp h).2]
    · rw [ite_eq_right hm, fitsMass_eq_zero_of_not_fits rate foot _ m u v qX qZ hm]

theorem map_fitsMass {B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (rate : L → A) (foot : L → RecoveryMasks I) (sites : Finset L) (m : RecoveryMasks I)
    (u v : Finset I) (qX qZ : ℕ) :
    φ (fitsMass rate foot sites m u v qX qZ) =
      fitsMass (fun i => φ (rate i)) foot sites m u v qX qZ := by
  unfold fitsMass
  rw [OccurrenceMass.map_expect]
  congr 1
  funext s
  split_ifs <;> simp

/-- At the root of the recurrence the accepted mass agrees with the
standard independent location distribution used by FTQCLean. -/
theorem fitsMass_eq_sum_faultWeight [Fintype L] (rate : L → ℝ)
    (foot : L → RecoveryMasks I) (u v : Finset I) (qX qZ : ℕ) :
    fitsMass rate foot Finset.univ empty u v qX qZ =
      ∑ s ∈ certifiedPatterns foot Finset.univ u v qX qZ, faultWeight rate s := by
  simp only [fitsMass, OccurrenceMass.expect, empty_join, certifiedPatterns, Finset.sum_filter,
    OccurrenceMass.weight_univ, mul_ite, mul_one, mul_zero]

/-- If every overflowing pattern contains a listed physical witness,
the retained probability under correlated local-stochastic noise has
a certified lower bound. Each witness consists of distinct occurrences,
including when various masks share those occurrences. -/
theorem sum_certifiedPatterns_ge_one_sub_witness [Fintype L] {w : Finset L → ℝ}
    {rate : L → ℝ} (hw : IsLocalStochastic w rate) (foot : L → RecoveryMasks I)
    (u v : Finset I) (qX qZ : ℕ) (witnesses : Finset (Finset L))
    (hcover : ∀ a : Finset L, ¬ (ofOccurrences foot a).Fits u v qX qZ →
      ∃ b ∈ witnesses, b ⊆ a) :
    1 - (∑ b ∈ witnesses, ∏ i ∈ b, rate i) ≤
      ∑ a ∈ certifiedPatterns foot Finset.univ u v qX qZ, w a := by
  classical
  let P := fun a : Finset L => (ofOccurrences foot a).Fits u v qX qZ
  have hbad := hw.sum_le_sum_of_exists_subset (fun a => ¬ P a) witnesses hcover
  have hu : (Finset.univ : Finset L).powerset = Finset.univ := by
    ext a
    simp
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ P w
  rw [hw.sum_eq_one] at hsplit
  unfold certifiedPatterns
  rw [hu]
  change 1 - (∑ b ∈ witnesses, ∏ i ∈ b, rate i) ≤ ∑ a ∈ Finset.univ.filter P, w a
  linarith

end RecoveryMasks


variable [Fintype I] {p : ℕ} [Fact p.Prime]

/-- Turn an inclusion certificate for the actual circuit history into
the good-pattern premise of `stochasticGoodRecovery_traceEntry`.
This premise is checked for every internal history label, not just
a representative of the final report. -/
theorem certifiedHistory_good
    (foot : L → RecoveryMasks I) (sites : Finset L)
    (e z : Word I p) (qX qZ : ℕ) {a : Finset L} {actual : RecoveryMasks I}
    (ha : a ∈ RecoveryMasks.certifiedPatterns foot sites
      (wordSupport e) (wordSupport z) qX qZ)
    (hX : actual.ditExtract ⊆ (RecoveryMasks.ofOccurrences foot a).ditExtract)
    (hT : actual.ditTail ⊆ (RecoveryMasks.ofOccurrences foot a).ditTail)
    (hZ : actual.phaseExtract ⊆ (RecoveryMasks.ofOccurrences foot a).phaseExtract)
    (hU : actual.phaseTail ⊆ (RecoveryMasks.ofOccurrences foot a).phaseTail) :
    actual.Good e z qX qZ :=
  ((RecoveryMasks.fits_iff_good _ e z qX qZ).mp
    (RecoveryMasks.mem_certifiedPatterns.mp ha).2).of_subset hX hT hZ hU

end FTQCLean.AharonovBenOr.RecoveryFaultSets
