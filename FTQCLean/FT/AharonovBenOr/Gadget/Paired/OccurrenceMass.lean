/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.GoodRecovery
import FTQCLean.FT.Threshold.RecordedRectangleReduction

/-!
# Occurrences and probabilities of the four recoveries

Fault ledgers of the four recovery schedules, their Bernoulli weights, and the probability of the
conservative recovery event.
-/

section

open scoped BigOperators

/-!
## Finite Bernoulli recurrences on physical occurrence sets

A location is a single draw even if its fault acts on several ports.
The scalar recurrence is over distinct locations and works over the
rationals as well as the reals. It does not assume independent lanes.
-/

namespace FTQCLean.AharonovBenOr

namespace OccurrenceMass

variable {L A : Type*} [DecidableEq L] [CommRing A]

/-- Independent weight restricted to the supplied location set. -/
def weight (rate : L → A) (sites marked : Finset L) : A :=
  (∏ i ∈ marked, rate i) * ∏ i ∈ sites \ marked, (1 - rate i)

/-- Weighted expectation of an observable on the marked subset. -/
def expect (rate : L → A) (sites : Finset L) (f : Finset L → A) : A :=
  ∑ marked ∈ sites.powerset, weight rate sites marked * f marked

theorem expect_empty (rate : L → A) (f : Finset L → A) :
    expect rate ∅ f = f ∅ := by
  simp [expect, weight]

theorem weight_insert_unmarked (rate : L → A) {sites marked : Finset L} {i : L}
    (hi : i ∉ sites) (hm : marked ⊆ sites) :
    weight rate (insert i sites) marked = (1 - rate i) * weight rate sites marked := by
  have hni := fun h => hi (hm h)
  have hs : insert i sites \ marked = insert i (sites \ marked) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    grind
  have hn : i ∉ sites \ marked := fun h => hi (Finset.mem_sdiff.mp h).1
  rw [weight, hs, Finset.prod_insert hn, weight]
  ring

theorem weight_insert_marked (rate : L → A) {sites marked : Finset L} {i : L}
    (hi : i ∉ sites) (hm : marked ⊆ sites) :
    weight rate (insert i sites) (insert i marked) = rate i * weight rate sites marked := by
  have hni := fun h => hi (hm h)
  have hs : insert i sites \ insert i marked = sites \ marked := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    grind
  rw [weight, hs, Finset.prod_insert hni, weight]
  ring

/-- One Bernoulli step. The observable can retain a multicomponent
union state, an exact count, or any other deterministic statistic. -/
theorem expect_insert (rate : L → A) {sites : Finset L} {i : L} (hi : i ∉ sites)
    (f : Finset L → A) :
    expect rate (insert i sites) f =
      (1 - rate i) * expect rate sites f +
        rate i * expect rate sites (fun marked => f (insert i marked)) := by
  have hd : Disjoint sites.powerset (sites.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro s hs ht
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ht
    exact hi ((Finset.mem_powerset.mp hs) (Finset.mem_insert_self i t))
  have hinj : ∀ a ∈ sites.powerset, ∀ b ∈ sites.powerset, insert i a = insert i b → a = b := by
    intro a ha b hb hab
    have ha' : i ∉ a := fun h => hi (Finset.mem_powerset.mp ha h)
    have hb' : i ∉ b := fun h => hi (Finset.mem_powerset.mp hb h)
    calc
      a = (insert i a).erase i := (Finset.erase_insert ha').symm
      _ = (insert i b).erase i := congrArg (fun s : Finset L => s.erase i) hab
      _ = b := Finset.erase_insert hb'
  rw [expect, Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hinj]
  simp only [expect, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro s hs
    rw [weight_insert_unmarked rate hi (Finset.mem_powerset.mp hs), mul_assoc]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [weight_insert_marked rate hi (Finset.mem_powerset.mp hs), mul_assoc]

/-- Empty and marked branches exhaust the physical uncertainty. -/
theorem expect_one (rate : L → A) (sites : Finset L) :
    expect rate sites (fun _ => 1) = 1 := by
  induction sites using Finset.induction_on with
  | empty => exact expect_empty rate _
  | insert i s hi ih => rw [expect_insert rate hi, ih]; ring

/-- Specialization to the complement-product law already used by the
local-stochastic API. -/
theorem weight_univ [Fintype L] (rate : L → ℝ) (marked : Finset L) :
    weight rate Finset.univ marked = faultWeight rate marked := by
  rfl

/-- Subset cumulative distribution of a union of arbitrary footprints.
A location is required to be unmarked exactly when its own footprint
is not contained in the upper mask. -/
theorem expect_union_subset {D : Type*} [DecidableEq D]
    (rate : L → A) (sites : Finset L) (footprint : L → Finset D) (bound : Finset D) :
    expect rate sites (fun s => if s.biUnion footprint ⊆ bound then 1 else 0) =
      ∏ i ∈ sites, if footprint i ⊆ bound then 1 else 1 - rate i := by
  induction sites using Finset.induction_on with
  | empty => simp [expect_empty]
  | insert i s hi ih =>
    rw [expect_insert rate hi, ih, Finset.prod_insert hi]
    by_cases h : footprint i ⊆ bound
    · simp only [Finset.biUnion_insert, Finset.union_subset_iff, h, true_and, ite_true, ih]
      ring
    · simp [Finset.biUnion_insert, Finset.union_subset_iff, h, expect]

/-- A ring homomorphism transports the exact computation, in particular
from rational rates to the real scalar used by physical probabilities. -/
theorem map_expect {B : Type*} [CommRing B] (φ : A →+* B)
    (rate : L → A) (sites : Finset L) (f : Finset L → A) :
    φ (expect rate sites f) = expect (fun i => φ (rate i)) sites (fun s => φ (f s)) := by
  simp [expect, weight, map_sum, map_prod]

end OccurrenceMass

end FTQCLean.AharonovBenOr

/-!
## Probability of the conservative physical recovery event

A footprint at one physical occurrence can contribute to several
half/tail masks. Union the contributions before checking the radii.
The resulting event is sufficient for correctness, not necessarily
the full set of recoverable patterns.
-/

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

end

/-!
## Native fault ledgers for the four recovery schedules

A fault location has its schedule stage and its original list index.
A common physical clock for those four lists therefore distinguishes
repeated gates on the same ports. The declared fault ports determine
the mask independently of which Kraus operator is selected.
-/

namespace FTQCLean.AharonovBenOr

open AddressedFaultSupport ManyBody Matrix
open scoped Matrix BigOperators

namespace NativeKrausPattern

variable {S D : Type} [Fintype S] [DecidableEq S] [DecidableEq D]
  {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  {gs : List (AddressedFaultSupport.Gate X)} {K : Fin gs.length → Type} [∀ i, Fintype (K i)]

/-- The selected indices are classical physical occurrences. -/
def selected {A : Type*} [Fintype A] (mark : A → Bool) : Finset A :=
  Finset.univ.filter fun i => mark i = true

@[simp] theorem mem_selected {A : Type*} [Fintype A] (mark : A → Bool) (i : A) :
    i ∈ selected mark ↔ mark i = true := by
  simp [selected]

/-- Instantiate a native pattern by restricting a single external
draw to this list. Conditional operators on a marked location may
depend on the draw; the mark itself never depends on a Kraus label. -/
def fromDraw {L : Type*} [DecidableEq L] (tag : Fin gs.length → L) (a : Finset L)
    (replacement : (i : Fin gs.length) → K i → Matrix (Config X) (Config X) ℂ)
    (supported : ∀ i k, replacement i k ∈ ManyBody.supportedOperators X (gs[i]).ports)
    (complete : ∀ i, tag i ∈ a → ∑ k, (replacement i k)ᴴ * replacement i k = 1) :
    NativeKrausPattern gs K where
  marked i := decide (tag i ∈ a)
  replacement := replacement
  supported := supported
  complete i hi := complete i (of_decide_eq_true hi)

@[simp] theorem fromDraw_marked {L : Type*} [DecidableEq L]
    (tag : Fin gs.length → L) (a : Finset L)
    (replacement : (i : Fin gs.length) → K i → Matrix (Config X) (Config X) ℂ)
    (supported : ∀ i k, replacement i k ∈ ManyBody.supportedOperators X (gs[i]).ports)
    (complete : ∀ i, tag i ∈ a → ∑ k, (replacement i k)ᴴ * replacement i k = 1)
    (i : Fin gs.length) :
    (fromDraw tag a replacement supported complete).marked i = true ↔ tag i ∈ a := by
  simp [fromDraw]

/-- Images of ports from the actual chronological history are exactly
the union of the projected port sets of marked original positions. -/
theorem projectedFaultPorts_eq (P : NativeKrausPattern gs K) (u : P.Outcome) (π : S → D) :
    (faultPorts (P.steps u)).image π =
      (selected P.marked).biUnion fun i => (gs[i]).ports.image π := by
  ext d
  constructor
  · intro hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨i, hi, hit⟩ := (P.steps_faultPorts u t).mp ht
    exact Finset.mem_biUnion.mpr ⟨i, (mem_selected _ _).mpr hi,
      Finset.mem_image.mpr ⟨t, hit, rfl⟩⟩
  · intro hd
    obtain ⟨i, hi, hid⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hid
    exact Finset.mem_image.mpr ⟨t, (P.steps_faultPorts u t).mpr
      ⟨i, (mem_selected _ _).mp hi, ht⟩, rfl⟩

end NativeKrausPattern

namespace RecoveryFaultSets

open FeedbackGate AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

namespace RecoveryClock

open FTQCLean.AharonovBenOr.NativeKrausPattern (selected mem_selected)

variable {I : Type} {A B C D : Type*} [DecidableEq I]

/-- A tagged clock, in extraction/tail order in each of the two halves. -/
abbrev Location (A B C D : Type*) := A ⊕ (B ⊕ (C ⊕ D))

/-- The four schedules supply the same classical draw ledger, not four
copies of a location with the same tag. -/
def mark (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool) :
    Location A B C D → Bool :=
  Sum.elim a (Sum.elim b (Sum.elim c d))

def footprint (a : A → Finset I) (b : B → Finset I) (c : C → Finset I) (d : D → Finset I) :
    Location A B C D → RecoveryMasks I :=
  Sum.elim (fun i => ⟨a i, ∅, ∅, ∅⟩)
    (Sum.elim (fun i => ⟨∅, b i, ∅, ∅⟩)
      (Sum.elim (fun i => ⟨∅, ∅, c i, ∅⟩) (fun i => ⟨∅, ∅, ∅, d i⟩)))

private theorem bind_elim {E F : Type*} (a : A → E) (b : B → E) (f : E → F) :
    (fun t => f (Sum.elim a b t)) = Sum.elim (fun i => f (a i)) (fun i => f (b i)) := by
  exact Sum.comp_elim f a b

theorem selected_sum_biUnion [Fintype A] [Fintype B] (a : A → Bool) (b : B → Bool)
    (f : A → Finset I) (g : B → Finset I) :
    (selected (Sum.elim a b)).biUnion (Sum.elim f g) =
      (selected a).biUnion f ∪ (selected b).biUnion g := by
  ext i
  simp only [Finset.mem_biUnion, mem_selected, Finset.mem_union, Sum.exists,
    Sum.elim_inl, Sum.elim_inr]

private theorem biUnion_empty_value {L : Type*} (s : Finset L) :
    (s.biUnion fun _ => (∅ : Finset I)) = ∅ := by
  ext i
  simp

/-- All four recovered masks are the intended separate projections
of the same tagged list of marked occurrences. -/
theorem ofOccurrences_selected [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool)
    (fa : A → Finset I) (fb : B → Finset I) (fc : C → Finset I) (fd : D → Finset I) :
    RecoveryMasks.ofOccurrences (footprint fa fb fc fd) (selected (mark a b c d)) =
      ⟨(selected a).biUnion fa, (selected b).biUnion fb,
       (selected c).biUnion fc, (selected d).biUnion fd⟩ := by
  simp [RecoveryMasks.ofOccurrences, footprint, mark, bind_elim, selected_sum_biUnion,
    biUnion_empty_value]

/-- A global draw restricts consistently to the four native lists. -/
theorem selected_eq_of_restrictions [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (s : Finset (Location A B C D))
    (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool)
    (ha : ∀ i, a i = true ↔ Sum.inl i ∈ s)
    (hb : ∀ i, b i = true ↔ Sum.inr (Sum.inl i) ∈ s)
    (hc : ∀ i, c i = true ↔ Sum.inr (Sum.inr (Sum.inl i)) ∈ s)
    (hd : ∀ i, d i = true ↔ Sum.inr (Sum.inr (Sum.inr i)) ∈ s) :
    selected (mark a b c d) = s := by
  ext i
  rcases i with i | i
  · exact (mem_selected _ _).trans (ha i)
  rcases i with i | i
  · exact (mem_selected _ _).trans (hb i)
  rcases i with i | i
  · exact (mem_selected _ _).trans (hc i)
  · exact (mem_selected _ _).trans (hd i)

end RecoveryClock

section NativeRecovery

open FTQCLean.AharonovBenOr.NativeKrausPattern (selected mem_selected)

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
  {waitsX waitsZ : List (PrivateReports.Site I p)}

/-- All locations of the original four lists, including private waits.
The schedule parameters, but not the Kraus families, determine the clock. -/
abbrev nativeRecoveryLocation (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (waitsX waitsZ : List (PrivateReports.Site I p)) :=
  RecoveryClock.Location
    (Fin (RepeatedExtraction.addressedExtraction (p := p) sX.visits).length)
    (Fin (tailWithWaits B qX sX.order waitsX).length)
    (Fin (RepeatedExtraction.addressedExtraction (p := p) sZ.visits).length)
    (Fin (tailWithWaits C qZ sZ.order waitsZ).length)

/-- Read the lane directly from the actual physical gate ports. The
extraction and private-tail conventions have different projections. -/
noncomputable def nativeRecoveryFootprint (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (waitsX waitsZ : List (PrivateReports.Site I p)) :
    nativeRecoveryLocation B C qX qZ sX sZ waitsX waitsZ → RecoveryMasks I :=
  RecoveryClock.footprint
    (fun i => ((RepeatedExtraction.addressedExtraction (p := p) sX.visits)[i]).ports.image Prod.snd)
    (fun i => ((tailWithWaits B qX sX.order waitsX)[i]).ports.image Prod.fst)
    (fun i => ((RepeatedExtraction.addressedExtraction (p := p) sZ.visits)[i]).ports.image Prod.snd)
    (fun i => ((tailWithWaits C qZ sZ.order waitsZ)[i]).ports.image Prod.fst)

variable {KX : Fin (RepeatedExtraction.addressedExtraction (p := p) sX.visits).length → Type}
  {KT : Fin (tailWithWaits B qX sX.order waitsX).length → Type}
  {KZ : Fin (RepeatedExtraction.addressedExtraction (p := p) sZ.visits).length → Type}
  {KU : Fin (tailWithWaits C qZ sZ.order waitsZ).length → Type}
  [∀ i, Fintype (KX i)] [∀ i, Fintype (KT i)] [∀ i, Fintype (KZ i)] [∀ i, Fintype (KU i)]
  (PX : NativeKrausPattern (RepeatedExtraction.addressedExtraction (p := p) sX.visits) KX)
  (PT : NativeKrausPattern (tailWithWaits B qX sX.order waitsX) KT)
  (PZ : NativeKrausPattern (RepeatedExtraction.addressedExtraction (p := p) sZ.visits) KZ)
  (PU : NativeKrausPattern (tailWithWaits C qZ sZ.order waitsZ) KU)

/-- Exact all-label coverage for this pair of physical recovery halves.
No injections from raw reports are used to identify fault locations. -/
theorem nativeHistory_masks_eq
    (uX : PX.Outcome) (uT : PT.Outcome) (uZ : PZ.Outcome) (uU : PU.Outcome) :
    historyMasks (NativeKrausPattern.extractionHistory (s := sX) PX uX)
      (NativeKrausPattern.tailHistory (C := B) (q := qX) (order := sX.order)
        (waits := waitsX) PT uT)
      (NativeKrausPattern.extractionHistory (s := sZ) PZ uZ)
      (NativeKrausPattern.tailHistory (C := C) (q := qZ) (order := sZ.order)
        (waits := waitsZ) PU uU) =
    RecoveryMasks.ofOccurrences (nativeRecoveryFootprint B C qX qZ sX sZ waitsX waitsZ)
      (selected (RecoveryClock.mark PX.marked PT.marked PZ.marked PU.marked)) := by
  rw [nativeRecoveryFootprint, RecoveryClock.ofOccurrences_selected]
  change (⟨(faultPorts (PX.steps uX)).image Prod.snd, (faultPorts (PT.steps uT)).image Prod.fst,
    (faultPorts (PZ.steps uZ)).image Prod.snd, (faultPorts (PU.steps uU)).image Prod.fst⟩ :
      RecoveryMasks I) = _
  rw [PX.projectedFaultPorts_eq, PT.projectedFaultPorts_eq, PZ.projectedFaultPorts_eq,
    PU.projectedFaultPorts_eq]

/-- From a global draw and four consistent restrictions, the
probability evaluator's mask tests imply physical good recovery for
every Kraus branch of that draw. -/
theorem nativeHistory_good_of_certified
    (e z : Word I p) (a : Finset (nativeRecoveryLocation B C qX qZ sX sZ waitsX waitsZ))
    (hmark : selected (RecoveryClock.mark PX.marked PT.marked PZ.marked PU.marked) = a)
    (ha : a ∈ RecoveryMasks.certifiedPatterns
      (nativeRecoveryFootprint B C qX qZ sX sZ waitsX waitsZ) Finset.univ
      (wordSupport e) (wordSupport z) qX qZ)
    (uX : PX.Outcome) (uT : PT.Outcome) (uZ : PZ.Outcome) (uU : PU.Outcome) :
    (historyMasks (NativeKrausPattern.extractionHistory (s := sX) PX uX)
      (NativeKrausPattern.tailHistory (C := B) (q := qX) (order := sX.order)
        (waits := waitsX) PT uT)
      (NativeKrausPattern.extractionHistory (s := sZ) PZ uZ)
      (NativeKrausPattern.tailHistory (C := C) (q := qZ) (order := sZ.order)
        (waits := waitsZ) PU uU)).Good e z qX qZ := by
  rw [nativeHistory_masks_eq PX PT PZ PU, hmark]
  exact (RecoveryMasks.fits_iff_good _ e z qX qZ).mp (RecoveryMasks.mem_certifiedPatterns.mp ha).2

end NativeRecovery

end RecoveryFaultSets

end FTQCLean.AharonovBenOr

/-!
## Owned native recovery locations and inherited local stochasticity

A rectangle owns occurrences, not ports. Its bad event is determined by
the actual four support unions, and is pushed forward from the original
fault draw together with the original instrument record.
-/

section

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

/-- Each child schedule is embedded in the physical clock, with a
unique owner for every included location. The local schedules may
have different types and may act on the same data coordinates. -/
structure OwnedRecovery {K : Type} (N : K → Type) (L I : Type) where
  tag : ∀ j, N j ↪ L
  separate : ∀ {j k}, j ≠ k → ∀ u v, tag j u ≠ tag k v
  footprint : (j : K) → N j → RecoveryMasks I
  inputDit : K → Finset I
  inputPhase : K → Finset I
  radiusDit : K → ℕ
  radiusPhase : K → ℕ

namespace OwnedRecovery

variable {K L I : Type} {N : K → Type} (R : OwnedRecovery N L I)

variable [DecidableEq L] [∀ j, Fintype (N j)]

/-- Restrict the single global draw to the actual local occurrence clock. -/
def draw (j : K) (F : Finset L) : Finset (N j) :=
  Finset.univ.filter fun t => R.tag j t ∈ F

@[simp]
theorem mem_draw {j : K} {F : Finset L} {t : N j} :
    t ∈ R.draw j F ↔ R.tag j t ∈ F := by
  simp [draw]

theorem draw_mono (j : K) {F G : Finset L} (h : F ⊆ G) :
    R.draw j F ⊆ R.draw j G :=
  fun _ ht => R.mem_draw.mpr (h (R.mem_draw.mp ht))

variable [DecidableEq I]

/-- The conservative bad predicate is the failure of the local
certificate, rather than a claim that every bad rectangle corrupts. -/
def Bad (j : K) (s : Finset (N j)) : Prop :=
  ¬ (RecoveryMasks.ofOccurrences (R.footprint j) s).Fits
    (R.inputDit j) (R.inputPhase j) (R.radiusDit j) (R.radiusPhase j)

instance badDecidable (j : K) (s : Finset (N j)) : Decidable (R.Bad j s) := by
  unfold Bad
  infer_instance

omit [DecidableEq L] [(j : K) → Fintype (N j)] in
theorem Bad.mono {j : K} {s t : Finset (N j)} (h : R.Bad j s) (hst : s ⊆ t) :
    R.Bad j t := by
  intro ht
  obtain ⟨hX, hT, hZ, hU⟩ := RecoveryMasks.ofOccurrences_mono (R.footprint j) hst
  exact h (ht.mono hX hT hZ hU)

variable [Fintype K]

/-- Badness depends on ownership and the draw, not on the measurement record. -/
def badParents (F : Finset L) : Finset K :=
  Finset.univ.filter fun j => R.Bad j (R.draw j F)

@[simp]
theorem mem_badParents {F : Finset L} {j : K} :
    j ∈ R.badParents F ↔ R.Bad j (R.draw j F) := by
  simp [badParents]

theorem badParents_mono {F G : Finset L} (h : F ⊆ G) :
    R.badParents F ⊆ R.badParents G :=
  fun j hj => R.mem_badParents.mpr ((R.mem_badParents.mp hj).mono R (R.draw_mono j h))

theorem good_of_not_mem_badParents {F : Finset L} {j : K}
    (hj : j ∉ R.badParents F) :
    R.draw j F ∈ RecoveryMasks.certifiedPatterns
      (R.footprint j) Finset.univ (R.inputDit j) (R.inputPhase j)
      (R.radiusDit j) (R.radiusPhase j) := by
  apply RecoveryMasks.mem_certifiedPatterns.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  exact not_not.mp fun h => hj (R.mem_badParents.mpr h)

variable [∀ j, DecidableEq (N j)]

/-- Enumerate only minimal failing subsets, not all supersets or
all subsets of a uniform cardinality. -/
def minimalBad (j : K) : Finset (Finset (N j)) :=
  Finset.univ.filter fun s => R.Bad j s ∧ ∀ t ∈ s.powerset.erase s, ¬ R.Bad j t

omit [DecidableEq L] [Fintype K] in
theorem mem_minimalBad {j : K} {s : Finset (N j)} :
    s ∈ R.minimalBad j ↔ R.Bad j s ∧ ∀ t ⊂ s, ¬ R.Bad j t := by
  simp only [minimalBad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Finset.mem_powerset]
  constructor
  · rintro ⟨hb, hm⟩
    exact ⟨hb, fun t ht => hm t ⟨ht.ne, ht.subset⟩⟩
  · rintro ⟨hb, hm⟩
    exact ⟨hb, fun t ht => hm t (Finset.ssubset_iff_subset_ne.mpr ⟨ht.2, ht.1⟩)⟩

omit [DecidableEq L] [Fintype K] in
theorem exists_minimalBad_subset (j : K) (s : Finset (N j)) (hs : R.Bad j s) :
    ∃ t ∈ R.minimalBad j, t ⊆ s := by
  revert hs
  refine Finset.strongInductionOn s ?_
  intro s ih hs
  by_cases h : s ∈ R.minimalBad j
  · exact ⟨s, h, Subset.rfl⟩
  · have hnot : ¬ ∀ t ⊂ s, ¬ R.Bad j t :=
      fun hall => h (R.mem_minimalBad.mpr ⟨hs, hall⟩)
    obtain ⟨t, h⟩ := not_forall.mp hnot
    have hts : t ⊂ s := by
      by_contra hn
      exact h (fun ht => (hn ht).elim)
    have ht : R.Bad j t := not_not.mp fun hn => h (fun _ => hn)
    obtain ⟨v, hv, hvt⟩ := ih t hts ht
    exact ⟨v, hv, hvt.trans hts.subset⟩

/-- Minimal witnesses mapped into the original, shared physical clock. -/
def witnesses (j : K) : Finset (Finset L) :=
  (R.minimalBad j).image (Finset.map (R.tag j))

theorem witness_exists_of_bad {F : Finset L} {j : K} (h : j ∈ R.badParents F) :
    ∃ w ∈ R.witnesses j, w ⊆ F := by
  obtain ⟨t, ht, htd⟩ := R.exists_minimalBad_subset j _ (R.mem_badParents.mp h)
  refine ⟨t.map (R.tag j), Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
  intro l hl
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hl
  exact R.mem_draw.mp (htd hu)

theorem bad_of_witness {F : Finset L} {j : K} {w : Finset L}
    (hw : w ∈ R.witnesses j) (hf : w ⊆ F) : j ∈ R.badParents F := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
  refine R.mem_badParents.mpr ((R.mem_minimalBad.mp ht).1.mono R ?_)
  intro u hu
  exact R.mem_draw.mpr (hf (Finset.mem_map.mpr ⟨u, hu, rfl⟩))

omit [Fintype K] in
theorem witnesses_disjoint {j k : K} (hjk : j ≠ k) {s t : Finset L}
    (hs : s ∈ R.witnesses j) (ht : t ∈ R.witnesses k) : Disjoint s t := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
  apply Finset.disjoint_left.mpr
  intro l hl hr
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hl
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hr
  exact R.separate hjk u v (hu.trans hv.symm)

section Law

variable [Fintype L] [DecidableEq K] {Ω : Type} [Fintype Ω]

/-- The exact certificate propagates a heterogeneous local stochastic
bound. No assumption of independence is made at either level. -/
theorem localStochastic (a : FTQCLean.FaultRecordLaw L Ω) :
    IsLocalStochastic (fun S => ∑ o, a.pushJoint (fun F _ => R.badParents F) S o)
      (fun j => a.budget (R.witnesses j)) := by
  classical
  apply a.pushJoint_localStochastic (fun F _ => R.badParents F) (fun _ => R.witnesses)
  · intro T F o _ hT
    have hex (j : K) (hj : j ∈ T) := R.witness_exists_of_bad (hT hj)
    choose g hg using hex
    let G (j : K) : Finset L := if h : j ∈ T then g j h else ∅
    have hG (j : K) (hj : j ∈ T) : G j ∈ R.witnesses j ∧ G j ⊆ F := by
      simpa only [G, dite_eq_left hj] using hg j hj
    exact ⟨G, hG, fun j hj k hk hjk => R.witnesses_disjoint hjk (hG j hj).1 (hG k hk).1⟩
  · intro T j hj
    exact le_rfl

/-- A new local stochastic law is obtained without discarding the
original record or resampling the lower-level draw. -/
noncomputable def promote (a : FTQCLean.FaultRecordLaw L Ω) : FTQCLean.FaultRecordLaw K Ω :=
  a.pushLaw (fun F _ => R.badParents F) (fun j => a.budget (R.witnesses j)) (R.localStochastic a)

theorem promote_event (a : FTQCLean.FaultRecordLaw L Ω) (E : Finset K → Ω → Prop) :
    (R.promote a).jointEventMass E = a.jointEventMass (fun F o => E (R.badParents F) o) :=
  a.pushLaw_jointEventMass _ _ (R.localStochastic a) E

/-- Two levels act on one original draw and one original record. -/
theorem promote_twice {J Y : Type} {M : J → Type} [DecidableEq Y]
    [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (Q : OwnedRecovery M K Y) (a : FTQCLean.FaultRecordLaw L Ω) (T : Finset J) (o : Ω) :
    (Q.promote (R.promote a)).joint T o =
      a.pushJoint (fun F _ => Q.badParents (R.badParents F)) T o :=
  a.pushJoint_pushLaw (fun F _ => R.badParents F) (fun S _ => Q.badParents S)
    _ (R.localStochastic a) T o

omit [Fintype K] [DecidableEq K] in
/-- If fewer than `d` owned faults cannot break the support test,
the exact minimal-witness rate starts at order `d`. -/
theorem budget_le_card_mul_pow (a : FTQCLean.FaultRecordLaw L Ω) (j : K) (d : ℕ)
    (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hr : ∀ l, a.rates l ≤ η)
    (hsafe : ∀ s : Finset (N j), s.card < d → ¬ R.Bad j s) :
    a.budget (R.witnesses j) ≤ (R.witnesses j).card * η ^ d := by
  classical
  calc a.budget (R.witnesses j)
      ≤ ∑ _w ∈ R.witnesses j, η ^ d := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
        have hsd : d ≤ s.card := by
          by_contra! hlt
          exact hsafe s hlt (R.mem_minimalBad.mp hs).1
        calc
          _ ≤ η ^ (s.map (R.tag j)).card := by
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun l _ => a.stochastic.rate_nonneg l) (fun l _ => hr l)
          _ ≤ η ^ d := by
            rw [Finset.card_map, show s.card = d + (s.card - d) by omega, pow_add]
            exact mul_le_of_le_one_right (pow_nonneg hη _) (pow_le_one₀ hη hη1)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Law

section Native

open FeedbackGate AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault
open FTQCLean.AharonovBenOr.NativeKrausPattern (selected)

omit [DecidableEq I] [Fintype K] in
/-- Pull the four actual stage marks back from the single draw. This
is the equality required by the native history certificate. -/
theorem selected_native_draw {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (R : OwnedRecovery (fun _ : K => RecoveryClock.Location A B C D) L I)
    (j : K) (F : Finset L) :
    selected (RecoveryClock.mark
      (fun a => decide (R.tag j (Sum.inl a) ∈ F))
      (fun b => decide (R.tag j (Sum.inr (Sum.inl b)) ∈ F))
      (fun c => decide (R.tag j (Sum.inr (Sum.inr (Sum.inl c))) ∈ F))
      (fun d => decide (R.tag j (Sum.inr (Sum.inr (Sum.inr d))) ∈ F))) = R.draw j F := by
  apply RecoveryClock.selected_eq_of_restrictions <;> simp

/-- The declarations for one physical two-half recovery, including
the supplied incoming support budgets. -/
structure NativeSchedule (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] where
  ditCode : LinearCode (ZMod p) I
  phaseCode : LinearCode (ZMod p) I
  ditRadius : ℕ
  phaseRadius : ℕ
  ditSchedule : Schedule I
  phaseSchedule : Schedule I
  ditWaits : List (PrivateReports.Site I p)
  phaseWaits : List (PrivateReports.Site I p)
  ditInput : Finset I
  phaseInput : Finset I

variable [Fintype I] {p : ℕ} [Fact p.Prime]

/-- The type of all actually addressed occurrences of the recovery. -/
abbrev NativeSchedule.Clock (s : NativeSchedule I p) :=
  nativeRecoveryLocation s.ditCode s.phaseCode s.ditRadius s.phaseRadius
    s.ditSchedule s.phaseSchedule s.ditWaits s.phaseWaits

/-- Use exactly the physical footprint of each local gate, not a
surrogate count or an arbitrary repeated-use upper bound. -/
noncomputable def ofNative (S : K → NativeSchedule I p)
    (tag : ∀ j, (S j).Clock ↪ L)
    (hsep : ∀ {j k}, j ≠ k → ∀ u v, tag j u ≠ tag k v) :
    OwnedRecovery (fun j => (S j).Clock) L I where
  tag := tag
  separate := hsep
  footprint j := nativeRecoveryFootprint (S j).ditCode (S j).phaseCode
    (S j).ditRadius (S j).phaseRadius (S j).ditSchedule (S j).phaseSchedule
    (S j).ditWaits (S j).phaseWaits
  inputDit j := (S j).ditInput
  inputPhase j := (S j).phaseInput
  radiusDit j := (S j).ditRadius
  radiusPhase j := (S j).phaseRadius

/-- A single injection of the dependent schedule concatenation is
enough to derive unique physical ownership. Cross-rectangle
disjointness is not a second premise in this representation. -/
noncomputable def ofNativeEmbedding (S : K → NativeSchedule I p)
    (clock : (Σ j, (S j).Clock) ↪ L) : OwnedRecovery (fun j => (S j).Clock) L I :=
  ofNative S (fun j => (Function.Embedding.sigmaMk j).trans clock)
    (fun h u v he => h (congrArg Sigma.fst (clock.injective
      (show clock ⟨_, u⟩ = clock ⟨_, v⟩ from he))))

end Native

end OwnedRecovery

end FTQCLean.AharonovBenOr.RecoveryFaultSets

end
