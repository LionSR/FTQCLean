/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OccurrenceMaskRecovery

/-!
# Native fault ledgers for the four recovery schedules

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
