/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.BankAllocationClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PreliminaryChronology

/-!
# Waits during either private copy-bank allocation

The source word is already present. The actual visit list allocates
one new raw target at each tick, before any copy SUMs run. A wait
acts on the source or a resident raw target in that partial basis.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryCopyAllocationClock

open AddressedFaultSupport (eval)
open FactoryInitialization (copyGate copyGate_touches FirstTouch)
open RepeatedExtraction (Word Site Basis wordBasis addressedExtraction faultColumns)
open PreparedFactory

variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (p : ℕ) [Fact p.Prime]

/-- The live source wires at the beginning of either allocation. -/
def sources : Finset (Site I J) := Finset.univ.filter (fun s => s.1 = none)

/-- Every initializer visits a physical target with its own lane and source label. -/
def targets (visits : List (J × I)) : List (Site I J) :=
  visits.map (fun v => (some v.1, v.2))

abbrev Slot (visits : List (J × I)) := BankAllocationClock.Slot sources (targets visits)

/-- Only source coordinates carry amplitudes at the start of this allocation. -/
def sourceEmbedding : Word I p ↪ Basis I J p :=
  (⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩ :
    Word I p ↪ Word I p × (J → Word I p)).trans wordBasis.symm.toEmbedding

private theorem source_zero_off (visits : List (J × I)) (n : ℕ) (x : Word I p) (s : Site I J)
    (h : s ∉ BankAllocationClock.live sources (targets visits) n) :
    sourceEmbedding p x s = 0 := by
  rcases s with ⟨_ | j, i⟩
  · exact (h (Finset.mem_union_left _ (by simp [sources]))).elim
  · rfl

/-- A wait on a separate factor after one of the raw-target initializers. -/
noncomputable def heldColumns {H Y : Type} [Fintype H] [DecidableEq H]
    (visits : List (J × I)) (t : Fin (targets visits).length)
    (M : Matrix Y (Basis I J p) ℂ) (E : Matrix H H ℂ) :
    Matrix (Y × H) (Word I p × H) ℂ :=
  let l := BankAllocationClock.live sources (targets visits) (t.val + 1)
  BankAllocationClock.untouchedColumns l
    (sourceEmbedding p) (source_zero_off p visits (t.val + 1)) M E

theorem heldColumns_split {H Y : Type} [Fintype H] [DecidableEq H]
    (visits : List (J × I)) (t : Fin (targets visits).length)
    (M : Matrix Y (Basis I J p) ℂ) (E : Matrix H H ℂ) :
    heldColumns p visits t M E = (M * Matrix.basisInclusion (sourceEmbedding p)) ⊗ₖ E :=
  BankAllocationClock.untouchedColumns_split _ _ _ _ _

/-- Run the original copy SUM list from the true partial raw-bank cut.
Every original source and raw register remains in the output. -/
noncomputable def Slot.columns {visits : List (J × I)} (s : Slot visits)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix (Word I p × (J → Word I p)) (Word I p) ℂ :=
  let l := BankAllocationClock.live sources (targets visits) (s.tick.val + 1)
  let M := (eval (addressedExtraction (p := p) visits)).submatrix wordBasis.symm id
  BankAllocationClock.columns l (sourceEmbedding p) (source_zero_off p visits (s.tick.val + 1))
    ⟨s.site, s.present⟩ K M

/-- The wait reaches the first actual copy SUM on its original site.
The witness identifies exactly that native cut, with its dirty output. -/
theorem Slot.resolve {visits : List (J × I)} (hvisits : ∀ v, v ∈ visits)
    (s : Slot visits) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : AddressedIdle.Replacement (copyGate p) visits,
      (s.site ∈ (copyGate p r.gate).ports ∧ ∀ g ∈ r.before, s.site ∉ (copyGate p g).ports) ∧
      s.columns p K = faultColumns r.before r.after r.op := by
  let E := ManyBody.placeAt (X := fun _ : Site I J => ZMod p) s.site K
  have hs : E ∈ ManyBody.supportedOperators (fun _ : Site I J => ZMod p) {s.site} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  have hlen : (targets visits).length = visits.length := List.length_map _
  let v := visits[s.tick.val]'(hlen ▸ s.tick.isLt)
  have ht : ∃ w ∈ visits, s.site ∈ (copyGate p w).ports := by
    rcases hs' : s.site with ⟨_ | lane, i⟩
    · refine ⟨(v.1, i), hvisits _, ?_⟩
      simp [copyGate, RepeatedExtraction.extractionGate, FeedbackGate.addressed,
        FeedbackGate.ports]
    · exact ⟨(lane, i), hvisits _, hs' ▸ (copyGate_touches p (lane, i) (lane, i)).mpr rfl⟩
  obtain ⟨t⟩ := FirstTouch.exists_of_mem p (copyGate p) visits s.site ht
  have hr := t.eval_prepend E hs
  let r : AddressedIdle.Replacement (copyGate p) visits :=
    ⟨t.before, t.gate, t.after, t.cut, (copyGate p t.gate).op * E,
      mul_mem (copyGate p t.gate).supported (ManyBody.supportedOperators_mono
        (Finset.singleton_subset_iff.mpr t.touches) hs)⟩
  refine ⟨r, ⟨t.touches, t.untouched⟩, ?_⟩
  ext y x
  rw [Slot.columns, BankAllocationClock.columns_apply, FactoryClockedIdle.copy_address]
  change (eval (visits.map (copyGate p)) * E) (wordBasis.symm y) (sourceEmbedding p x) = _
  rw [hr]
  simp only [r, faultColumns, Matrix.of_apply, FactoryClockedIdle.copy_address]
  rfl

abbrev Preliminary (I : Type) [Fintype I] [DecidableEq I] := Slot (PrivateRejectionFlags.visits I)
abbrev Final (I : Type) [Fintype I] [DecidableEq I] := Slot (PairedReplacement.visits I)

variable [Fintype R] [DecidableEq R]

local notation "W" => Word I p
local notation "Held" => PrivateRejectionFlags.LiveData (Spectators R I p) I p
local notation "Copied" => Head R I p × PrivateRejectionFlags.Raw I p
local notation "TRef" => TailReference R I p
local notation "FinalRaw" => I → PairedReplacement.Probe I p
local notation "Input" => TailInput R I p
local notation "Output" => PairedReplacement.Output TRef I p

local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : DecidableEq (Head R I p) := inferInstance
local instance : DecidableEq Copied := inferInstance
local instance : Fintype (Spectators R I p) := inferInstance
local instance : Fintype Held := inferInstance
local instance : Fintype (Head R I p) := inferInstance
local instance : Fintype Copied := inferInstance
local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype (WithPreBank R I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (WithPreBank R I p) := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq Input := inferInstance
local instance : DecidableEq Output := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype Input := inferInstance
local instance : Fintype Output := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

private noncomputable def preliminaryColumns (s : Preliminary I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix Copied (Head R I p) ℂ :=
  Matrix.of fun y x => (1 : Matrix Held Held ℂ) y.1.1 x.1 * s.columns p K (y.1.2, y.2) x.2

private noncomputable def finalColumns (s : Final I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix (Input × FinalRaw) Input ℂ :=
  Matrix.of fun y x => (1 : Matrix (PairedReplacement.Live TRef I p)
    (PairedReplacement.Live TRef I p) ℂ) y.1.1 x.1 * s.columns p K (y.1.2, y.2) x.2

/-- The preliminary physical suffix reads the actually produced bank,
including the dirty copies induced by an allocation-time wait. -/
noncomputable def preliminaryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Preliminary I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  FactoryPreliminaryChronology.finish p α ha h₀ e
    (FactoryPreliminaryChronology.compileAfterCopy p
      (PrivateRejectionFlags.predicateBank p (zeroLabelCode α h₀ d)) * preliminaryColumns p s K) f

/-- The same preliminary copy replacement works in all full factory branches. -/
theorem preliminaryBranch_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Preliminary I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : PreliminaryCopyCut (I := I) p, ∀ f : W,
      preliminaryBranch (R := R) p α ha h₀ e s K f =
      (LocatedFault.preliminaryCopy (α := α) (ha := ha) (h₀ := h₀) (e := e) r).branch p f := by
  obtain ⟨t, _, ht⟩ := Slot.resolve (I := I) (J := I) (visits := PrivateRejectionFlags.visits I)
    p PrivateRejectionFlags.visits_all s K
  let r : PreliminaryCopyCut (I := I) p :=
    ⟨t.before, t.gate, t.after, t.cut, t.op, t.supported⟩
  refine ⟨r, fun f => ?_⟩
  have hs : s.columns p K = faultColumns r.before r.after r.replacement := ht
  have h : preliminaryColumns (R := R) p s K =
      PrivateRejectionFlags.replacementColumns p Held r.before r.after r.replacement := by
    ext y x
    change (1 : Matrix Held Held ℂ) y.1.1 x.1 * s.columns p K (y.1.2, y.2) x.2 = _
    rw [hs]
    rfl
  unfold preliminaryBranch
  rw [h]
  rfl

/-- The final allocation wait encounters the actual paired predicate,
elementary selection and flag readout after the physical copy circuit. -/
noncomputable def finalBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Final I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  let B := PairedReplacement.predicateBank p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
  let A := ((1 : Matrix Input Input ℂ) ⊗ₖ B) *
    Matrix.basisInclusion (PairedReplacement.allocateBank p)
  (FinalFactoryFault.projectReport p f *
    (ElementaryReplacement.swapColumns p TRef * (A * finalColumns p s K))) *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- The same final copy replacement works in all full factory branches. -/
theorem finalBranch_resolve (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Final I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.CopyCut (I := I) p, ∀ f : W,
      finalBranch (R := R) p α ha h₀ e s K f =
        FinalFactoryFault.nativeCopyBranch p α ha h₀ e r f := by
  obtain ⟨t, _, ht⟩ := Slot.resolve (I := Bool × I) (J := I) (visits := PairedReplacement.visits I)
    p (fun _ => by simp [PairedReplacement.visits]) s K
  let r : FinalFactoryFault.CopyCut (I := I) p :=
    ⟨t.before, t.gate, t.after, t.cut, t.op, t.supported⟩
  refine ⟨r, fun f => ?_⟩
  have hs : s.columns p K = faultColumns r.before r.after r.replacement := ht
  have h : finalColumns (R := R) p s K = FinalFactoryFault.copyColumnsWithFault p r := by
    ext y x
    change (1 : Matrix (PairedReplacement.Live TRef I p) (PairedReplacement.Live TRef I p) ℂ)
      y.1.1 x.1 * s.columns p K (y.1.2, y.2) x.2 = _
    rw [hs]
    rfl
  unfold finalBranch FinalFactoryFault.nativeCopyBranch FinalFactoryFault.copyBranch
    FinalFactoryFault.prepareWithCopyFault
  rw [h]

end FTQCLean.AharonovBenOr.FactoryCopyAllocationClock
