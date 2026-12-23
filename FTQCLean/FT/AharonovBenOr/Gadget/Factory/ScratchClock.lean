/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SelectionLifetime

/-!
# Selection ports during scratch initialization

At every scratch initializer the paired flags and both data words
are already present. The scratch sites grow by the native coordinate
prefix. An idle uses the live basis after that initializer and is
eligible only on a different wire. The branch keeps the full paired
report and arbitrary reference, with dirty output scratch retained.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryScratchClock

open PreparedFactory
open ElementaryReplacement (coordinates appendScratch)
open AddressedFaultSupport (eval)
open ElementarySwap (withScratch)
open FactoryResourceClock (live mem_live_succ_and_ne_iff)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "Site" => ElementarySwap.Site I
local notation "Grid" => FlaggedCoupling.Grid I p
local notation "Basis" => ElementarySwap.Basis I p
local notation "Sys" => (fun _ : Site => ZMod p)

/-- The data and physical flag ports are present throughout scratch
allocation. A scratch site exists only within the live prefix. -/
def Present (n : ℕ) : Site → Prop
  | (_, some _) => True
  | (i, none) => i ∈ live n

noncomputable instance (n : ℕ) : DecidablePred (Present (I := I) n) := fun x =>
  match x with
  | (_, some _) => isTrue trivial
  | (i, none) => inferInstanceAs (Decidable (i ∈ live n))

abbrev LiveSite (n : ℕ) := {s : Site // Present n s}

/-- At the initializer tick, a wait may affect exactly a previously
live site. This rules out the active initializer and absent scratch. -/
theorem admissible_iff (n : Fin (coordinates I).length) (s : Site) :
    Present (n.val + 1) s ∧ s ≠ ((coordinates I)[n.val], none) ↔ Present n.val s := by
  rcases s with ⟨i, _ | w⟩
  · simpa only [Present, Ne, Prod.mk.injEq, true_and, and_true] using mem_live_succ_and_ne_iff n i
  · simp [Present]

/-- A disjoint local idle after one native scratch initializer. -/
structure Slot (I : Type) [Fintype I] [DecidableEq I] where
  tick : Fin (coordinates I).length
  site : ElementarySwap.Site I
  resident : Present tick.val site

/-- The physical site in the actual partial basis after this tick. -/
def Slot.liveSite (s : Slot I) : LiveSite (I := I) (s.tick.val + 1) :=
  ⟨s.site, ((admissible_iff s.tick s.site).mpr s.resident).1⟩

/-- These scratch ticks are the same occurrences as the already
verified spectator clock, with the same initializer as active port. -/
noncomputable def Slot.activeTick (s : Slot I) : FactorySelectionLifetime.Tick p I :=
  .scratch s.tick

/-- Retain the given active grid and initialize the scratch prefix in zero. -/
def initializePrefix (n : ℕ) : Grid ↪ (LiveSite (I := I) n → ZMod p) where
  toFun x s := withScratch p x 0 s.val
  inj' := by
    intro x y h
    funext ⟨i, w⟩
    exact congrFun h ⟨(i, some w), trivial⟩

/-- Composing the prefix with its remaining scratch allocations yields
exactly the full clean scratch attachment on the given active grid. -/
theorem complete_prefix (n : ℕ) (x : Grid) :
    BlankAllocation.appendZero (Present (I := I) n) (initializePrefix p n x) =
      withScratch p x 0 := by
  funext u
  rcases u with ⟨i, _ | w⟩
  · change (if h : Present n (i, none) then (withScratch p x 0) (i, none) else 0) = 0
    split_ifs <;> rfl
  · exact BlankAllocation.appendZero_at (Present n) (initializePrefix p n x) ⟨(i, some w), trivial⟩

private noncomputable abbrev gates := ElementarySwap.addressedSteps p (coordinates I)

/-- Active columns of the physical program. Only the sites in the
prefix exist at the idle. Remaining scratch is then allocated prior
to the genuine selection gate list. -/
noncomputable def Slot.columns (s : Slot I) (K : DitOp) : Matrix Basis Grid ℂ :=
  let n := s.tick.val + 1
  let J := BlankAllocation.appendZero (A := ZMod p) (Present (I := I) n)
  eval (gates (I := I) p) * Matrix.basisInclusion J *
    ManyBody.placeAt (X := fun _ : LiveSite (I := I) n => ZMod p) s.liveSite K *
    Matrix.basisInclusion (initializePrefix p n)

/-- Move a local idle to the full selection input. This works on every
active-grid column, including nonzero flags and entangled data. -/
theorem Slot.columns_apply (s : Slot I) (K : DitOp) (y : Basis) (x : Grid) :
    s.columns p K y x =
      (eval (gates (I := I) p) * ManyBody.placeAt (X := Sys) s.site K) y (withScratch p x 0) := by
  rw [Slot.columns, Matrix.mul_basisInclusion_apply]
  rw [BlankAllocation.appendZero_transport_entry, complete_prefix]
  rfl

local notation "TRef" => TailReference R I p
local notation "Held" => PairedReplacement.Spectator TRef I p
local notation "Out" => PairedReplacement.Output TRef I p
local notation "Work" => TailOutput R I p

local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (TailInput R I p) := inferInstance
local instance : DecidableEq Out := inferInstance
local instance : DecidableEq Work := inferInstance
local instance : DecidableEq (PairedReplacement.SpareBank I p) := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype Out := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance

/-- Keep the actual reference, original probes, and nonflag work alongside
all physical active columns. -/
noncomputable def Slot.workColumns (s : Slot I) (K : DitOp) : Matrix Work Out ℂ :=
  Matrix.of fun y x =>
    s.columns p K (withScratch p (PairedReplacement.layout p y.1).2 y.2)
      (PairedReplacement.layout p x).2 *
      (1 : Matrix Held Held ℂ) (PairedReplacement.layout p y.1).1 (PairedReplacement.layout p x).1

/-- The very same data, flag, or scratch port acts on the post-allocation
native layout, with the spectator output left in its original basis. -/
theorem Slot.workColumns_eq (s : Slot I) (K : DitOp) :
    s.workColumns (R := R) p K =
      FinalFactoryFault.workOp p (eval (gates (I := I) p) *
        ManyBody.placeAt (X := Sys) s.site K) * Matrix.basisInclusion (appendScratch p) := by
  ext y x
  rw [Matrix.mul_basisInclusion_apply, FinalFactoryFault.workOp_apply, Slot.workColumns,
    Matrix.of_apply, Slot.columns_apply]
  rfl

/-- Apply the idle after the designated physical initializer. Preparation
of the paired bank and the final flag projection are the native ones. -/
noncomputable def Slot.branch (s : Slot I) (C D : Set W) (K : DitOp) (f : W) :
    Matrix Work (TailInput R I p) ℂ :=
  FinalFactoryFault.projectReport p f *
    (s.workColumns p K * PairedReplacement.prepare p TRef C D)

/-- The replacement lies on the original ports of the first selection
gate that touches the wire. All report branches use this one gate. -/
theorem Slot.resolve (s : Slot I) (C D : Set W) (K : DitOp) :
    ∃ r : FinalFactoryFault.SwapCut (I := I) p,
      (s.site ∈ r.gate.ports ∧ ∀ g ∈ r.before, s.site ∉ g.ports) ∧
      ∀ f : W, s.branch (R := R) p C D K f = FinalFactoryFault.branch p C D (.swap r) f := by
  let gs := gates (I := I) p
  let E := ManyBody.placeAt (X := Sys) s.site K
  have ht : ∃ g ∈ gs, s.site ∈ g.ports :=
    ElementarySwap.addressedSteps_touches p (coordinates I) s.site.1 (by simp [coordinates])
      s.site.2
  have hs : E ∈ ManyBody.supportedOperators Sys {s.site} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨t⟩ := FactoryInitialization.FirstTouch.exists_of_mem p id gs s.site ht
  have hrun := t.eval_prepend E hs
  simp only [List.map_id, id_eq] at hrun
  let r : FinalFactoryFault.SwapCut (I := I) p :=
    ⟨t.before, t.gate, t.after, t.cut, t.gate.op * E, mul_mem t.gate.supported
      (ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr t.touches) hs)⟩
  refine ⟨r, ⟨t.touches, t.untouched⟩, fun f => ?_⟩
  rw [Slot.branch, Slot.workColumns_eq, FinalFactoryFault.branch_swap_eq_program]
  change _ = FinalFactoryFault.swapBranchWithProgram p C D
    (eval t.after * (t.gate.op * E) * eval t.before) f
  rw [← hrun]
  simp only [FinalFactoryFault.swapBranchWithProgram, Matrix.mul_assoc]
  rfl

/-- The full native factory with one of the declared scratch-stage
waits. Both report banks, dirty scratch and live reference are kept. -/
noncomputable def Slot.factoryBranch (s : Slot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  s.branch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) K f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- Route the actual allocation-time fault into the existing factory
certificate, with a location independent of the retained report. -/
theorem Slot.factoryBranch_resolve [Nonempty I] (s : Slot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W, s.factoryBranch (R := R) p α ha h₀ e K f =
      r.branch p f := by
  obtain ⟨r, _, hr⟩ := s.resolve (R := R) p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) K
  exact ⟨.finalTail (.swap r), fun f => by
    rw [Slot.factoryBranch, hr]
    rfl⟩

/-- Ideal correction produces the logical-zero factor for the selected
output, with the full physical record in the residual amplitude. -/
theorem Slot.logicalZero [Nonempty I] (s : Slot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : DitOp) (ψ : R → ℂ) :
    ∃ junk : FactoryOutputRecord R I p → W × W → ℂ,
      ∀ t x v y, correctSlice p α ha h₀ d
        (fun a => (s.factoryBranch p α ha h₀ e K t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a)) ((x, v), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (v, y) := by
  obtain ⟨r, hr⟩ := s.factoryBranch_resolve (R := R) p α ha h₀ e K
  simpa only [hr] using locatedFault_logicalZero p α ha h₀ e hm hd r ψ

/-- The two families of live spectator wires at a scratch initializer:
ports of selection and the separately retained physical records. -/
inductive Wait (I : Type) [Fintype I] [DecidableEq I] where
  | selectionPort (slot : Slot I)
  | record (tick : Fin (coordinates I).length) (wire : FactorySelectionLifetime.Wire p I)

/-- A unified full-branch model for waits disjoint from the active
scratch initializer. The choice specifies the physical wire. -/
noncomputable def Wait.factoryBranch (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  match j with
  | .selectionPort s => s.factoryBranch p α ha h₀ e K f
  | .record t w => FactorySelectionLifetime.factoryBranch p α ha h₀ e (.scratch t) w K f

/-- Resolve each declared wait either to a native gate replacement
or to its own retained record site, for the complete fixed-report map. -/
theorem Wait.resolve [Nonempty I] (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e ⊕ FactorySelectionLifetime.Wire p I, ∀ f : W,
      j.factoryBranch (R := R) p α ha h₀ e K f =
        match r with
        | .inl loc => loc.branch p f
        | .inr w => FactoryClockedIdle.heldOutputOp p (w.op p K) *
            nativeFactoryBranch p R α ha h₀ e 0 f := by
  cases j with
  | selectionPort s =>
    obtain ⟨r, hr⟩ := s.factoryBranch_resolve (R := R) p α ha h₀ e K
    exact ⟨.inl r, hr⟩
  | record t w =>
    exact ⟨.inr w, FactorySelectionLifetime.factoryBranch_terminal p α ha h₀ e (.scratch t) w K⟩

end FTQCLean.AharonovBenOr.FactoryScratchClock
