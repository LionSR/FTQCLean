/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Instrument
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.InitializerInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SelectionInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.NormalizedInstrument

/-!
# Native complementary factory columns as complete syndrome sources

We retain the hidden environment, flag and discarded registers in the
preparation label. The unit input is the fresh source boundary, separate
from the live data. All seven classes of births, the elementary
conditional selection schedule, selected-word idles and flag readout
ports use actual declared local replacement families.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.NativeSource

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "Grid" => ElementarySwap.Basis I p
local notation "Sys" => fun _ : ElementarySwap.Site I => ZMod p

variable {R : Type} [Fintype R] [DecidableEq R] (a : R)

/-- Turn the true recorded terminal instrument into its preparation
columns. The total mass follows from its Gram matrix. -/
def columns (K : KrausFamily R (W × R)) (h : K.IsTP) : Source I p where
  Label := K.Index × R
  ket i x := K.op i.1 (x, i.2) a
  gram := by
    have he := congrArg (fun M : Matrix R R ℂ => M a a)
      (show ∑ i, (K.op i)ᴴ * K.op i = 1 from h)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply, Matrix.one_apply_eq] at he ⊢
    rw [← he]
    exact sum_congr rfl fun _ _ => sum_comm

local notation "Ref" => TailReference R I p
local notation "Work" => TailOutput R I p

local instance hereRef : Fintype Ref := inferInstance
local instance hereLive : Fintype (PairedReplacement.Live Ref I p) := inferInstance
local instance hereBank : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance hereOutput : Fintype (PairedReplacement.Output Ref I p) := inferInstance
local instance hereWork : Fintype Work := inferInstance
local instance hereEq : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

/-- Actual noise-free complementary factory with terminal flag measurements. -/
def fresh : Source I p :=
  let M := RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e
  columns a (terminal (R := R) p (KrausFamily.single M))
    (terminal_isTP (R := R) p (KrausFamily.single M) (by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    exact cleanBeforeReadout_isometry (R := R) p α ha h₀ e))

-- Identify the concrete columns at the native spectator configuration.
theorem fresh_ideal (hk : k < Fintype.card I) (i : (fresh a α ha h₀ e).Label) :
    ∃ c : ℂ, (fresh a α ha h₀ e).ket i =
      c • syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup := by
  rcases i with ⟨⟨⟨t, b⟩, j⟩, r⟩
  let M := RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e
  have he : (fun x => (terminal (R := R) p (KrausFamily.single M)).op ⟨⟨t, b⟩, j⟩ (x, r) a) =
      FactoryOutputRecovery.branchSlice p
        (RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e)
        (Pi.single a 1) (sliceRecord p b r j) := by
    funext x
    rw [terminal_entry]
    simp only [FactoryOutputRecovery.branchSlice, Matrix.mulVec_single_one]
    rfl
  change ∃ c : ℂ, (fun x => (terminal (R := R) p (KrausFamily.single M)).op
    ⟨⟨t, b⟩, j⟩ (x, r) a) = _
  rw [he]
  exact RecoveryComplementaryFactory.clean_selectedScalar p α ha h₀ e hk _ _

def birth (l : Initializer p e) (K : KrausFamily PUnit (ZMod p)) (h : K.IsTP) : Source I p :=
  let P := FactoryInitializerInstrument.initializerPrefix (R := R) p α ha h₀ e l K
  columns a (terminal p P) (terminal_isTP p P
    (FactoryInitializerInstrument.prefix_isTP (R := R) p α ha h₀ e l h))

theorem birth_support (hp : 1 ≤ k) (hk : k < Fintype.card I)
    (l : Initializer p e) (K : KrausFamily PUnit (ZMod p)) (h : K.IsTP)
    (i : (birth a α ha h₀ e l K h).Label) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      ((birth a α ha h₀ e l K h).ket i) :=
  FactoryInitializerInstrument.slice_support (R := R) p α ha h₀ e hp hk l K i.1 a i.2

def swap (q : SelectionTick (I := I) p) (K : KrausFamily Grid Grid) (h : K.IsTP) :
    Source I p :=
  let P := FactorySelectionInstrument.selectionPrefix (R := R) p α ha h₀ e q K
  columns a (terminal p P) (terminal_isTP p P
    (FactorySelectionInstrument.selectionPrefix_isTP (R := R) p α ha h₀ e q h))

theorem swap_support (hk : k < Fintype.card I)
    (q : SelectionTick (I := I) p) (K : KrausFamily Grid Grid) (h : K.IsTP)
    (hl : ∀ i, K.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[q.val].ports)
    (i : (swap a α ha h₀ e q K h).Label) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      ((swap a α ha h₀ e q K h).ket i) :=
  FactorySelectionInstrument.slice_support (R := R) p α ha h₀ e hk q K hl i.1 a i.2

def last (q : FactoryTerminalClock.Tick I) (K : KrausFamily (ZMod p) (ZMod p)) (h : K.IsTP) :
    Source I p :=
  let P := terminalFaultPrefix (R := R) p α ha h₀ e q K
  columns a (terminal (R := R) p P)
    (terminalFault_isTP (R := R) p α ha h₀ e q h)

theorem last_support (hk : k < Fintype.card I)
    (q : FactoryTerminalClock.Tick I) (K : KrausFamily (ZMod p) (ZMod p)) (h : K.IsTP)
    (i : (last a α ha h₀ e q K h).Label) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      ((last a α ha h₀ e q K h).ket i) := by
  apply terminal_slice_support (R := R) p α h₀ k
    (terminalFaultPrefix (R := R) p α ha h₀ e q K) _ i.1 a i.2
  intro j ψ t
  rw [funext (terminalFaultPrefix_eq (R := R) p α ha h₀ e q K j)]
  exact RecoveryComplementaryFactory.terminal_support p α ha h₀ e hk q (K.op j) ψ t

end

end FTQCLean.AharonovBenOr.NativeSource
