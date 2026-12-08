/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactorySingleFault

/-!
# Chronological locations in the polynomial verified-zero factory

Use a serial ordering within each layer of disjoint gates. The lists of
copy, encoder, arithmetic and swap gates are the lists used by the
corresponding branch proofs. Initialization entries distinguish the
copied raw bank from the additional compiler workspace. The declared
post-selection delay has one identity slot per selected data dit. The
readout reads the final flags only, after coherent selection.
-/

namespace FTQCLean.AharonovBenOr.PreparedFactory.Schedule

open FactoryProbes (Word)
open ElementaryReplacement (coordinates)
open AddressedFaultSupport

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

/-- The four forward locations at each coordinate. -/
inductive HeadGate where
  | sum12
  | sum34
  | firstFourier
  | thirdFourier

/-- One labelled occurrence. List positions distinguish repeated uses
of the same addressed elementary gate. Blocks use zero-based indices. -/
inductive Step (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] where
  | initializeResource (block : Fin 5) (i : I)
  | initializeSeed (block : Fin 5) (i : I)
  | seedFourier (block : Fin 5) (i : I)
  | fill (block : Fin 5) (gate : FeedbackGate I p)
  | head (gate : HeadGate) (i : I)
  | initializePreCopy (lane source : I)
  | preliminaryCopy (lane source : I)
  | initializePreWorkspace (lane : I) (site : PrivateRejectionFlags.CompilerSite I p)
  | prePredicate (lane : I) (gate : FeedbackGate (PrivateRejectionFlags.CompilerSite I p) p)
  | coupling (i : I) (gate : ElementarySwap.GateSpec FlaggedCoupling.Port p)
  | inverseFourier (i : I)
  | initializeFinalCopy (lane : I) (source : Bool × I)
  | finalCopy (lane : I) (source : Bool × I)
  | initializeFinalWorkspace (lane : I) (site : PairedReplacement.LaneSite I p)
  | finalPredicate (lane : I) (gate : FeedbackGate (PairedReplacement.LaneSite I p) p)
  | initializeSwapScratch (i : I)
  | swap (gate : Gate (fun _ : ElementarySwap.Site I => ZMod p))
  | selectedIdle (i : I)
  | flagReadout (i : I)

/-- Raw workspace coordinates filled by a live copy SUM. -/
def isCopySite {A : Type} {n : ℕ} : FeedbackCircuit.Site (Option A) n → Bool
  | .raw (some _) => true
  | _ => false

/-- Compile the actual five-resource schedule into one chronological
list, including the boundary locations. The two separate zero banks
are allocated at their respective first use. -/
noncomputable def nativeSchedule (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : List (Step I p) := by
  classical
  let ix := coordinates I
  let blocks := (Finset.univ : Finset (Fin 5)).toList
  let seeds := (Finset.univ : Finset (Fin d)).toList
  let pre := PrivateRejectionFlags.visits I
  let fin := PairedReplacement.visits I
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let preWork := (Finset.univ : Finset (PrivateRejectionFlags.CompilerSite I p)).toList
  let finWork := (Finset.univ : Finset (PairedReplacement.LaneSite I p)).toList
  exact blocks.flatMap (fun b => ix.map (fun i =>
      if i ∈ Set.range e then .initializeSeed b i else .initializeResource b i) ++
      seeds.map (fun j => .seedFourier b (e j)) ++
      (ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)).map (.fill b)) ++
    [HeadGate.sum12, .sum34, .firstFourier, .thirdFourier].flatMap (fun g => ix.map (.head g)) ++
    pre.map (fun v => .initializePreCopy v.1 v.2) ++
    pre.map (fun v => .preliminaryCopy v.1 v.2) ++
    ix.flatMap (fun i =>
      (preWork.filter (fun s => !isCopySite s)).map (.initializePreWorkspace i)) ++
    ix.flatMap (fun i => (PrivateRejectionFlags.laneSchedule p C).map (.prePredicate i)) ++
    ix.flatMap (fun i => (ElementaryCoupling.cellSteps p).map (.coupling i)) ++
    ix.map .inverseFourier ++
    fin.map (fun v => .initializeFinalCopy v.1 v.2) ++
    fin.map (fun v => .finalCopy v.1 v.2) ++
    ix.flatMap (fun i =>
      (finWork.filter (fun s => !isCopySite s)).map (.initializeFinalWorkspace i)) ++
    ix.flatMap (fun i => (PairedReplacement.laneSchedule p C D).map (.finalPredicate i)) ++
    ix.map .initializeSwapScratch ++
    (ElementarySwap.addressedSteps p ix).map .swap ++
    ix.map (Step.selectedIdle (p := p)) ++ ix.map (Step.flagReadout (p := p))

/-- Hold then read. The selected data idles begin after replacement
and every report read comes after that declared delay. -/
theorem nativeSchedule_suffix (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    ∃ earlier, nativeSchedule p α ha h₀ e = earlier ++
      (coordinates I).map Step.selectedIdle ++ (coordinates I).map Step.flagReadout := by
  unfold nativeSchedule
  exact ⟨_, rfl⟩

/-- The physical operation family associated with a listed slot.
The nonseed initialization contract uses positive code degree. -/
inductive FaultStatus where
  | coveredGate
  | seedInitialization
  | nonseedInitialization
  | copyInitialization
  | workspaceInitialization
  | scratchInitialization
  | selectedIdle
  | flagInstrument
  | unmodeled
  deriving DecidableEq

def Step.faultStatus : Step I p → FaultStatus
  | .initializeResource .. => .nonseedInitialization
  | .initializePreCopy .. | .initializeFinalCopy .. => .copyInitialization
  | .initializePreWorkspace .. | .initializeFinalWorkspace .. => .workspaceInitialization
  | .initializeSwapScratch .. => .scratchInitialization
  | .initializeSeed .. => .seedInitialization
  | .selectedIdle _ => .selectedIdle
  | .flagReadout _ => .flagInstrument
  | _ => .coveredGate

end FTQCLean.AharonovBenOr.PreparedFactory.Schedule
