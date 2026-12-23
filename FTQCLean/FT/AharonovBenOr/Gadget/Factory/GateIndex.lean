/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WireCoverage

/-!
# Original physical gate-fault locations in the native factory

For each active gate tick, the payload is either a matrix on its
original local dit basis or a full-grid matrix with proved support on
the actual ports. The replacement preserves the native prefix and
suffix of the addressed stage.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryGateIndex

open PreparedFactory
open PreparedFactory.Schedule (HeadGate Step nativeSchedule)
open FactoryWireClock
open ElementaryReplacement (coordinates)
open FactoryResourceCoverage (BlockTick Fill)
open FactoryResourceClock (seedSites)
open FactoryHeadCouplingCoverage (ForwardTick CouplingTick)
open FactorySelectionCoverage (SelectionTick)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Dit" => ZMod p

/-- An actual occurrence in a gate phase of the serial schedule. Fresh
wire initializers, selected identities and flag instruments have
separate payload shapes in the source location index. -/
inductive Tick (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) where
  | seed (b : BlockTick) (j : Fin (seedSites e).length)
  | fill (b : BlockTick) (j : Fin (Fill p α ha h₀ e).length)
  | forward (j : ForwardTick I)
  | privateProgram (j : FactoryPrivateGateCoverage.FactoryTick p α h₀ d)
  | coupling (j : CouplingTick (I := I) p)
  | inverse (j : Fin (coordinates I).length)
  | selection (j : SelectionTick (I := I) p)

variable {α : I → ZMod p} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0} {d : ℕ} {e : Fin d ↪ I}

noncomputable def Tick.occurrence (t : Tick p α ha h₀ e) :
    Occurrence p (nativeSchedule p α ha h₀ e) := by
  cases t with
  | seed b j => exact FactoryResourceCoverage.occurrence p α ha h₀ e b (.seed j)
  | fill b j => exact FactoryResourceCoverage.occurrence p α ha h₀ e b (.fill j)
  | forward j => exact FactoryHeadCouplingCoverage.forwardOccurrence p α ha h₀ e j
  | privateProgram j => exact FactoryPrivateGateCoverage.occurrence p α ha h₀ e j
  | coupling j => exact FactoryHeadCouplingCoverage.couplingOccurrence p α ha h₀ e j
  | inverse j => exact FactoryWireCoverage.inverseOccurrence p α ha h₀ e j
  | selection j => exact FactorySelectionCoverage.selectionOccurrence p α ha h₀ e j

private abbrev OnPorts {A : Type} [Fintype A] [DecidableEq A]
    (g : AddressedFaultSupport.Gate (fun _ : A => Dit)) :=
  {K : Matrix (A → Dit) (A → Dit) ℂ //
    K ∈ ManyBody.supportedOperators (fun _ : A => Dit) g.ports}

/-- The basis at the faulty forward gate, before embedding in its cell. -/
def HeadInput : HeadGate → Type
  | .sum12 | .sum34 => Dit × Dit
  | .firstFourier | .thirdFourier => Dit

/-- Turn the chosen gate matrix into its four-dit fault descriptor. -/
def headFault : (g : HeadGate) → Matrix (HeadInput p g) (HeadInput p g) ℂ → HeadGateFault p
  | .sum12, K => .sum12 K
  | .sum34, K => .sum34 K
  | .firstFourier, K => .firstFourier K
  | .thirdFourier, K => .thirdFourier K

/-- Support is attached to the exact active gate, including both
outputs of a copy SUM and the three ports of a weighted cell. -/
noncomputable def GateReplacement (t : Tick p α ha h₀ e) : Type := by
  cases t with
  | seed _ _ | inverse _ => exact Matrix Dit Dit ℂ
  | fill _ j =>
    let g := (Fill p α ha h₀ e)[j.val]
    exact Matrix (Ports p g.ports) (Ports p g.ports) ℂ
  | forward j =>
    let g := (FactoryForwardClock.schedule I)[j.val].2
    exact Matrix (HeadInput p g) (HeadInput p g) ℂ
  | privateProgram j =>
    rcases j with (j | j) | (j | j)
    · exact OnPorts p (FactoryInitialization.copyGate p (PrivateRejectionFlags.visits I)[j.val])
    · exact OnPorts p (j.activeGate p _).addressed
    · exact OnPorts p (FactoryInitialization.copyGate p (PairedReplacement.visits I)[j.val])
    · exact OnPorts p (j.activeGate p _ _).addressed
  | coupling j => exact OnPorts p ((j.activeGate _).addressed p)
  | selection j => exact OnPorts p (FactorySelectionCoverage.gates p)[j.val]

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
theorem index_split {A : Type} (xs : List A) (j : Fin xs.length) :
    xs = xs.take j.val ++ xs[j.val] :: xs.drop (j.val + 1) := by
  have h := List.take_append_drop (j.val + 1) xs
  rw [List.take_succ_eq_append_getElem j.isLt, List.append_assoc] at h
  exact h.symm

/-- Physical seed position in the serial allocation order. -/
noncomputable def seedIndex (j : Fin (seedSites e).length) : Fin d :=
  let js := (Finset.univ : Finset (Fin d)).toList
  js[j.val]'(by simpa only [js, seedSites, List.length_map] using j.isLt)

/-- The canonical circuit label of the active tick. In the seed
phase the replacement's coefficient index selects the same wire as
the serialized seed traversal. -/
noncomputable def Tick.step : Tick p α ha h₀ e → Step I p
  | .seed b j => .seedFourier (coordinates (Fin 5))[b.val] (e (seedIndex j))
  | .fill b j => .fill (coordinates (Fin 5))[b.val] (Fill p α ha h₀ e)[j.val]
  | .forward j => let q := (FactoryForwardClock.schedule I)[j.val]; .head q.2 q.1
  | .privateProgram j => j.label p
  | .coupling j => .coupling (j.activeLane _) (j.activeGate _)
  | .inverse j => .inverseFourier (coordinates I)[j.val]
  | .selection j => .swap (FactorySelectionCoverage.gates p)[j.val]

theorem Tick.operation_occurrence (t : Tick p α ha h₀ e) :
    operation p (t.occurrence p) = t.step p := by
  cases t with
  | seed b j =>
    rw [Tick.occurrence, FactoryResourceCoverage.seed_operation, Tick.step]
    simp only [seedSites, seedIndex, List.getElem_map]
  | fill b j => exact FactoryResourceCoverage.fill_operation p α ha h₀ e b j
  | forward j => exact FactoryHeadCouplingCoverage.forward_operation p α ha h₀ e j
  | privateProgram j => exact FactoryPrivateGateCoverage.operation_occurrence p α ha h₀ e j
  | coupling j => exact FactoryHeadCouplingCoverage.coupling_operation p α ha h₀ e j
  | inverse j => exact FactoryWireCoverage.inverseOccurrence_operation p α ha h₀ e j
  | selection j => exact FactorySelectionCoverage.selection_operation p α ha h₀ e j

/-- Attach a replacement to the named block of the physical resource schedule. -/
noncomputable def inResource (_b : BlockTick) (l : NativePreparationLocation p α ha h₀ e)
    (_K : Matrix (l.Local p) (l.Local p) ℂ) : LocatedFault p α ha h₀ e :=
  match FactoryInitialization.blockResource (coordinates (Fin 5))[_b.val] with
  | .inl x => .sourcePreparation x l _K
  | .inr x => .probePreparation x l _K

/-- Place the supplied arbitrary local matrix at this exact addressed
cut. The same schedule index supplies the prefix, active gate and
suffix even when an equal gate label occurs elsewhere. -/
noncomputable def Tick.fault : (t : Tick p α ha h₀ e) → GateReplacement p t →
    LocatedFault p α ha h₀ e
  | .seed b j, K => inResource p b (.seed (seedIndex j)) K
  | .fill b j, K =>
    let gs := Fill p α ha h₀ e
    inResource p b (.fill (gs.take j.val) (gs.drop (j.val + 1)) gs[j.val] (index_split gs j)) K
  | .forward j, K =>
    let g := (FactoryForwardClock.schedule I)[j.val]
    .initialGate g.1 (headFault p g.2 K)
  | .privateProgram (.inl (.copy j)), K =>
    let vs := PrivateRejectionFlags.visits I
    .preliminaryCopy ⟨vs.take j.val, vs[j.val], vs.drop (j.val + 1),
      index_split vs j, K.val, K.property⟩
  | .privateProgram (.inl (.compiler j)), K =>
    let gs := PrivateRejectionFlags.laneSchedule p (zeroLabelCode α h₀ d : Set W)
    .preliminaryPredicate (j.activeLane p _) ⟨gs.take j.gate.val, j.activeGate p _,
      gs.drop (j.gate.val + 1), index_split gs j.gate, K.val, K.property⟩
  | .privateProgram (.inr (.copy j)), K =>
    let vs := PairedReplacement.visits I
    .finalCopy ⟨vs.take j.val, vs[j.val], vs.drop (j.val + 1),
      index_split vs j, K.val, K.property⟩
  | .privateProgram (.inr (.compiler j)), K =>
    let gs := PairedReplacement.laneSchedule p (zeroLabelCode α h₀ d : Set W)
      (reedSolomon α (2 * d + 1) : Set W)
    .finalTail (.predicate (j.activeLane p _ _) ⟨gs.take j.gate.val, j.activeGate p _ _,
      gs.drop (j.gate.val + 1), index_split gs j.gate, K.val, K.property⟩)
  | .coupling j, K =>
    let gs := ElementaryCoupling.cellSteps p
    .lateGate (.couplingGate (j.activeLane _) ⟨gs.take j.gate.val, j.activeGate _,
      gs.drop (j.gate.val + 1), index_split gs j.gate, K.val, K.property⟩)
  | .inverse j, K => .lateGate (.inverseRotation (coordinates I)[j.val] K)
  | .selection j, K =>
    let gs := FactorySelectionCoverage.gates (I := I) p
    .finalTail (.swap ⟨gs.take j.val, gs[j.val], gs.drop (j.val + 1),
      index_split gs j, K.val, K.property⟩)

end FTQCLean.AharonovBenOr.FactoryGateIndex
