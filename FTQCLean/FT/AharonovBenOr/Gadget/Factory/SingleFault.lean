/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FinalCopyFault
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SourcePreparation
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.HeadFault
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.LateGateFault

/-!
# Located single-fault branches of the verified-zero factory

The index records the available physical interfaces, including the elementary
weighted coupling and the inverse weighted rotation. Preparation, idle, and
readout locations outside the indexed schedules still require contracts.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes (Word)
open RepeatedExtraction (Basis Site extractionGate)
open FinalFactoryFault (CopyCut Fault nativeCopyBranch nativeCopyBranch_mulVec)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

/-- A local operator together with its cut in the actual preliminary copy schedule. -/
structure PreliminaryCopyCut where
  before : List (I × I)
  visit : I × I
  after : List (I × I)
  cut : PrivateRejectionFlags.visits I = before ++ visit :: after
  replacement : Matrix (Basis I I p) (Basis I I p) ℂ
  support : replacement ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p)
    (FeedbackGate.addressed (extractionGate (p := p) visit)).ports

/-- Indexed physical cases with proved branch contracts. The final tail
entry contains both final predicate arithmetic and elementary swaps. -/
inductive LocatedFault (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) where
  | probePreparation (block : ProbeResource) (loc : NativePreparationLocation p α ha h₀ e)
      (K : Matrix (loc.Local p) (loc.Local p) ℂ)
  | sourcePreparation (block : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
      (K : Matrix (loc.Local p) (loc.Local p) ℂ)
  | initialGate (i : I) (fault : HeadGateFault p)
  | preliminaryCopy (loc : PreliminaryCopyCut (I := I) p)
  | preliminaryPredicate (i : I) (loc : PredicateLocation p (zeroLabelCode α h₀ d : Set (Word I p)))
  | weightedCell (i : I) (K : FlaggedCoupling.CellMatrix p i)
  | lateGate (fault : LateGateFault I p)
  | finalCopy (loc : CopyCut (I := I) p)
  | finalTail (loc : Fault p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p)))

/-- The unnormalized branch with the declared replacement. Each entry
uses the corresponding physical circuit and keeps all live registers. -/
noncomputable def LocatedFault.branch [Nonempty I]
    {α : Word I p} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin d ↪ I} (loc : LocatedFault p α ha h₀ e) (f : Word I p) :
    Matrix (TailOutput R I p) R ℂ :=
  match loc with
  | .probePreparation block whereAt K => preparationFaultBranch p R α ha h₀ e whereAt block f K
  | .sourcePreparation block whereAt K => nativeSourceBranch p R α ha h₀ e block whereAt K f
  | .initialGate i fault => factoryWithHeadFault p α ha h₀ e i fault f
  | .preliminaryCopy cut => factoryWithCopyFault p α ha h₀ e cut.before cut.after cut.replacement f
  | .preliminaryPredicate i whereAt => factoryWithPredicateLocation p α ha h₀ e i whereAt f
  | .weightedCell i K => factoryWithCouplingCell p α ha h₀ e i K f
  | .lateGate fault => factoryWithLateGateFault p α ha h₀ e fault f
  | .finalCopy cut => nativeCopyBranch p α ha h₀ e cut f
  | .finalTail whereAt => FinalFactoryFault.factoryBranch p α ha h₀ e whereAt f

/-- The two actual copy schedules share the same final report contract. -/
theorem copyLocations_reject_zero [Nonempty I]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : PreliminaryCopyCut (I := I) p ⊕ CopyCut (I := I) p) (f : Word I p) (hf : f ≠ 0)
    (ψ : R → ℂ) :
    let indexed : LocatedFault p α ha h₀ e :=
      loc.elim LocatedFault.preliminaryCopy LocatedFault.finalCopy
    indexed.branch p f *ᵥ ψ = 0 := by
  cases loc with
  | inl cut =>
    change factoryWithCopyFault p α ha h₀ e cut.before cut.after cut.replacement f *ᵥ ψ = 0
    rw [factoryWithCopyFault_mulVec p α ha h₀ e hm cut.before cut.after cut.visit.1 cut.visit.2
      cut.cut cut.replacement cut.support, ite_eq_right hf]
  | inr cut =>
    change nativeCopyBranch p α ha h₀ e cut f *ᵥ ψ = 0
    rw [nativeCopyBranch_mulVec p α ha h₀ e hm, ite_eq_right hf]

end FTQCLean.AharonovBenOr.PreparedFactory
