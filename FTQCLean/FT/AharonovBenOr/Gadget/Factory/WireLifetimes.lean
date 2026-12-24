/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FourierFaults
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FinalFaults
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SourcePreparation
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.HeadFault

/-!
# Wire lifetimes and located single faults

The chronological locations of the factory, the lifetime of every wire, and faults in the coupling
and inverse rotation gates.
-/

section

open Matrix

namespace FTQCLean.AharonovBenOr.PreparedFactory

/-!
## Elementary coupling and inverse rotation faults in the physical factory

The inverse replacement changes just one first-block dit. The expanded
coupling replaces one named gate at its real ports. Both propagate to
one-site first-block operators on fixed live records and pass the
physical paired test. The coupling replacement may corrupt its own
preliminary flag, which is retained in the record.
-/

section

open FactoryProbes (Word probeProfile)
open RecoveryFaultLocations (fourierReplacement fourierReplacement_post fourierLayer_inverse)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local notation "W" => Word I p
local notation "Dit" => ZMod p

local instance lateGateDecEqWord : DecidableEq W := inferInstance
local instance lateGateDecEqReference : DecidableEq (TailReference R I p) := inferInstance
local instance lateGateDecEqProbe : DecidableEq (PairedReplacement.Probe I p) := inferInstance

local instance lateGateDecEqLive :
    DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance

local instance lateGateDecEqBank : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance lateGateDecEqTailInput : DecidableEq (TailInput R I p) := inferInstance
local instance lateGateDecEqTailOutput : DecidableEq (TailOutput R I p) := inferInstance
local instance lateGateFiniteReference : Fintype (TailReference R I p) := inferInstance

local instance lateGateFiniteLive :
    Fintype (PairedReplacement.Live (TailReference R I p) I p) := inferInstance

local instance lateGateFiniteInput : Fintype (TailInput R I p) := inferInstance

/-- Replace one actual inverse Fourier in the final first-word rotation. -/
noncomputable def inverseWithGate (weights : I → Ditˣ) (j : I) (F : Matrix Dit Dit ℂ) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  firstBlockOp p (fourierReplacement .inverse weights j F)

private theorem inverseWithGate_factor (weights : I → Ditˣ) (j : I) (F : Matrix Dit Dit ℂ) :
    inverseWithGate (R := R) p weights j F =
      firstBlockOp p (ManyBody.placeAt j (F * weightedFourier p (weights j))) *
        undoFirst p weights := by
  rw [inverseWithGate, fourierReplacement_post, fourierLayer_inverse, firstBlockOp_mul]
  change firstBlockOp p (ManyBody.placeAt j (F * ((weightedFourier p (weights j))ᴴ)ᴴ)) *
    undoFirst p weights = _
  rw [Matrix.conjTranspose_conjTranspose]

/-- The native layered head and weighted interaction, followed by the
actual inverse rotation with its charged gate replaced. -/
noncomputable def inverseGateBeforeTail (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : I) (F : Matrix Dit Dit ℂ) :
    Matrix (WithPreBank R I p) R ℂ :=
  inverseWithGate p (polynomialFourierWeights p α ha h₀) j F *
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (zeroLabelCode α h₀ d) 1 *
      nativeHead p R α ha h₀ e 0)

/-- The inverse fault is an exact first-block output residual applied
without changing any probe, flag, spare or reference coordinate. -/
theorem inverseGateBeforeTail_factor (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : I) (F : Matrix Dit Dit ℂ) :
    inverseGateBeforeTail (R := R) p α ha h₀ e j F =
      firstBlockOp p (ManyBody.placeAt j
        (F * weightedFourier p (polynomialFourierWeights p α ha h₀ j))) *
      nativeBeforeTail p R α ha h₀ e 0 := by
  rw [inverseGateBeforeTail, inverseWithGate_factor, nativeBeforeTail, beforeTail, nativeHead,
    Matrix.mul_assoc]

/-- Fault the declared elementary gate in the full coordinate schedule,
with every other elementary coupling location present and ideal. -/
noncomputable def nativeControlWithElementary (j : I) (fault : ElementaryCoupling.CellFault p) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  couplingOp p (ElementaryCoupling.operatorsWithFault p j fault Finset.univ.toList).reverse.prod

omit [Fintype R] in
/-- Regrouping the *faulted* physical elementary list recovers the exact
whole-cell input to the existing live-reference factory analysis. -/
theorem nativeControlWithElementary_eq (j : I) (fault : ElementaryCoupling.CellFault p) :
    nativeControlWithElementary (R := R) p j fault =
      nativeControlWithCell p 1 j (fault.cellMatrix p j) := by
  rw [nativeControlWithElementary, ElementaryCoupling.fault_schedule_eq p _
    (Finset.nodup_toList _) (fun i => Finset.mem_toList.mpr (Finset.mem_univ i)),
    nativeControlWithCell]
  rfl

/-- Use the physical expanded coupling under the actual preliminary
flag preparation and ideal inverse rotation. -/
noncomputable def elementaryGateBeforeTail (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : I) (fault : ElementaryCoupling.CellFault p) :
    Matrix (WithPreBank R I p) R ℂ :=
  undoFirst p (polynomialFourierWeights p α ha h₀) *
    (nativeControlWithElementary p j fault *
      (PrivateRejectionFlags.prepare p
        (PrivateRejectionFlags.LiveData (Spectators R I p) I p) (zeroLabelCode α h₀ d) *
        nativeHead p R α ha h₀ e 0))

theorem elementaryGateBeforeTail_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : I) (fault : ElementaryCoupling.CellFault p) :
    elementaryGateBeforeTail (R := R) p α ha h₀ e j fault =
      couplingCellBeforeTail p α ha h₀ e j (fault.cellMatrix p j) := by
  rw [elementaryGateBeforeTail, nativeControlWithElementary_eq, couplingCellBeforeTail]

/-- A single physical fault after the preliminary verifier and before
compiling the final paired predicate. -/
inductive LateGateFault (I : Type) (p : ℕ) [Fact p.Prime] where
  | inverseRotation (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ)
  | couplingGate (i : I) (fault : ElementaryCoupling.CellFault p)

/-- Coordinate of the charged physical gate. -/
def LateGateFault.coordinate : LateGateFault I p → I
  | .inverseRotation i _ | .couplingGate i _ => i

/-- The actual circuit into the paired compiler for either fault kind. -/
noncomputable def lateGateBeforeTail (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) : LateGateFault I p → Matrix (WithPreBank R I p) R ℂ
  | .inverseRotation i F => inverseGateBeforeTail p α ha h₀ e i F
  | .couplingGate i fault => elementaryGateBeforeTail p α ha h₀ e i fault

/-- In a fixed probe/work record an inverse replacement acts at its
charged site, and a nonzero slice has the clean preliminary flags
and the original passing pair of probe words. -/
theorem inverseGate_beforeTail_of_lt (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (j : I) (F : Matrix Dit Dit ℂ) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ E : Matrix W W ℂ, E.IsSupportedOn {j} ∧
      firstSlice p (inverseGateBeforeTail p α ha h₀ e j F *ᵥ ψ) s y w bank =
        E *ᵥ syndromeTarget C ∧
      (E ≠ 0 → PrivateRejectionFlags.flags p bank = 0 ∧
        PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
          (PairedReplacement.packProbe p s.1.2 y) = 0) := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let E := ManyBody.placeAt (X := fun _ : I => Dit) j
    (F * weightedFourier p (polynomialFourierWeights p α ha h₀ j))
  let g := ψ s.1.1 * S s.1.2 * T y * probeProfile p C 0 w bank * S s.2
  have hE : E.IsSupportedOn {j} := by
    change ManyBody.IsSupportedOn E {j}
    exact (ManyBody.mem_supportedOperators_iff (X := fun _ : I => Dit)).mp
      (ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) j _)
  have hclean : firstSlice p (nativeBeforeTail p R α ha h₀ e 0 *ᵥ ψ) s y w bank = g • S := by
    rw [nativeBeforeTail_mulVec_of_lt p α ha h₀ e hd]
    funext x
    change complementaryTailKet p α h₀ d 0 ψ (tailLayout p ((((s, x), y), w), bank)) = _
    rw [complementaryTailKet, Function.comp_apply, Equiv.symm_apply_apply]
    change ψ s.1.1 * S x * S s.1.2 * T y * probeProfile p C 0 w bank * S s.2 = g * S x
    dsimp only [g]
    ac_rfl
  refine ⟨g • E, hE.smul g, ?_, ?_⟩
  · rw [inverseGateBeforeTail_factor, ← Matrix.mulVec_mulVec, firstBlockOp_slice, hclean,
      Matrix.mulVec_smul, Matrix.smul_mulVec]
  · intro hn
    have hg : g ≠ 0 := fun hz => hn (by rw [hz, zero_smul])
    have hb : s.1.2 ∈ C := by
      by_contra h
      exact hg (by simp [g, show S s.1.2 = 0 from ite_eq_right h])
    have hy : y ∈ D := by
      by_contra h
      exact hg (by simp [g, show T y = 0 from ite_eq_right h])
    have hp : probeProfile p C 0 w bank ≠ 0 := fun hz => hg (by simp [g, hz])
    have hz := PrivateRejectionFlags.reject_of_near p (C : Set W) 0 0 C.zero_mem (by simp)
    refine ⟨?_, (PairedReplacement.reject_pack p _ _ _ _).mpr
      ⟨PairedProbe.zip s.1.2 y, ⟨hb, hy⟩, by simp⟩⟩
    rw [FactoryProbes.profile_flags p C 0 w bank hp, hz]
    rfl

theorem inverseGate_beforeTail (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (F : Matrix Dit Dit ℂ) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ E : Matrix W W ℂ, E.IsSupportedOn {j} ∧
      firstSlice p (inverseGateBeforeTail p α ha h₀ e j F *ᵥ ψ) s y w bank =
        E *ᵥ syndromeTarget C ∧
      (E ≠ 0 → PrivateRejectionFlags.flags p bank = 0 ∧
        PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
          (PairedReplacement.packProbe p s.1.2 y) = 0) := by
  have h := inverseGate_beforeTail_of_lt p α ha h₀ e (by omega) j F ψ s y w bank
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

/-- The common pre-tail contract holds for the actual elementary
replacement and, separately, for the actual inverse-gate replacement. -/
theorem lateGate_beforeTail_of_lt (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (fault : LateGateFault I p) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ E : Matrix W W ℂ, E.IsSupportedOn {fault.coordinate p} ∧
      firstSlice p (lateGateBeforeTail p α ha h₀ e fault *ᵥ ψ) s y w bank =
        E *ᵥ syndromeTarget C ∧
      (E ≠ 0 → (∀ i ≠ fault.coordinate p, PrivateRejectionFlags.flags p bank i = 0) ∧
        PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
          (PairedReplacement.packProbe p s.1.2 y) = 0) := by
  cases fault with
  | inverseRotation j F =>
    obtain ⟨E, hE, hslice, hrecord⟩ := inverseGate_beforeTail_of_lt p α ha h₀ e hd j F ψ s y w bank
    refine ⟨E, hE, hslice, fun hn => ?_⟩
    obtain ⟨hflags, hpair⟩ := hrecord hn
    exact ⟨fun i _ => congrFun hflags i, hpair⟩
  | couplingGate j fault =>
    change ∃ E : Matrix W W ℂ, E.IsSupportedOn {j} ∧
      firstSlice p (elementaryGateBeforeTail p α ha h₀ e j fault *ᵥ ψ) s y w bank = _ ∧ _
    rw [elementaryGateBeforeTail_eq]
    exact couplingCell_beforeTail_of_lt p α ha h₀ e hd j (fault.cellMatrix p j) ψ s y w bank

theorem lateGate_beforeTail (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (fault : LateGateFault I p) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ E : Matrix W W ℂ, E.IsSupportedOn {fault.coordinate p} ∧
      firstSlice p (lateGateBeforeTail p α ha h₀ e fault *ᵥ ψ) s y w bank =
        E *ᵥ syndromeTarget C ∧
      (E ≠ 0 → (∀ i ≠ fault.coordinate p, PrivateRejectionFlags.flags p bank i = 0) ∧
        PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
          (PairedReplacement.packProbe p s.1.2 y) = 0) := by
  have h := lateGate_beforeTail_of_lt p α ha h₀ e (by omega) fault ψ s y w bank
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

/-- Actual final flag projection and elementary replacement after one
located late gate fault. -/
noncomputable def factoryWithLateGateFault (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (fault : LateGateFault I p) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (lateGateBeforeTail p α ha h₀ e fault)

/-- Both faults leave only the physical all-accept report. Its exact
unnormalized branch keeps block one with all live records. -/
theorem factoryWithLateGateFault_mulVec (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (fault : LateGateFault I p) (ψ : R → ℂ) (f : W) :
    let C : Set W := zeroLabelCode α h₀ d
    let D : Set W := reedSolomon α (2 * d + 1)
    let φ := (lateGateBeforeTail p α ha h₀ e fault *ᵥ ψ) ∘ (tailLayout p).symm
    factoryWithLateGateFault p α ha h₀ e fault f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion (keepEmbedding p C D) *ᵥ φ else 0 := by
  let : Nonempty I := ⟨fault.coordinate p⟩
  let M := lateGateBeforeTail p α ha h₀ e fault (R := R)
  let φ := (M *ᵥ ψ) ∘ (tailLayout p).symm
  have hφ : M *ᵥ ψ = φ ∘ tailLayout p := by simp [φ, Function.comp_assoc]
  rw [factoryWithLateGateFault]
  apply afterTail_supported_accept p α h₀ d M ψ φ hφ _ f
  intro z hz
  obtain ⟨⟨⟨⟨⟨s, x⟩, y⟩, w⟩, bank⟩, rfl⟩ := (tailLayout p).surjective z
  change ((M *ᵥ ψ) ∘ (tailLayout p).symm) (tailLayout p ((((s, x), y), w), bank)) ≠ 0 at hz
  rw [Function.comp_apply, Equiv.symm_apply_apply] at hz
  obtain ⟨E, _, hs, hrecord⟩ := lateGate_beforeTail p α ha h₀ e hm fault ψ s y w bank
  have hE : E ≠ 0 := by
    intro hzero
    have hrow := congrFun hs x
    rw [hzero, Matrix.zero_mulVec] at hrow
    exact hz hrow
  exact (hrecord hE).2

/-- In an accepting physical record, the retained zero-label state has
an operator supported on the one charged coordinate. -/
theorem factoryWithLateGateFault_accepted (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (fault : LateGateFault I p) (ψ : R → ℂ) (s : Spectators R I p) (y w : W) (bank : PreBank I p)
    (haccept : PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) (PairedReplacement.packProbe p s.1.2 y) = 0) :
    let C := zeroLabelCode α h₀ d
    let D := reedSolomon α (2 * d + 1)
    ∃ E : Matrix W W ℂ, E.IsSupportedOn {fault.coordinate p} ∧
      (fun x => (factoryWithLateGateFault p α ha h₀ e fault 0 *ᵥ ψ)
        (keepEmbedding p (C : Set W) (D : Set W) (tailLayout p ((((s, x), y), w), bank)))) =
          E *ᵥ syndromeTarget C.toAddSubgroup := by
  let : Nonempty I := ⟨fault.coordinate p⟩
  obtain ⟨E, hE, hs, _⟩ := lateGate_beforeTail p α ha h₀ e hm fault ψ s y w bank
  refine ⟨E, hE, ?_⟩
  unfold factoryWithLateGateFault
  rw [afterTail_keptSlice p α h₀ d _ ψ s y w bank haccept, hs]

end

/-!
## Located single-fault branches of the verified-zero factory

The index records the available physical interfaces, including the elementary
weighted coupling and the inverse weighted rotation. Preparation, idle, and
readout locations outside the indexed schedules still require contracts.
-/

section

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

end

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Chronological locations in the polynomial verified-zero factory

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

/-- The chronological segments of the native factory. Each list
retains its individual positions, including repeated gate labels. -/
structure NativeSegments (I : Type) [Fintype I] [DecidableEq I] where
  resources : List (Step I p)
  forward : List (Step I p)
  preCopyAlloc : List (Step I p)
  preCopy : List (Step I p)
  preWorkAlloc : List (Step I p)
  preArithmetic : List (Step I p)
  coupling : List (Step I p)
  inverse : List (Step I p)
  finalCopyAlloc : List (Step I p)
  finalCopy : List (Step I p)
  finalWorkAlloc : List (Step I p)
  finalArithmetic : List (Step I p)
  scratch : List (Step I p)
  swap : List (Step I p)
  delay : List (Step I p)
  read : List (Step I p)

/-- Assemble the native lists in their original order. -/
def NativeSegments.steps (s : NativeSegments p I) : List (Step I p) :=
  s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++ s.preArithmetic ++
    s.coupling ++ s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++
    s.finalArithmetic ++ s.scratch ++ s.swap ++ s.delay ++ s.read

/-- Compile the actual five-resource schedule, including both
allocations of each private bank and the terminal measurement order. -/
noncomputable def nativeSegments (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : NativeSegments p I := by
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
  exact {
    resources := blocks.flatMap (fun b => ix.map (fun i =>
      if i ∈ Set.range e then .initializeSeed b i else .initializeResource b i) ++
      seeds.map (fun j => .seedFourier b (e j)) ++
      (ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)).map (.fill b))
    forward := [HeadGate.sum12, .sum34, .firstFourier, .thirdFourier].flatMap
      (fun g => ix.map (.head g))
    preCopyAlloc := pre.map (fun v => .initializePreCopy v.1 v.2)
    preCopy := pre.map (fun v => .preliminaryCopy v.1 v.2)
    preWorkAlloc := ix.flatMap (fun i =>
      (preWork.filter (fun s => !isCopySite s)).map (.initializePreWorkspace i))
    preArithmetic := ix.flatMap
      (fun i => (PrivateRejectionFlags.laneSchedule p C).map (.prePredicate i))
    coupling := ix.flatMap (fun i => (ElementaryCoupling.cellSteps p).map (.coupling i))
    inverse := ix.map .inverseFourier
    finalCopyAlloc := fin.map (fun v => .initializeFinalCopy v.1 v.2)
    finalCopy := fin.map (fun v => .finalCopy v.1 v.2)
    finalWorkAlloc := ix.flatMap (fun i =>
      (finWork.filter (fun s => !isCopySite s)).map (.initializeFinalWorkspace i))
    finalArithmetic := ix.flatMap
      (fun i => (PairedReplacement.laneSchedule p C D).map (.finalPredicate i))
    scratch := ix.map .initializeSwapScratch
    swap := (ElementarySwap.addressedSteps p ix).map .swap
    delay := ix.map (Step.selectedIdle (p := p))
    read := ix.map (Step.flagReadout (p := p))
  }

noncomputable def nativeSchedule (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : List (Step I p) :=
  (nativeSegments p α ha h₀ e).steps p

/-- Hold then read. The selected data idles begin after replacement
and every report read comes after that declared delay. -/
theorem nativeSchedule_suffix (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    ∃ earlier, nativeSchedule p α ha h₀ e = earlier ++
      (coordinates I).map Step.selectedIdle ++ (coordinates I).map Step.flagReadout := by
  unfold nativeSchedule NativeSegments.steps nativeSegments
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

/-!
## Physical wire lifetimes on the native factory schedule

An occurrence is a position in the actual native list. Wire names are
physical: swaps change values but do not rename their data ports. The
live sets come from initialization and measurement in the prefix.
-/

namespace FTQCLean.AharonovBenOr.FactoryWireClock

open PreparedFactory.Schedule (Step)

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

/-- The complete finite set of addressable quantum wires. The external
reference is carried by the branch maps and has no clocked fault port. -/
inductive Wire (I : Type) [Fintype I] where
  | word (block : Fin 5) (i : I)
  | preliminary (lane : I) (site : PrivateRejectionFlags.CompilerSite I p)
  | paired (lane : I) (site : PairedReplacement.LaneSite I p)
  | scratch (i : I)
  deriving DecidableEq, Fintype

/-- The paired flag occupies its own site in each compiled lane. -/
def pairedFlag (i : I) : Wire p I := .paired i (PrivateRejectionFlags.flagSite p)

/-- The original probe inputs to the final private copy circuit. -/
def pairedSource (s : Bool × I) : Wire p I :=
  .word (if s.1 then 2 else 1) s.2

/-- A fresh physical wire allocated by the operation. The raw copy
target and its later compiler raw address are the same wire. -/
def birth : Step I p → Option (Wire p I)
  | .initializeResource b i | .initializeSeed b i => some (.word b i)
  | .initializePreCopy j i => some (.preliminary j (.raw (some i)))
  | .initializePreWorkspace j s => some (.preliminary j s)
  | .initializeFinalCopy j i => some (.paired j (.raw (some i)))
  | .initializeFinalWorkspace j s => some (.paired j s)
  | .initializeSwapScratch i => some (.scratch i)
  | _ => none

/-- A measured flag leaves the quantum live set. The report remains in
the classical output and does not acquire further quantum wait slots. -/
def retirement : Step I p → Option (Wire p I)
  | .flagReadout i => some (pairedFlag p i)
  | _ => none

def couplingPort (i : I) : FlaggedCoupling.Port → Wire p I
  | .data => .word 0 i
  | .target => .word 2 i
  | .reject => .preliminary i (PrivateRejectionFlags.flagSite p)

def selectionPort : ElementarySwap.Site I → Wire p I
  | (i, some .data) => .word 0 i
  | (i, some .target) => .word 4 i
  | (i, some .reject) => pairedFlag p i
  | (i, none) => .scratch i

/-- Native addresses from the gate itself, including both copy ports
and the separate flag and scratch wires. -/
noncomputable def ports : Step I p → Finset (Wire p I)
  | .initializeResource b i | .initializeSeed b i | .seedFourier b i => {.word b i}
  | .fill b g => g.addressed.ports.image (.word b)
  | .head .sum12 i => {.word 0 i, .word 1 i}
  | .head .sum34 i => {.word 2 i, .word 3 i}
  | .head .firstFourier i | .inverseFourier i | .selectedIdle i => {.word 0 i}
  | .head .thirdFourier i => {.word 2 i}
  | .initializePreCopy j i => {.preliminary j (.raw (some i))}
  | .preliminaryCopy j i => {.word 3 i, .preliminary j (.raw (some i))}
  | .initializePreWorkspace j s => {.preliminary j s}
  | .prePredicate j g => g.addressed.ports.image (.preliminary j)
  | .coupling j g => (g.addressed p).ports.image (couplingPort p j)
  | .initializeFinalCopy j i => {.paired j (.raw (some i))}
  | .finalCopy j i => {pairedSource p i, .paired j (.raw (some i))}
  | .initializeFinalWorkspace j s => {.paired j s}
  | .finalPredicate j g => g.addressed.ports.image (.paired j)
  | .initializeSwapScratch i => {.scratch i}
  | .swap g => g.ports.image (selectionPort p)
  | .flagReadout i => {pairedFlag p i}

/-- Phase labels are separate from coverage decisions. -/
inductive Phase where
  | preparation | forward | preliminaryAllocation | preliminaryCopy | preliminaryArithmetic
  | coupling | inverse | pairedAllocation | pairedCopy | pairedArithmetic | scratchAllocation
  | selection | selectedDelay | readout
  deriving DecidableEq

def phase : Step I p → Phase
  | .initializeResource .. | .initializeSeed .. | .seedFourier .. | .fill .. => .preparation
  | .head .. => .forward
  | .initializePreCopy .. | .initializePreWorkspace .. => .preliminaryAllocation
  | .preliminaryCopy .. => .preliminaryCopy
  | .prePredicate .. => .preliminaryArithmetic
  | .coupling .. => .coupling
  | .inverseFourier .. => .inverse
  | .initializeFinalCopy .. | .initializeFinalWorkspace .. => .pairedAllocation
  | .finalCopy .. => .pairedCopy
  | .finalPredicate .. => .pairedArithmetic
  | .initializeSwapScratch .. => .scratchAllocation
  | .swap .. => .selection
  | .selectedIdle .. => .selectedDelay
  | .flagReadout .. => .readout

def allocated (xs : List (Step I p)) : Finset (Wire p I) := (xs.filterMap (birth p)).toFinset

def retired (xs : List (Step I p)) : Finset (Wire p I) := (xs.filterMap (retirement p)).toFinset

def live (xs : List (Step I p)) : Finset (Wire p I) := allocated p xs \ retired p xs

theorem mem_allocated {xs : List (Step I p)} {w : Wire p I} :
    w ∈ allocated p xs ↔ ∃ g ∈ xs, birth p g = some w := by
  simp [allocated, List.mem_filterMap]

theorem mem_retired {xs : List (Step I p)} {w : Wire p I} :
    w ∈ retired p xs ↔ ∃ g ∈ xs, retirement p g = some w := by
  simp [retired, List.mem_filterMap]

theorem allocated_append (xs ys : List (Step I p)) :
    allocated p (xs ++ ys) = allocated p xs ∪ allocated p ys := by
  simp [allocated, List.filterMap_append, List.toFinset_append]

theorem retired_append (xs ys : List (Step I p)) :
    retired p (xs ++ ys) = retired p xs ∪ retired p ys := by
  simp [retired, List.filterMap_append, List.toFinset_append]

theorem live_snoc (xs : List (Step I p)) (g : Step I p) :
    live p (xs ++ [g]) = (allocated p xs ∪ (birth p g).toFinset) \
      (retired p xs ∪ (retirement p g).toFinset) := by
  rw [live, allocated_append, retired_append]
  cases hb : birth p g <;> cases hr : retirement p g <;> simp [allocated, retired, hb, hr]

theorem no_retirement_of_mem {xs : List (Step I p)} {w : Wire p I}
    (hw : ∀ i, w ≠ pairedFlag p i) : w ∉ retired p xs := by
  rintro h
  obtain ⟨g, _, hg⟩ := (mem_retired p).mp h
  cases g <;> simp only [retirement, reduceCtorEq, Option.some.injEq] at hg
  exact hw _ hg.symm

/-- A schedule index includes duplicate gate labels at distinct times. -/
abbrev Occurrence (xs : List (Step I p)) := Fin xs.length

def operation {xs : List (Step I p)} (t : Occurrence p xs) : Step I p := xs[t.val]

def before {xs : List (Step I p)} (t : Occurrence p xs) : List (Step I p) := xs.take t.val

def through {xs : List (Step I p)} (t : Occurrence p xs) : List (Step I p) := xs.take (t.val + 1)

theorem through_eq {xs : List (Step I p)} (t : Occurrence p xs) :
    through p t = before p t ++ [operation p t] :=
  List.take_succ_eq_append_getElem t.isLt

/-- A quantum wait is scheduled after the active operation on a site
still live and outside that operation's ports. -/
def IsWait {xs : List (Step I p)} (t : Occurrence p xs) (w : Wire p I) : Prop :=
  w ∈ live p (through p t) ∧ w ∉ ports p (operation p t)

/-- Distinct physical cases at a native occurrence. A touched absent
wire is recorded separately so that classification by itself never
assumes that a declared gate has valid live ports. -/
inductive SiteClass where
  | initializer | readout | activeGate | wait | alreadyRead | absent | unavailablePort
  deriving DecidableEq

noncomputable def classify {xs : List (Step I p)} (t : Occurrence p xs)
    (w : Wire p I) : SiteClass :=
  let g := operation p t
  if birth p g = some w then .initializer
  else if retirement p g = some w then
    if w ∈ live p (before p t) then .readout else .unavailablePort
  else if w ∈ ports p g then
    if w ∈ live p (before p t) then .activeGate else .unavailablePort
  else if w ∈ live p (through p t) then .wait
  else if w ∈ retired p (through p t) then .alreadyRead
  else .absent

theorem birth_mem_ports {g : Step I p} {w : Wire p I} (h : birth p g = some w) :
    w ∈ ports p g := by
  cases g <;> simp_all [birth, ports]

theorem retirement_mem_ports {g : Step I p} {w : Wire p I}
    (h : retirement p g = some w) : w ∈ ports p g := by
  cases g <;> simp_all [retirement, ports]

/-- A site disjoint from the current operation has the same
quantum lifetime status on both sides of that occurrence. -/
theorem live_through_iff_of_disjoint {xs : List (Step I p)} (t : Occurrence p xs)
    (w : Wire p I) (h : w ∉ ports p (operation p t)) :
    w ∈ live p (through p t) ↔ w ∈ live p (before p t) := by
  have hb : birth p (operation p t) ≠ some w := fun h' => h (birth_mem_ports p h')
  have hr : retirement p (operation p t) ≠ some w := fun h' => h (retirement_mem_ports p h')
  rw [through_eq, live_snoc, live]
  simp [hb, hr]

theorem classify_wait_iff {xs : List (Step I p)} (t : Occurrence p xs) (w : Wire p I) :
    classify p t w = .wait ↔ IsWait p t w := by
  by_cases hp : w ∈ ports p (operation p t)
  · by_cases hb : birth p (operation p t) = some w <;>
      by_cases hr : retirement p (operation p t) = some w <;>
      by_cases h : w ∈ live p (before p t) <;> simp [classify, IsWait, hp, hb, hr, h]
  · have hb : birth p (operation p t) ≠ some w := fun h => hp (birth_mem_ports p h)
    have hr : retirement p (operation p t) ≠ some w := fun h => hp (retirement_mem_ports p h)
    by_cases h : w ∈ live p (through p t)
    · simp [classify, IsWait, hp, hb, hr, h]
    · by_cases hr' : w ∈ retired p (through p t) <;> simp [classify, IsWait, hp, hb, hr, h, hr']

/-- A contiguous schedule slice provides position-preserving maps,
not just membership of a gate label. -/
structure Slice (xs body : List (Step I p)) where
  prior : List (Step I p)
  suffix : List (Step I p)
  split : xs = prior ++ body ++ suffix

def Slice.at {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p body) : Occurrence p xs :=
  ⟨s.prior.length + t.val, by
    have ht := t.isLt
    have hs := congrArg List.length s.split
    simp only [List.length_append] at hs
    omega⟩

theorem Slice.at_injective {xs body : List (Step I p)} (s : Slice p xs body) :
    Function.Injective (s.at p) := by
  intro t u h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change s.prior.length + t.val = s.prior.length + u.val at h'
  omega

/-- Membership is determined by the position, even when two gates
carry the same label. -/
def Slice.Contains {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p xs) : Prop :=
  s.prior.length ≤ t.val ∧ t.val < s.prior.length + body.length

theorem Slice.at_exists {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p xs) (h : s.Contains p t) : ∃ j, s.at p j = t := by
  obtain ⟨hl, hr⟩ := h
  refine ⟨⟨t.val - s.prior.length, by omega⟩, Fin.ext ?_⟩
  exact Nat.add_sub_of_le hl

/-- Gates with no allocation or readout preserve the incoming live
inventory at every internal prefix. -/
theorem live_append_quiet (prior body : List (Step I p)) (n : ℕ)
    (hb : ∀ g ∈ body, birth p g = none)
    (hr : ∀ g ∈ body, retirement p g = none) :
    live p (prior ++ body.take n) = live p prior := by
  have h₁ : allocated p (body.take n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨g, hg, he⟩ := (mem_allocated p).mp hw
    rw [hb g (List.mem_of_mem_take hg)] at he
    cases he
  have h₂ : retired p (body.take n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨g, hg, he⟩ := (mem_retired p).mp hw
    rw [hr g (List.mem_of_mem_take hg)] at he
    cases he
  simp only [live, allocated_append, retired_append, h₁, h₂, Finset.union_empty]

theorem Slice.operation_at {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p body) : operation p (s.at p t) = operation p t := by
  have h := congrArg (fun ys : List (Step I p) => ys[s.prior.length + t.val]?) s.split
  have ht := t.isLt
  rw [List.getElem?_append_left (by simp [ht]), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem ht] at h
  change xs[(s.at p t).val]? = some body[t.val] at h
  rw [List.getElem?_eq_getElem (s.at p t).isLt] at h
  exact Option.some.inj h

theorem Slice.before_at {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p body) : before p (s.at p t) = s.prior ++ before p t := by
  unfold before
  change xs.take (s.prior.length + t.val) = _
  calc
    xs.take (s.prior.length + t.val) =
        (s.prior ++ body ++ s.suffix).take (s.prior.length + t.val) :=
      congrArg (List.take (s.prior.length + t.val)) s.split
    _ = _ := by
      rw [List.take_append_of_le_length (by simp [Nat.le_of_lt t.isLt]), List.take_append]
      simp

theorem Slice.through_at {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p body) : through p (s.at p t) = s.prior ++ through p t := by
  rw [through_eq, s.before_at, s.operation_at, List.append_assoc, ← through_eq]

end FTQCLean.AharonovBenOr.FactoryWireClock
