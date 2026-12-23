/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CouplingFault
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ElementaryCoupling
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FourierFault

/-!
# Elementary coupling and inverse rotation faults in the physical factory

The inverse replacement changes just one first-block dit. The expanded
coupling replaces one named gate at its real ports. Both propagate to
one-site first-block operators on fixed live records and pass the
physical paired test. The coupling replacement may corrupt its own
preliminary flag, which is retained in the record.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.PreparedFactory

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

end FTQCLean.AharonovBenOr.PreparedFactory
