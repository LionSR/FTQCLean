/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.PreliminaryMass

/-!
# Recompilation preserves the normalization of every early birth

The indexed active schedule represents a nonseed initializer at its
first touched port. Translate that exact choice to the physical
preparation vector, then use the single-dit Gram identity.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)
open RecoveryComplementaryActiveCoverage (Cut)
open FactoryOutputRecovery (branchSlice)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Work" => TailOutput Unit I p
local notation "TRef" => TailReference Unit I p
local notation "JunkI" => Junk I p
local notation "Branches" => W → Matrix Work Unit ℂ

local instance earlyBirthMassInst1 : Fintype TRef := inferInstance
local instance earlyBirthMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance earlyBirthMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance earlyBirthMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance earlyBirthMassInst5 : Fintype Work := inferInstance
local instance earlyBirthMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance earlyBirthMassInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open RecoveryComplementaryClock (earlyLabel corrected)
open RecoveryComplementaryEarly (Fault ofOriginal ofOriginal_recompile)
open FactoryWireClock (phase)
open FactoryInitializerInstrument (nativeBranch)

variable [Nonempty I] (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
  (e : Fin k ↪ I)

theorem recompile_normal (v : J → LocatedFault p α ha h₀ e)
    (g : J → Fault p α ha h₀ e)
    (he : ∀ j, ofOriginal p α ha h₀ e (v j) = some (g j))
    (h : MatrixTP (fun j => Fault.columns (R := Unit) p α ha h₀ e (g j))) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀ ((v j).branch p)) := by
  refine Normal.congr p (tail_normal p (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) _ h) ?_
  exact fun j f => (ofOriginal_recompile p α ha h₀ e (v j) (g j) (he j) f).symm

theorem birth_match (hp : 1 ≤ k) (l : Initializer p e)
    (hl : earlyLabel p (l.step p) = true) (a : D → ℂ) (f : W) :
    nativeBranch (R := Unit) p α ha h₀ e l a f =
      corrected (k := k) p α h₀ ((l.location p α ha h₀ e hp a).branch p) f := by
  cases l with
  | seed b i =>
    rw [nativeBranch, RecoveryComplementaryEarly.resourceInitializerBranch,
      seedInitialization_eq]
    let M := weightedFourier p 1 * Matrix.of (fun y z : D => if z = 0 then a y else 0)
    exact (ofOriginal_recompile (R := Unit) p α ha h₀ e
      ((Initializer.seed b i).location p α ha h₀ e hp a)
      (.preparation b (.seed i) M) (by cases b <;> rfl) f).symm
  | nonseed b i hi =>
    let w := FactoryInitialization.nonseed_location p α ha h₀ e hp i hi a
    have he := w.choose_spec.choose_spec
    rw [nativeBranch, RecoveryComplementaryEarly.resourceInitializerBranch, he]
    exact (ofOriginal_recompile (R := Unit) p α ha h₀ e
      ((Initializer.nonseed b i hi).location p α ha h₀ e hp a)
      (.preparation b w.choose w.choose_spec.choose) (by cases b <;> rfl) f).symm
  | preliminaryCopy i j =>
    exact (ofOriginal_recompile (R := Unit) p α ha h₀ e
      ((Initializer.preliminaryCopy i j).location p α ha h₀ e hp a)
      (FactoryPreliminaryInstrument.Location.fault p α ha h₀ e (.copy i j) a) rfl f).symm
  | preliminaryWorkspace i j =>
    exact (ofOriginal_recompile (R := Unit) p α ha h₀ e
      ((Initializer.preliminaryWorkspace i j).location p α ha h₀ e hp a)
      (FactoryPreliminaryInstrument.Location.fault p α ha h₀ e (.workspace i j) a) rfl f).symm
  | finalCopy i j | finalWorkspace i j => simp [earlyLabel, Initializer.step, phase] at hl
  | scratch i => simp [earlyLabel, Initializer.step, phase] at hl

theorem early_birth (hp : 1 ≤ k) (l : Initializer p e) (hl : earlyLabel p (l.step p) = true)
    (M : J → D → ℂ) (h : KetTP p M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      ((l.location p α ha h₀ e hp (M j)).branch p)) :=
  Normal.congr p (birth_normal p α ha h₀ e l M h)
    (fun j => birth_match p α ha h₀ e hp l hl (M j))

omit [Nonempty I] in
theorem late_birth (l : RecoveryComplementaryBirth.Location I p)
    (M : J → D → ℂ) (h : KetTP p M) :
    Normal p (fun j => FactoryInitializerInstrument.finalBranch (R := Unit)
      p α ha h₀ e l (M j)) := by
  cases l with
  | finalCopy i j => exact birth_normal p α ha h₀ e (.finalCopy i j) M h
  | finalWorkspace i s => exact birth_normal p α ha h₀ e (.finalWorkspace i s) M h
  | scratch i => exact birth_normal p α ha h₀ e (.scratch i) M h

end

end FTQCLean.AharonovBenOr.FactoryMass
