/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.FullClock

/-!
# Lifting local completeness through the terminal factory readout

Separate a family of operations before the final flag measurement from
its recorded columns. The flag projection is never divided by its
probability. A complete prefix gives exactly the unit total required
by the single-source program, including branches with invalid flags.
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

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

def Normal (A : J → Branches) : Prop :=
  ∃ K : J → Matrix Work Unit ℂ, (KrausFamily.mk J K).IsTP ∧
    ∀ j f, FinalFactoryFault.projectReport (R := TRef) p f * K j = A j f

theorem Normal.of_prefix (K : KrausFamily Unit Work) (hK : K.IsTP)
    (A : K.Index → Branches)
    (h : ∀ j f, FinalFactoryFault.projectReport (R := TRef) p f * K.op j = A j f) :
    Normal p A := ⟨K.op, hK, h⟩

theorem Normal.mass {A : J → Branches} (h : Normal p A) :
    let k (j : J × (W × JunkI)) :=
      branchSlice p (A j.1) (Pi.single () 1) (sliceRecord p j.2.1 () j.2.2)
    ∑ j, ∑ x, star (k j x) * k j x = 1 := by
  obtain ⟨K, hK, h⟩ := h
  let L : KrausFamily Unit Work := ⟨J, K⟩
  let T := terminal p L
  have he := congrArg (fun M : Matrix Unit Unit ℂ => M () ())
    (show ∑ i, (T.op i)ᴴ * T.op i = 1 from terminal_isTP p L hK)
  let e : (J × W × JunkI) ≃ T.Index :=
    ⟨fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩, fun z => (z.1.1, z.1.2, z.2),
      fun _ => rfl, fun _ => rfl⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply_eq] at he
  dsimp only
  conv_rhs => rw [← he, ← Equiv.sum_comp e]
  refine sum_congr rfl fun ⟨j, f, u⟩ _ => sum_congr rfl fun x _ => ?_
  have hx : T.op (e (j, f, u)) (x, ()) () = branchSlice p (A j) (Pi.single () 1)
      (sliceRecord p f () u) x := by
    change (terminal p L).op ⟨⟨j, f⟩, u⟩ (x, ()) () = _
    rw [terminal_entry, branchSlice, Matrix.mulVec_single_one]
    rw [show L.op j = K j from rfl, h]
    rfl
  rw [hx]

def MatrixTP {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (M : J → Matrix Y X ℂ) : Prop := (KrausFamily.mk J M).IsTP

def KetTP (a : J → D → ℂ) : Prop :=
  MatrixTP (fun j => (Matrix.of fun x (_ : PUnit) => a j x))

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

theorem birth_normal (l : Initializer p e) (a : J → D → ℂ) (h : KetTP p a) :
    Normal p (fun j => FactoryInitializerInstrument.nativeBranch p α ha h₀ e l (a j)) := by
  let K : KrausFamily PUnit D := ⟨J, fun j => Matrix.of fun x _ => a j x⟩
  exact Normal.of_prefix p
    (FactoryInitializerInstrument.initializerPrefix (R := Unit) p α ha h₀ e l K)
    (FactoryInitializerInstrument.prefix_isTP p α ha h₀ e l h) _
    (FactoryInitializerInstrument.prefix_branch p α ha h₀ e l K)

theorem terminal_normal (t : FactoryTerminalClock.Tick I) (M : J → Matrix D D ℂ)
    (h : MatrixTP M) :
    Normal p (fun j => RecoveryComplementaryFactory.terminalBranch p α ha h₀ e t (M j)) := by
  let K : KrausFamily D D := ⟨J, M⟩
  exact Normal.of_prefix p (terminalFaultPrefix (R := Unit) p α ha h₀ e t K)
    (terminalFaultPrefix_isTP p α ha h₀ e t h) _
    (terminalFaultPrefix_eq p α ha h₀ e t K)

end

end FTQCLean.AharonovBenOr.FactoryMass
