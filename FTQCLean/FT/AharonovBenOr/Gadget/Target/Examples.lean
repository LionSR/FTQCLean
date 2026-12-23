/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.FactoryAccuracy

/-!
# An inhabited single-fault instance over the prime field of size 17

Use all thirteen nonzero evaluation points 1 through 13. At every
marked operation, omit the gate or replace the birth by a zero dit.
An arbitrary number of marked ports is allowed by the simulator.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

def omissions : Parts I p where
  init _ := KrausFamily.prepare 0
  init_tp _ := KrausFamily.isTP_prepare 0
  select := .omitAll _
  detector _ := KrausFamily.single 1
  detector_tp _ := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]; simp
  rotation _ := KrausFamily.single 1
  rotation_tp _ := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]; simp
  damaged _ := Source.uniform ⊥

def omissionsMachine (hp : 0 < f.degree) {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}
    (c : Fin t → f.PhysicalClock w ↪ A) (s : ReadClock I p A) (F : Finset A) :
    f.Machine c s hp F where
  control := f.fixedControl hp c F fun _ =>
    ⟨fun _ _ _ => omissions, fun _ b => f.start (!b), f.skip w⟩
  read := readSkip s F

namespace Thirteen

local instance prime : Fact (Nat.Prime 17) := ⟨by decide⟩

def coordinate (i : Fin 13) : ZMod 17 := ((i.val + 1 : ℕ) : ZMod 17)

theorem coordinate_val (i : Fin 13) : (coordinate i).val = i.val + 1 :=
  ZMod.val_natCast_of_lt (by omega)

def frame : PolynomialFrame (Fin 13) 17 where
  points := coordinate
  inj := by
    intro i j h
    have he := congrArg ZMod.val h
    rw [coordinate_val, coordinate_val] at he
    omega
  nz := by
    intro i h
    have he := congrArg ZMod.val h
    rw [coordinate_val, ZMod.val_zero] at he
    omega
  degree := 4
  length := by simp
  budget := 1
  room := le_rfl

theorem single : frame.budget = 1 := rfl
theorem positive : 0 < frame.degree := by change 0 < 4; decide

def waits : Waits (Fin 13) 17 := fun _ _ => []

abbrev Occurrences (t : ℕ) := frame.PhysicalLedger waits t

open scoped Classical in
def machine (t : ℕ) (F : Finset (Occurrences t)) :
    frame.Machine (frame.workClock waits _ t) (frame.workRead waits _ t) positive F :=
  frame.omissionsMachine positive _ _ F

theorem count (t : ℕ) :
    Fintype.card (Occurrences t) = t * Fintype.card (frame.PhysicalClock waits) + 39 := by
  simpa only [Fintype.card_fin] using frame.work_card waits (fun _ => Port (Fin 13) 17) t

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
