/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeCount
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Omits
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Examples

/-!
# Inhabited hardware and an explicit field of order 17

These replacements use identity operations on occupied gate ports
and allow a failed initializer to emit any fixed field symbol.
The theorem for general hardware also includes arbitrary coherent
one-dit channels and arbitrary local Kraus environments.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

def omitDevice (a : ZMod p) : (i : f.Internal b) → f.LocalDevice b i
  | .inl i => f.omitActive b i a
  | .inr _ => ⟨Unit, fun _ => 1, FactoryMass.MatrixTP.singleton⟩

def omitHardware (a : ZMod p) : f.Hardware b where
  cuts := f.omitDevice b a
  rotation _ := KrausFamily.single 1
  complete _ := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    simp
  damaged _ := Source.uniform ⊥

def omitReserve (a : ZMod p) : f.ReserveDevice b where
  cuts := f.omitDevice (!b) a
  damaged _ := Source.uniform ⊥

variable [Nonempty I] {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

def omitted (hp : 0 < f.degree) (c : Fin t → f.NativeClock (withTurns w) ↪ A)
    (s : ReadClock I p A) (F : Finset A) (a : ZMod p) : f.NativeRun c s hp F where
  program := f.nativeStatic hp c F fun _ =>
    ⟨fun _ z _ => f.omitHardware z a, fun _ z => f.omitReserve z a, f.skip _⟩
  read := readSkip s F

namespace Thirteen

attribute [local instance] prime

abbrev AllLocations (t : ℕ) := frame.NativeLedger (withTurns waits) t

open scoped Classical in
def allLocations (t : ℕ) (F : Finset (AllLocations t)) (a : ZMod 17) :
    frame.NativeRun (frame.nativeClock (withTurns waits) t)
      (frame.nativeRead (withTurns waits) t) positive F :=
  frame.omitted positive _ _ F a

theorem total_count (t : ℕ) :
    Fintype.card (AllLocations t) =
      t * (Fintype.card (frame.Clock (withTurns waits)) +
        28 * (frame.sourceSize false + frame.sourceSize true) + 676) + 39 := by
  rw [frame.native_card, frame.complete_card, Fintype.card_fin]
  ring

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
