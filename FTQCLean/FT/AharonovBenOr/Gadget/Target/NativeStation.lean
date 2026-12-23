/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.IdleMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.StockedAccuracy

/-!
# A native rectangle supplied by fully clocked complementary factories

Each syndrome resource includes all active gates, waits in the live
interval, the terminal flag readouts, and one rotation per output dit.
Each encoded reserve is drawn from a separate unrotated factory.
All marks come from the same occurrence set.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open PreparedFactory NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

/-- Reserve blocks enter directly in the current data basis.
The amplitude at each hidden outcome is retained coherently. -/
structure ReserveComponents {L : Type} (channel : L → Type 1) (I : Type)
    [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] where
  cuts : ∀ i, channel i
  damaged : Finset L → Source I p

abbrev ReserveDevice := ReserveComponents (f.LocalDevice (!b)) I p

variable [Nonempty I] (hp : 0 < f.degree)

def reserveTable (d : f.ReserveDevice b) :
    SourceTable (zeroLabelCode f.points f.nz (f.sourceDegree (!b))) (f.Internal (!b)) where
  clean := f.start (!b)
  single i := f.dispatch (!b) hp i (f.localChannel (!b) hp i (d.cuts i))
  multiple := d.damaged
  ideal := fresh_ideal () f.points f.inj f.nz (f.seeds (!b)) (f.sourceDegree_lt (!b))
  support i := f.dispatch_support (!b) hp i (f.localChannel (!b) hp i (d.cuts i))

variable {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

abbrev NativeClock (w : Waits I p) :=
  f.CompleteClock w ⊕ (Bool × (Σ b, f.Internal (!b)))

abbrev NativeLedger (w : Waits I p) (t : ℕ) :=
  (Fin t × f.NativeClock w) ⊕ Sensor I p ⊕ I

def nativeClock (w : Waits I p) (t : ℕ) (u : Fin t) :
    f.NativeClock w ↪ f.NativeLedger w t :=
  ⟨fun v => .inl (u, v), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

def nativeRead (w : Waits I p) (t : ℕ) : ReadClock I p (f.NativeLedger w t) where
  quantum := ⟨fun u => .inr (.inl u), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  classical := ⟨fun u => .inr (.inr u), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

def testedClock (c : f.NativeClock w ↪ A) : f.CompleteClock w ↪ A :=
  ⟨fun v => c (.inl v), fun _ _ h => Sum.inl.inj (c.injective h)⟩

def reserveClock (c : f.NativeClock w ↪ A) (j b : Bool) : f.Internal (!b) ↪ A :=
  ⟨fun v => c (.inr (j, ⟨b, v⟩)), fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (Prod.mk.inj (Sum.inr.inj (c.injective h))).2).2⟩

/-- Only physical port channels and complete replacements on multiply
damaged fresh sources are supplied. The good-path amplitude identities
are derived from their local supports and the scheduled gates. -/
structure StationComponents (Target Reserve : Bool → Type 1) (I : Type) (Rest : Type 1) where
  targets : Bool → (z : Bool) → I → Target z
  reserves : Bool → (z : Bool) → Reserve z
  rest : Rest

abbrev NativeStation (w : Waits I p) :=
  StationComponents f.Hardware f.ReserveDevice I (f.Devices w)

def runStation (c : f.NativeClock w ↪ A) (F : Finset A) (d : f.NativeStation w) :
    f.Workshop w f.FullPort where
  sources j z i := f.hardwareTable z hp (d.targets j z i)
  reserves j z := (f.reserveTable z hp (d.reserves j z)).select (hits (f.reserveClock c j z) F)
  rest := d.rest

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
