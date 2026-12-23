/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.AllCuts
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Accuracy

/-!
# Measured accuracy with a fully addressed complementary clock

For the additional active and wait cuts the remaining normalization
obligation is isolated at one fresh source. It is the unnormalized
sum of squared amplitudes over all flags, hidden workspace and
environment outcomes. No assertion concerning the data, the code,
the flag values or a correct readout appears in this condition.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open PreparedFactory NativeSource RecoveryFaultSets FactoryInstrumentBoundary

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool) [Nonempty I] (hp : 0 < f.degree)

local instance recordPre : Fintype (PreBank I p) := inferInstance
local instance recordProbe : Fintype (PairedReplacement.Probe I p) := inferInstance
local instance recordBank : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance recordJunk : Fintype (Junk I p) := inferInstance
local instance recordFinite : Fintype (Records I p) := inferInstance

/-- A local list of faulty branches at *one* specified source
occurrence. Completeness refers to this fresh preparation alone. -/
structure FreshProgram {L W R : Type} [Fintype W] [Fintype R] (k : L → R → W → ℂ) where
  Label : Type
  [finite : Fintype Label]
  ops : Label → L
  mass : ∑ l : Label × R, ∑ x, star (k (ops l.1) l.2 x) * k (ops l.1) l.2 x = 1

attribute [instance] FreshProgram.finite

def FreshProgram.toSource {L R : Type} [Fintype R] (k : L → R → (I → ZMod p) → ℂ)
    (d : FreshProgram k) : Source I p where
  Label := d.Label × R
  ket l := k (d.ops l.1) l.2
  gram := d.mass

abbrev CutChannel (i : f.Internal b) := FreshProgram (f.slice b hp i)

def dispatch (i : f.Internal b) (d : f.CutChannel b hp i) : Source I p :=
  FreshProgram.toSource (f.slice b hp i) d

/-- In addition to all internal clocked events, each one-dit
transformation of the delivered target has its own address. -/
abbrev FullPort := f.Internal b ⊕ I

structure Components {J : Type} (channel : J → Type 1) (I : Type) [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] where
  cuts : ∀ i, channel i
  rotation : I → KrausFamily (ZMod p) (ZMod p)
  complete : ∀ i, (rotation i).IsTP
  damaged : Finset (J ⊕ I) → Source I p

abbrev EveryPort := Components (f.CutChannel b hp) I p

theorem dispatch_support (i : f.Internal b) (d : f.CutChannel b hp i) :
    ∀ a, SelectedSupport p (f.precursor b) ((f.dispatch b hp i d).ket a) :=
  fun l => f.slice_support b hp i (d.ops l.1) l.2

def table (d : f.EveryPort b hp) : SourceTable (f.targetCode b) (f.FullPort b) where
  clean := rotate f.weights (f.start b)
  single := Sum.elim (fun i => rotate f.weights (f.dispatch b hp i (d.cuts i)))
    (fun i => badRotation f.weights (f.start b) i (d.rotation i) (d.complete i))
  multiple := d.damaged
  ideal := f.started b
  support := by
    rintro (i | i)
    · exact f.source_local b _ (f.dispatch_support b hp i (d.cuts i))
    · exact rotation_support f.weights (f.start b) i (d.rotation i) (d.complete i) (f.started b)

variable {w : Waits I p} {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

abbrev CompleteClock (w : Waits I p) := f.SuppliedClock w f.FullPort
abbrev CompleteLedger (w : Waits I p) (t : ℕ) := f.SuppliedLedger w f.FullPort t

structure Equipment (w : Waits I p) where
  bank : Bool → (z : Bool) → I → f.EveryPort z hp
  reserves : Bool → Bool → Source I p
  rest : f.Devices w

def completeWorkshop (d : f.Equipment hp w) : f.Workshop w f.FullPort where
  sources j z i := f.table z hp (d.bank j z i)
  reserves := d.reserves
  rest := d.rest

variable (c : Fin t → f.CompleteClock w ↪ A) (s : ReadClock I p A)

structure CompleteRun (F : Finset A) where
  equipment : Fin t → f.Equipment hp w
  read : ReadDevices s F

def compileFull {F : Finset A} (d : f.CompleteRun hp s (t := t) (w := w) F) :
    f.TestRun c s F :=
  ⟨f.program c F (fun i => f.completeWorkshop hp (d.equipment i)), d.read⟩

variable {Ω : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

local notation "Q" => (ZMod p × ZMod p)

/-- The only extra hypothesis in each fully clocked source is its
explicit local mass identity. The physical channels, the copy and
predicate labels, and their measurements are summed without selection. -/
theorem full_clock_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η)
    (d : ∀ x : Finset A × Ω, f.CompleteRun hp s (t := t) (w := w) x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c
        (f.compileFull hp c s (d x)).physical ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η :=
  f.supplied_accuracy c s i law η hr (fun x => f.compileFull hp c s (d x)) ψ hψ

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
