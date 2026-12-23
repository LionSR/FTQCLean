/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.DataRectangle

/-!
# Measured accuracy for the native data-rotation schedule

This version of the measured circuit executes the single-site data
rotations as physical marked gates. The two directions have their own
locations in each block. There is no assumption of independence across
these locations, the source clocks, arithmetic or readout.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets

noncomputable section

/-- Transport the subsequent controller to an equal first instrument,
retaining its entire outcome alphabet. -/
def continueAt {X : Type} [Fintype X] (K L : KrausFamily X X) (h : K = L)
    (g : L.Index → KrausFamily X X) : KrausFamily X X :=
  follow K fun i => g (cast (congrArg KrausFamily.Index h) i)

theorem continueAt_eq {X : Type} [Fintype X] (K L : KrausFamily X X) (h : K = L)
    (g : L.Index → KrausFamily X X) : continueAt K L h g = follow L g := by
  subst L
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  {w : Waits I p} {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local notation "Q" => (ZMod p × ZMod p)
local notation "W" => WordPair I p

variable {G : Bool → Type} [∀ b, Fintype (G b)]

def realSequence : {t : ℕ} → (c : Fin t → f.SuppliedClock (withTurns w) G ↪ A) →
    (F : Finset A) → f.Program t c F → KrausFamily W W
  | 0, _, _, _ => KrausFamily.single 1
  | _ + 1, c, F, a =>
    continueAt (f.realGate (c 0) F a.1) (f.issued (c 0) F a.1) (f.realGate_eq (c 0) F a.1)
      (fun i => realSequence (fun j => c j.succ) F (a.2 i))

variable (c : Fin t → f.SuppliedClock (withTurns w) G ↪ A)
  (s : ReadClock I p A)

theorem realSequence_eq (F : Finset A) (a : f.Program t c F) :
    f.realSequence c F a = f.execute c F a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [realSequence, continueAt_eq, execute]
    exact congrArg (follow _) (funext fun i => ih _ (a.2 i))

def observedCircuit (F : Finset A) (l : ReadDevices s F) (K : KrausFamily W W)
    (ψ : R × Q → ℂ) : Q → Matrix R R ℂ :=
  decodedReferenceBlock f.points f.degree l.transfer
    (applyReadoutResponse (fun a : K.Index × (terminal s F l).Outcome =>
      (terminal s F l).operator a.2 * (K.op a.1 * readoutCode f.points f.nz f.degree)) ψ)

theorem observedCircuit_eq (F : Finset A) (l : ReadDevices s F) (a : f.Program t c F)
    (ψ : R × Q → ℂ) :
    f.observedCircuit s F l (f.realSequence c F a) ψ = f.outputBlocks s F l c a ψ := by
  rw [realSequence_eq]
  rfl

variable {Ω : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

/-- The data gates on both sides of the phase extraction are among
the paid locations. Only the initial encoding, indicated fresh
resources and operations outside this clock remain ideal. -/
theorem frame_accuracy (c : Fin t → f.PhysicalClock (withTurns w) ↪ A)
    (s : ReadClock I p A) (hp : 0 < f.degree) (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.Machine c s hp x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.observedCircuit s x.1 (d x).read (f.realSequence c x.1
        (f.compileControl hp c x.1 (d x).control)) ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η := by
  simp only [observedCircuit_eq]
  exact f.factory_accuracy c s hp i law η hr d ψ hψ

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
