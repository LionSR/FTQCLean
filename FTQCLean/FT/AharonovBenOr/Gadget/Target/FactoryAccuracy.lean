/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Accuracy
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Workshop

/-!
# From marked physical source operations to measured block accuracy

The controller can choose all next devices after the previous Kraus
and workspace records have been generated. Its inputs are complete
one-port preparations, supported gate replacements and detectors.
Clock windows may overlap. The unconditional bound concerns the
joint state of the reference and the two decoded classical digits.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  {w : Waits I p} {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local instance workspace₁ : Fintype (FactoryInitialization.WorkspaceSite I p) :=
  inferInstance
local instance workspace₂ : Fintype (FactoryInitialization.WorkspaceSite (Bool × I) p) :=
  inferInstance
local instance birthFinite : Fintype (Birth I p) := inferInstance
instance portFinite : Fintype (Port I p) := inferInstance

local notation "Q" => (ZMod p × ZMod p)

abbrev PhysicalClock (w : Waits I p) := f.SuppliedClock w (fun _ => Port I p)
abbrev PhysicalLedger (w : Waits I p) (t : ℕ) := f.SuppliedLedger w (fun _ => Port I p) t

/-- A device choice for every actual internal record. -/
def Control (hp : 0 < f.degree) : (t : ℕ) → (Fin t → f.PhysicalClock w ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ a : f.Apparatus w, (f.issued (c 0) F (f.assemble hp a)).Index →
      Control hp t (fun i => c i.succ) F

def compileControl (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.PhysicalClock w ↪ A) →
    (F : Finset A) → f.Control hp t c F → f.Program t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨f.assemble hp a.1, fun l =>
      compileControl hp (fun i => c i.succ) F (a.2 l)⟩

def fixedControl (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.PhysicalClock w ↪ A) →
    (F : Finset A) → (Fin t → f.Apparatus w) → f.Control hp t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a =>
    ⟨a 0, fun _ => fixedControl hp (fun i => c i.succ) F fun i => a i.succ⟩

variable (c : Fin t → f.PhysicalClock w ↪ A) (s : ReadClock I p A) (hp : 0 < f.degree)

structure Machine (F : Finset A) where
  control : f.Control hp t c F
  read : ReadDevices s F

def run {F : Finset A} (d : f.Machine c s hp F) : f.TestRun c s F :=
  ⟨f.compileControl hp c F d.control, d.read⟩

variable {Ω : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

/-- The aggregate trace-norm bound, with choices of fault
device conditional on the entire record. No statistical independence
is used. The encoded input and the frame changes of the data are ideal. -/
theorem factory_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.Machine c s hp x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c
        (f.compileControl hp c x.1 (d x).control) ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η :=
  f.supplied_accuracy c s i law η hr (fun x => f.run c s hp (d x)) ψ hψ

/-- With one correctable fault per round, no separate source tests
are needed. Every term is quadratic in the physical local rate. -/
theorem factory_quadratic (hk : f.budget = 1) (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.Machine c s hp x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c
        (f.compileControl hp c x.1 (d x).control) ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤
      2 * ((t * ((Fintype.card (f.PhysicalClock w)).choose 2 : ℝ) +
        (((Fintype.card I).choose 2 : ℝ) + ((2 * Fintype.card I).choose 2 : ℝ))) * η ^ 2) := by
  rw [← f.loss_one c s hk η]
  exact f.factory_accuracy c s hp i law η hr d ψ hψ

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
