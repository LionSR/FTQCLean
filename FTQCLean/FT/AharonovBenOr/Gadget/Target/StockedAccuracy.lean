/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.StockedRectangle

/-!
# Measured adaptive native computation with real reserve sources

A failed reserve can affect only a data position whose private swap
is already charged. Thus the loss windows omit the reserve locations.
Their outcomes and Kraus indices remain in the physical computation.
No good-path event or rate bound is needed for a reserve by itself.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

def Strategy (hp : 0 < f.degree) : (t : ℕ) → (Fin t → f.StockClock w ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ a : f.Station w,
      (f.issued (f.core (c 0)) F (f.assemble hp (f.activate (c 0) F a))).Index →
        Strategy hp t (fun i => c i.succ) F

def control (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.StockClock w ↪ A) →
    (F : Finset A) → f.Strategy hp t c F → f.Control hp t (fun i => f.core (c i)) F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨f.activate (c 0) F a.1, fun l =>
      control hp (fun i => c i.succ) F (a.2 l)⟩

def static (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.StockClock w ↪ A) →
    (F : Finset A) → (Fin t → f.Station w) → f.Strategy hp t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨a 0, fun _ =>
      static hp (fun i => c i.succ) F (fun i => a i.succ)⟩

variable (c : Fin t → f.StockClock (withTurns w) ↪ A) (s : ReadClock I p A) (hp : 0 < f.degree)

def tested (i : Fin t) := f.core (c i)

structure StockRun (F : Finset A) where
  program : f.Strategy hp t c F
  read : ReadDevices s F

def issuedProgram (F : Finset A) (d : f.StockRun c s hp F) : f.Program t (f.tested c) F :=
  f.compileControl hp (f.tested c) F (f.control hp c F d.program)

local notation "Q" => (ZMod p × ZMod p)

variable {Ω R : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

def stockOutput (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (d : ∀ x : Finset A × Ω, f.StockRun c s hp x.1) (ψ : R × Q → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ x : Finset A × Ω, (law.pairWeight x : ℂ) • readoutCQ i
    (f.observedCircuit s x.1 (d x).read (f.realSequence (f.tested c) x.1
      (f.issuedProgram c s hp x.1 (d x))) ψ)

def expected (i : Fin n ≃ R × Q) (ψ : R × Q → ℂ) (t : ℕ) :=
  readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))

/-- Every temporal window is tested on the same physical draw.
Only the rates on the checked locations are needed. -/
theorem stocked_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω) (η : ℝ)
    (d : ∀ x : Finset A × Ω, f.StockRun c s hp x.1) (ψ : R × Q → ℂ)
    (hr : ∀ l a, a ∈ f.checks (f.tested c) s l → law.rates a ≤ η)
    (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (f.stockOutput c s hp i law d ψ - expected i ψ t) ≤
      2 * f.loss (f.tested c) s η := by
  simp only [stockOutput, observedCircuit_eq]
  exact f.checked_accuracy (f.tested c) s i law η hr
    (fun x => ⟨f.issuedProgram c s hp x.1 (d x), (d x).read⟩) ψ hψ

theorem stocked_quadratic (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω) (η : ℝ)
    (d : ∀ x : Finset A × Ω, f.StockRun c s hp x.1) (ψ : R × Q → ℂ)
    (hk : f.budget = 1)
    (hr : ∀ l a, a ∈ f.checks (f.tested c) s l → law.rates a ≤ η)
    (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (f.stockOutput c s hp i law d ψ - expected i ψ t) ≤
      2 * ((t * ((Fintype.card (f.PhysicalClock (withTurns w))).choose 2 : ℝ) +
        (((Fintype.card I).choose 2 : ℝ) + ((2 * Fintype.card I).choose 2 : ℝ))) * η ^ 2) := by
  rw [← f.loss_one (f.tested c) s hk η]
  exact f.stocked_accuracy c s hp i law η d ψ hr hψ

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
