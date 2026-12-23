/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeStation

/-!
# Fully clocked adaptive polynomial SUM sequences

This single-level estimate concerns the complete measured output with
a retained reference, on an arbitrary initially encoded input. The
positive noise model is a joint law on physical marks and records.
Every hardware choice may depend on the draw, the side record, and
all earlier actual environment and work outcomes.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

def NativeStrategy (hp : 0 < f.degree) :
    (t : ℕ) → (Fin t → f.NativeClock w ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ a : f.NativeStation w,
      (f.issued (f.testedClock (c 0)) F (f.runStation hp (c 0) F a)).Index →
        NativeStrategy hp t (fun i => c i.succ) F

def nativeProgram (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.NativeClock w ↪ A) →
    (F : Finset A) → f.NativeStrategy hp t c F → f.Program t (fun i => f.testedClock (c i)) F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨f.runStation hp (c 0) F a.1, fun l =>
      nativeProgram hp (fun i => c i.succ) F (a.2 l)⟩

def nativeStatic (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.NativeClock w ↪ A) →
    (F : Finset A) → (Fin t → f.NativeStation w) → f.NativeStrategy hp t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨a 0, fun _ =>
      nativeStatic hp (fun i => c i.succ) F (fun i => a i.succ)⟩

variable (c : Fin t → f.NativeClock (withTurns w) ↪ A) (s : ReadClock I p A) (hp : 0 < f.degree)

def monitored (i : Fin t) := f.testedClock (c i)

def programAt (F : Finset A) (d : f.NativeStrategy hp t c F) : f.Program t (f.monitored c) F :=
  f.nativeProgram hp c F d

theorem nativeProgram_tp (F : Finset A) (d : f.NativeStrategy hp t c F) :
    (f.realSequence (f.monitored c) F (f.programAt c hp F d)).IsTP := by
  rw [f.realSequence_eq (f.monitored c) F (f.programAt c hp F d)]
  exact f.execute_tp (f.monitored c) F (f.programAt c hp F d)

structure NativeRun (F : Finset A) where
  program : f.NativeStrategy hp t c F
  read : ReadDevices s F

local notation "Q" => (ZMod p × ZMod p)

variable {Ω R : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

def nativeOutput (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (d : ∀ x : Finset A × Ω, f.NativeRun c s hp x.1) (ψ : R × Q → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ x : Finset A × Ω, (law.pairWeight x : ℂ) • readoutCQ i
    (f.observedCircuit s x.1 (d x).read (f.realSequence (f.monitored c) x.1
      (f.programAt c hp x.1 (d x).program)) ψ)

/-- Noise at every active location and live factory delay is selected
by a single physical draw. The rate bound is needed only at addresses
used in the tested windows. In particular reserve faults are free. -/
theorem native_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω) (η : ℝ)
    (d : ∀ x : Finset A × Ω, f.NativeRun c s hp x.1) (ψ : R × Q → ℂ)
    (hr : ∀ l a, a ∈ f.checks (f.monitored c) s l → law.rates a ≤ η)
    (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (f.nativeOutput c s hp i law d ψ - expected i ψ t) ≤
      2 * f.loss (f.monitored c) s η := by
  simp only [nativeOutput, observedCircuit_eq]
  exact f.checked_accuracy (f.monitored c) s i law η hr
    (fun x => ⟨f.programAt c hp x.1 (d x).program, (d x).read⟩) ψ hψ

theorem native_quadratic (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω) (η : ℝ)
    (d : ∀ x : Finset A × Ω, f.NativeRun c s hp x.1) (ψ : R × Q → ℂ)
    (hk : f.budget = 1)
    (hr : ∀ l a, a ∈ f.checks (f.monitored c) s l → law.rates a ≤ η)
    (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (f.nativeOutput c s hp i law d ψ - expected i ψ t) ≤
      2 * ((t * ((Fintype.card (f.CompleteClock (withTurns w))).choose 2 : ℝ) +
        (((Fintype.card I).choose 2 : ℝ) + ((2 * Fintype.card I).choose 2 : ℝ))) * η ^ 2) := by
  rw [← f.loss_one (f.monitored c) s hk η]
  exact f.native_accuracy c s hp i law η d ψ hr hψ

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
