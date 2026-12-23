/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeAccuracy

/-! # All live factory delays and active operations -/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource Thirteen

attribute [local instance] Thirteen.prime

example (t : ℕ) :
    Fintype.card (AllLocations t) =
      t * (Fintype.card (frame.Clock (withTurns waits)) +
        28 * (frame.sourceSize false + frame.sourceSize true) + 676) + 39 :=
  total_count t

open scoped _root_.Classical in
example {t : ℕ} (F : Finset (AllLocations t)) (a : ZMod 17) :
    let c := frame.nativeClock (withTurns waits) t
    (frame.realSequence (frame.monitored c) F
      (frame.programAt c positive F (allLocations t F a).program)).IsTP :=
  frame.nativeProgram_tp _ positive F _

open scoped _root_.Classical in
example {Ω R : Type} [Fintype Ω] [Fintype R] {n t : ℕ}
    (i : Fin n ≃ R × (ZMod 17 × ZMod 17)) (law : FaultRecordLaw (AllLocations t) Ω)
    (η : ℝ) (hr : ∀ a : frame.CompleteLedger (withTurns waits) t,
      law.rates (frame.essential (withTurns waits) t a) ≤ η)
    (ψ : R × (ZMod 17 × ZMod 17) → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (frame.nativeOutput (frame.nativeClock (withTurns waits) t)
      (frame.nativeRead (withTurns waits) t) positive i law (fun x => allLocations t x.1 1) ψ -
        expected i ψ t) ≤
      2 * ((t * ((Fintype.card (frame.CompleteClock (withTurns waits))).choose 2 : ℝ) +
        (((Fintype.card (Fin 13)).choose 2 : ℝ) +
          ((2 * Fintype.card (Fin 13)).choose 2 : ℝ))) * η ^ 2) := by
  refine frame.native_quadratic _ _ _ i law η (fun x => allLocations t x.1 1) ψ single ?_ hψ
  intro l a ha
  obtain ⟨v, rfl⟩ := frame.monitored_in_image l a ha
  exact hr v

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
