/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeAccuracy

/-! # Reserve-stocked extraction and independent accounting of tested locations -/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource Thirteen

attribute [local instance] Thirteen.prime

example (t : ℕ) :
    Fintype.card (Stocked t) = Fintype.card (Live t) +
      t * (4 * Fintype.card (Port (Fin 13) 17)) :=
  frame.stock_card (withTurns waits) t

open scoped _root_.Classical in
example {Ω R : Type} [Fintype Ω] [Fintype R] {n t : ℕ}
    (i : Fin n ≃ R × (ZMod 17 × ZMod 17)) (law : FaultRecordLaw (Stocked t) Ω)
    (η : ℝ) (hr : ∀ a : Live t, law.rates (frame.nonreserve (withTurns waits) t a) ≤ η)
    (ψ : R × (ZMod 17 × ZMod 17) → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (frame.stockOutput (frame.stockClock (withTurns waits) t)
      (frame.stockRead (withTurns waits) t) positive i law (fun x => stocked t x.1) ψ -
        expected i ψ t) ≤
      2 * ((t * ((Fintype.card (frame.PhysicalClock (withTurns waits))).choose 2 : ℝ) +
        (((Fintype.card (Fin 13)).choose 2 : ℝ) +
          ((2 * Fintype.card (Fin 13)).choose 2 : ℝ))) * η ^ 2) := by
  refine frame.stocked_quadratic _ _ _ i law η (fun x => stocked t x.1) ψ single ?_ hψ
  intro l a ha
  obtain ⟨v, rfl⟩ := frame.checked_in_image l a ha
  exact hr v

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
