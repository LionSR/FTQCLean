/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.TheoremSeven
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.UniversalSource

/-!
# Full timed circuit printing and algebraic descriptions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

open Turing BitTime LevelReduction CircuitCode PolynomialMachine

private theorem half_alg : IsAlgebraic ℤ ((1 : ℝ) / 2) := by
  rw [one_div, ← one_add_one_eq_two]
  exact (isAlgebraic_one.add isAlgebraic_one).inv

-- The root can be irrational. The binary procedure also handles equality at a midpoint.
example : Fast unary binary (trunc (Real.sqrt (1 / 2))) := by
  exact trunc_fast (algebraic_radical (by norm_num) half_alg) (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (by norm_num))

example : Fast unary binary (trunc ((1 : ℝ) / 2)) :=
  trunc_fast half_alg (by norm_num) (by norm_num)

example {l : ℕ} {x y : Fin l × ℕ} (h : requestCode l x = requestCode l y) : x = y :=
  requestCode_inj _ h

-- Only the requested precision and an index enter the machine.
example (V : Fin 2 → Matrix.unitaryGroup (Fin 5 → Bool) ℂ)
    (hv : ∀ i, Algebraic (V i).val) :
    ∃ (m : ℕ) (M : BitTime.Block) (p : Polynomial ℕ)
      (A : Fin m → Matrix.unitaryGroup (Fin 5 → Bool) ℂ)
      (w : Fin 2 → ℕ → List (Fin m)), ∀ i k,
      Nonempty (TM2OutputsInTime M.bundle (requestCode 2 (i, k))
        (some (word m (w i k))) (p.eval k)) ∧
      (∀ u ∈ (w i k).map A, u ∈ CSSGates.five) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((w i k).map A).prod.val - (V i).val‖ < radius k := by
  obtain ⟨m, A, _, _, h⟩ := CSSGates.theorem8_css
  obtain ⟨w, M, p, _, hw⟩ := h V hv
  exact ⟨m, M, p, A, w, fun i k => ⟨(hw i k).1, (hw i k).2.1, (hw i k).2.2.2⟩⟩

variable {Q X Y : Ports} {K H : Alphabet Q} {I J : Type}

-- Two different routings of an identical subcircuit must produce different files.
example (v : Net K J X Y) (i j : X ≃ X) (hne : i ≠ j) {a : K.Symbol → Bits}
    (ha : Function.Injective a) :
    file a (encode (v.wires i (Equiv.refl Y))) ≠
    file a (encode (v.wires j (Equiv.refl Y))) := by
  intro h
  have he := CircuitCode.unique ha h
  simp only [ordered, Tree.wires.injEq, true_and, and_true] at he
  exact hne (portMap_inj he)

example [Finite K.Symbol] (hk : Source K) {W : Target.SetUp Q} (hw : W.Valid)
    (ha : AlgebraicSet W.letters) : Efficient K (Target.alphabet W) :=
  theorem7_algebraic hk hw ha

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

attribute [local instance] PolynomialMachine.prime17

example : Efficient (polynomialAlphabet 17) (polynomialAlphabet 17) :=
  theorem7_installed (source_polynomial 17)

example : Efficient (polynomialAlphabet 17) (Target.alphabet (PrimeGates.presentation 17)) :=
  theorem7_prime (by decide)

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

-- Expand both normalized output guarantees for precisely the same clock.
example [DecidableEq J] {O : Type} [Fintype O] [DecidableEq O]
    {z : Rows H J X Y} {x : LevelReduction.Wire X Q} {f : LevelReduction.Wire Y Q → O}
    {a : O → ℝ} {q ε : ℝ} (h : physicalAccuracy z x f a q ε)
    {Ω : Type} [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω)
    (hp : ∀ i, p.rates i ≤ q) (d : ∀ F, Ω → z.Strategy F)
    (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η < q) (c : PostGate H J) (hc : c.Within η) :
    Entrance.variation (z.law x f p d) a ≤ ε ∧
    Entrance.variation (z.net.noisy c.after (Entrance.density x) f) a ≤ ε :=
  ⟨(h.1 Ω p hp d).2, (h.2 η h₀ h₁ c hc).2⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
