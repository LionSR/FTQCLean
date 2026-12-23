/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Stochastic
import FTQCLean.FT.AharonovBenOr.Network.Release.MixedSource
import FTQCLean.FT.AharonovBenOr.Network.Response.Independent

/-!
# A source containing a mixed-state intermediate

Prepare two cells, apply a Fourier gate and a SUM, discard the
target and continue on the control. The discard rules out the
older pure-source route.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open TwoBlockSumBoundary.PolynomialFrame.Thirteen PolynomialMachine

attribute [local instance] Thirteen.prime

local notation "Q₁₇" => fieldPorts 17
local notation "G₁" => polynomialAlphabet 17

private def twoPorts : side one one ≃ two where
  toFun := Sum.elim (fun _ => none) some
  invFun := fun | none => .inl () | some x => .inr x
  left_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl
  right_inv := by rintro (_ | ⟨⟩) <;> rfl

private def bellHalf : Net G₁ (Fin 8) start one :=
  let vertex := fun j : Fin 8 => Net.gate (G := G₁) j
  let load := ((vertex 0 (.inr .blank)).both (vertex 1 (.inr .blank))).wires
    (padRight start) (Equiv.refl (side one one))
  let turn := (vertex 2 (.inr (.fourier 1))).both (vertex 3 (.inl ⟨false, .idle⟩))
  let entangle := (vertex 4 (.inl ⟨true, .plus⟩)).wires twoPorts twoPorts
  let take := ((vertex 5 (.inl ⟨false, .idle⟩)).both (vertex 6 (.inr .discard))).wires
    (Equiv.refl (side one one)) (padRight one)
  (((load.thenDo turn).thenDo entangle).thenDo take).thenDo (vertex 7 (.inl ⟨false, .shift 1⟩))

private theorem numbered : bellHalf.Numbered := by
  constructor
  · change ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Nodup
    decide
  intro j
  change j ∈ [0, 1, 2, 3, 4, 5, 6, 7]
  fin_cases j <;> decide

private theorem scheduled : bellHalf.Timed :=
  ⟨⟨⟨⟨⟨trivial, trivial, rfl⟩, trivial, trivial, rfl⟩, trivial⟩, trivial, trivial, rfl⟩, trivial⟩

example : ¬ bellHalf.Simple := by
  intro h
  have he : (fun _ : Unit => (0 : ZMod 17)) ≠ fun _ => 1 :=
    fun h₁ => zero_ne_one (congrFun h₁ ())
  exact trace_not_line (Q := Q₁₇) (A := one) _ _ he h.1.2.2

example : Retainable bellHalf := polynomial_retainable bellHalf

example {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 bellHalf.events.length ε
    recipes.Accurate comparison r bellHalf (fun x => x ()) Thirteen.rate ε :=
  (Thirteen.stochastic_threshold bellHalf numbered scheduled (fun x => x ()) hε).2.2.2

example {J O : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (v : Net G₁ J start B) (hn : v.Numbered) (ht : v.Timed)
    (read : Wire B Q₁₇ → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    recipes.Overhead frame.machineTime scripts.capacity 1 ε r v ∧
      Fintype.card (recipes.Occurrence r v) = (recipes.compile r v).events.length ∧
      recipes.Accurate comparison r v read Thirteen.rate ε :=
  (Thirteen.stochastic_threshold v hn ht read hε).2

example {J O : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (v : Net G₁ J start B) (hn : v.Numbered) (ht : v.Timed) (read : Wire B Q₁₇ → O)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) (hr : η < Thirteen.rate) :
    let r := depth 1 v.events.length ε
    ∀ d : Finset (recipes.Occurrence r v) → PostGate G₁ (sites scripts.slots r J),
      statDist (recipes.after_law comparison r v read η d) (v.expected read) ≤ ε := by
  intro r d
  have h := (Thirteen.stochastic_threshold v hn ht read hε).2.2.2
  have he : recipes.Accurate comparison r v read Thirteen.rate ε := h
  exact (he.after hη (hr.le.trans (cap_le_one _ _)) hr.le d).2

end

end FTQCLean.AharonovBenOr.LevelReduction
