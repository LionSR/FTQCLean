/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.BasisGeneral
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.InputSeparation

/-!
# The repeated input and physical output threshold

Exercise both public statements, the source-name normalization
on a mixed operation, and a negative control distinguishing the
loader from a coherent quantum encoding.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame PhysicalClock
open TwoBlockSumBoundary.PolynomialFrame.Thirteen PolynomialMachine

attribute [local instance] Thirteen.prime
attribute [local irreducible] SignedClock.limit
local instance testBasisPositions : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁₇" => fieldPorts 17

example : sourceLoader.Writes comparison 1 :=
  frame.full_writes Thirteen.positive Thirteen.radius Thirteen.single

example : sourceDecoder.Correct comparison 1 :=
  frame.full_correct Thirteen.positive Thirteen.radius Thirteen.single

example : sourceDecoder.vote = Reader.voteRow (positionsOf (Fin 13)) (Q := fieldPorts 17)
    (0 : ZMod 17) := rfl

example : frame.physicalLoader.net.ideal.map
    (freshState (fun _ : Fin 13 => (0 : ZMod 17)) *
      (freshState (fun _ : Fin 13 => (1 : ZMod 17)))ᴴ) ≠
    frame.encodeWord * (freshState (0 : ZMod 17) * (freshState (1 : ZMod 17))ᴴ) *
      frame.encodeWordᴴ :=
  frame.loader_not_quantum (zero_ne_one : (0 : ZMod 17) ≠ 1)

example (a : Wire A Q₁₇) (i : A) (j k : Fin 13) :
    Entrance.repetition (positionsOf (Fin 13)) 2 a ((i, j), k) = a i := rfl

example (r : ℕ) :
    Fintype.card (region (positionsOf (Fin 13)) r A) = Fintype.card A * 13 ^ r := by
  rw [Entrance.region_count]
  change _ * Fintype.card (Fin 13) ^ r = _
  rw [Fintype.card_fin]

private def twoPorts : side one one ≃ two where
  toFun := Sum.elim (fun _ => none) some
  invFun := fun | none => .inl () | some x => .inr x
  left_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl
  right_inv := by rintro (_ | ⟨⟩) <;> rfl

private def retire : Net G₁ Unit two one :=
  let v := Net.gate (G := G₁) ()
  let turn := (v (.inr (.fourier 1))).both (v (.inl ⟨false, .idle⟩))
  let entangle := (v (.inl ⟨true, .plus⟩)).wires twoPorts twoPorts
  let take := ((v (.inl ⟨false, .idle⟩)).both (v (.inr .discard))).wires
    (Equiv.refl (side one one)) (padRight one)
  ((turn.wires twoPorts.symm (Equiv.refl _)).thenDo entangle).thenDo take

private theorem scheduled : retire.Timed :=
  ⟨⟨⟨trivial, trivial, rfl⟩, trivial⟩, trivial, trivial, rfl⟩

example : ¬ retire.Numbered := by
  intro h
  have he : ([(), (), (), (), ()] : List Unit).Nodup := h.once
  exact (by decide : ¬ ([(), (), (), (), ()] : List Unit).Nodup) he

example : (Entrance.canonical retire).Numbered ∧ (Entrance.canonical retire).Timed ∧
    (Entrance.canonical retire).ideal = retire.ideal ∧
    (Entrance.canonical retire).events.length = 5 :=
  ⟨Entrance.canonical_numbered _, (Entrance.canonical_timed _).mpr scheduled,
    Entrance.canonical_ideal _, Entrance.canonical_length _⟩

variable [Nonempty A] [Nonempty B]

example (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := depth 1 (Entrance.volume u) ε
    0 < sourceRate ∧
    ∃ ho : Entrance.Bounds sourceBook sourceLoader sourceDecoder
      frame.machineTime synchronized.capacity 1 ε r z,
      Fintype.card (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z) =
        (Entrance.executed sourceBook sourceLoader sourceDecoder r z).events.length ∧
      ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
        (g : LevelReduction.Wire B (fieldPorts 17) → O),
        ∀ η : ℝ, 0 ≤ η → η < sourceRate →
        ∀ d : ∀ F : Finset (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z),
          Entrance.Joint sourceBook sourceLoader sourceDecoder r z ho.timed F,
        let out := independent η fun F =>
          Entrance.conditional sourceBook sourceLoader sourceDecoder r z ho.timed a g F (d F)
        IsProbDist out ∧ statDist out (Entrance.expected u a g) ≤ ε :=
  theorem12_polynomial u ht hε

example (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := SignedClock.depth 1 (Entrance.volume u) ε
    0 < sourceLimit ∧
    Entrance.Bounds sourceBook sourceLoader sourceDecoder frame.machineTime
      synchronized.capacity 1 (min (ε / 2) (1 / 2)) r z ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Numbered ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Timed ∧
    ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
      (g : LevelReduction.Wire B (fieldPorts 17) → O),
      ∀ η : ℝ, 0 ≤ η → η < sourceLimit →
      ∀ d : PostGate (polynomialAlphabet 17)
        (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z),
        d.Within η →
        let out := Entrance.measured sourceBook sourceLoader sourceDecoder r z a g d.after
        IsProbDist out ∧ statDist out (Entrance.expected u a g) ≤ ε :=
  theorem13_polynomial u ht hε

end

end FTQCLean.AharonovBenOr.LevelReduction
