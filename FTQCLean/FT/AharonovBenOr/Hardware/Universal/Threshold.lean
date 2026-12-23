/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Overhead

/-!
# Thresholds between finite local dimensions

Universal compilation for targets of any finite local dimension, for the field of 17 elements and
for qubits.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

/-!
## Universal noisy hardware at the field-17 local dimension

The target, source and protected alphabets can all be different. The
source does not need universality. The target needs precisely its given
letters, blanks, discards and single-wire waits.
-/

section

theorem polynomial_bounded (p : ℕ) [Fact p.Prime] :
    (polynomialAlphabet p).Bounded 3 := by
  intro g
  refine ⟨?_, polynomial_small p g⟩
  rcases g with ⟨_ | _, _⟩ | g
  · change 0 < max (Fintype.card Unit) (Fintype.card Unit)
    decide
  · change 0 < max (Fintype.card (Option Unit)) (Fintype.card (Option Unit))
    decide
  change 0 < max (Fintype.card (Extra.input g)) (Fintype.card (Extra.output g))
  have h₁ : 0 < Fintype.card LevelReduction.one := by decide
  have h₃ : 0 < Fintype.card three := by decide
  cases g
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_left h₃
  · exact lt_max_of_lt_right h₁
  · exact lt_max_of_lt_left h₁

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

local instance ug27Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem universal_field (T : Target.SetUp (fieldPorts 17)) (h : T.Valid) :
    ∃ Y : Backend G₁ (Target.alphabet T) sourceLimit, 0 < Y.threshold ∧
      ∀ b : ℕ, ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet (fieldPorts 17), K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet T) I
        (LevelReduction.region Sites r A) (LevelReduction.region Sites r B)),
        Entrance.Compiled u z (Entrance.repetition Sites r) (sourceDecoder.ballot r B)
          w d (Fintype.card Sites) Count Period Storage
          1 Y.slots Y.ticks Y.width Y.threshold ε := by
  obtain ⟨Y⟩ := Backend.exists_of_valid h (polynomial_bounded 17) sourceLimit_pos
  refine ⟨Y, Y.positive sourceLimit_pos, fun b => ?_⟩
  obtain ⟨_, _, w, d, hw, hs⟩ := universal_source b
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨I, v, r, hv⟩ := hs _ hk J A B u ht ε he
  let z := Entrance.physical sourceBook sourceLoader sourceDecoder r v
  let : DecidableEq (Y.compiler.expand z).Live := Classical.typeDecidableEq _
  exact ⟨r, Ports.of (Y.compiler.expand z).Live, Y.execute z, hv.deploy Y sourceLimit_pos⟩

end Thirteen

end

section

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

/-!
## Aharonov–Ben-Or compilation between finite local dimensions

The source, the code and the target may all use different alphabets.
The hardware compiler and threshold precede the input dimension,
source gates, circuit, accuracy and all local replacement channels.
-/

section

local instance dx1952Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem universal_registers {T F : Ports} [Nonempty F]
    (W : Target.SetUp T) (h : W.Valid) (g : Adapter (fieldPorts 17) (words F T)) :
    ∃ Y : Backend (g.gates G₁) (Target.alphabet W) sourceLimit, 0 < Y.threshold ∧
      ∀ (X E : Ports) [Nonempty E] (a : Adapter X (words E Q₁)) (b : ℕ),
      ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet W) I
        (grid (LevelReduction.region Sites r (grid A E)) F)
        (grid (LevelReduction.region Sites r (grid B E)) F)),
        Entrance.Compiled u z (g.load ∘ Entrance.repetition Sites r ∘ a.load)
          (a.read ∘ sourceDecoder.ballot r (grid B E) ∘ g.read)
          w d (Fintype.card Sites) Count Period Storage
          (Fintype.card E * Fintype.card F) Y.slots Y.ticks
          (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨Y⟩ := Backend.exists_of_valid h (g.bounded (polynomial_bounded 17)) sourceLimit_pos
  refine ⟨Y, Y.positive sourceLimit_pos, ?_⟩
  intro X E _ a b
  obtain ⟨_, _, w, d, hw, hs⟩ := universal_source (b * Fintype.card E)
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨I, v, r, hv⟩ := hs _ (a.bounded hk) J _ _ (a.expand u) ((a.timed u).mpr ht) ε he
  let z := g.expand (Entrance.physical sourceBook sourceLoader sourceDecoder r v)
  let : DecidableEq (Y.compiler.expand z).Live := Classical.typeDecidableEq _
  refine ⟨r, Ports.of (Y.compiler.expand z).Live, Y.execute z, ?_⟩
  exact hv.deploy_digits (c := polynomialCoding frame positive radius)
    (frame.full_rule positive radius Thirteen.single) (frame.polynomial_margin positive radius)
    (frame.full_writes positive radius Thirteen.single)
    (frame.full_correct positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single) (polynomial_complete _) he Y

end

/-!
## Universal targets of any finite local dimension

Both register embeddings are constructed. The input convention here
is deterministic digit preparation, with the repeated-bit convention
given separately for qubits.
-/

section

local instance dx2095Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem indicator_adapter (X T : Ports) [Nonempty X] (ht : Nontrivial T) :
    Nonempty (Adapter X (words X T)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨u, v, h⟩ := ht.exists_pair_ne
  refine ⟨⟨⟨fun y i => if i = y then u else v, ?_⟩, x⟩⟩
  intro y z he
  by_contra hn
  have hi := congrFun he y
  change (if y = y then u else v) = (if y = z then u else v) at hi
  rw [ite_eq_left rfl, ite_eq_right hn] at hi
  exact h hi

theorem theorem14_finite {T : Ports} (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (q : ℝ), 0 < q ∧
      ∀ (X : Ports) [Nonempty X], ∃ a : Adapter X (words X Q₁),
      ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet W) I
        (grid (LevelReduction.region Sites r (grid A X)) Q₁)
        (grid (LevelReduction.region Sites r (grid B X)) Q₁)),
        z.Numbered ∧ z.Timed ∧ C.Holds u z u.space ε ∧
        ∀ (x : LevelReduction.Wire A X) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B X → O),
          z.LocalOutput (g.load (Entrance.repetition Sites r (a.load x)))
            (f ∘ a.read ∘ sourceDecoder.ballot r (grid B X) ∘ g.read)
            (Entrance.expected u x f) q (ε / 2) := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hw.alphabet_size
  obtain ⟨Y, hy, hs⟩ := universal_registers W hw g
  refine ⟨g, Y.threshold, hy, ?_⟩
  intro X _
  obtain ⟨a⟩ := indicator_adapter X (fieldPorts 17) hd
  refine ⟨a, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs X X a b
  let l := Fintype.card X * (Fintype.card (fieldPorts 17) * Y.width)
  refine ⟨(Entrance.charges w d Storage Period Count l Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.numbered, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩

end

end Thirteen

end

namespace Thirteen

attribute [local instance] prime

/-!
## A 17-symbol register on five qubits

Field elements 0 and 1 use constant bit strings. This makes the basis
input literal repetition of each bit, including the dimension change.
All other field elements use their ordinary five low-order bits.
-/

abbrev bit : Ports := Ports.of Bool

abbrev five : Ports := Ports.of (Fin 5)

def digit (x : Bool) : ZMod 17 := if x then 1 else 0

def liftBit : Adapter bit (words LevelReduction.one (fieldPorts 17)) where
  embed := ⟨fun x _ => digit x, by
    intro x y h
    have e := congrFun h ()
    cases x <;> cases y
    · rfl
    · exact absurd e (by decide : (0 : ZMod 17) ≠ 1)
    · exact absurd e (by decide : (1 : ZMod 17) ≠ 0)
    rfl⟩
  fallback := false

def asNat (x : ZMod 17) : ℕ := if x = 1 then 2 ^ 5 - 1 else x.val

theorem asNat_lt (x : ZMod 17) : asNat x < 2 ^ 5 := by
  have h := x.val_lt
  unfold asNat
  split <;> omega

theorem asNat_injective : Function.Injective asNat := by
  intro x y h
  have hx := x.val_lt
  have hy := y.val_lt
  unfold asNat at h
  split at h <;> split at h
  · exact Eq.trans ‹x = 1› (Eq.symm ‹y = 1›)
  · omega
  · omega
  exact ZMod.val_injective _ h

def bitPattern (x : ZMod 17) (i : Fin 5) := (asNat x).testBit i.val

theorem bitPattern_injective : Function.Injective bitPattern := by
  intro x y h
  apply asNat_injective
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · exact congrFun h ⟨i, hi⟩
  have hp : 2 ^ 5 ≤ (2 : ℕ) ^ i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((asNat_lt x).trans_le hp),
    Nat.testBit_lt_two_pow ((asNat_lt y).trans_le hp)]

def panel : Adapter (fieldPorts 17) (words five bit) where
  embed := ⟨bitPattern, bitPattern_injective⟩
  fallback := (0 : ZMod 17)

theorem panel_digit (x : Bool) (i : Fin 5) : bitPattern (digit x) i = x := by
  cases x
  · change Nat.testBit 0 i.val = false
    exact Nat.zero_testBit _
  change Nat.testBit (2 ^ 5 - 1) i.val = true
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt]

/-!
## Supplying the hardware with repeated raw bits

At depth r the panel receives five times thirteen to the power r
copies of each input bit. Every supplied letter is an ordinary bit.
-/

section

local notation "Sites" => positionsOf (Fin 13)
local notation "U" => LevelReduction.one

def bundle (r : ℕ) (A : Ports) : Ports :=
  grid (LevelReduction.region Sites r (grid A U)) five

theorem bundle_card (r : ℕ) (A : Ports) :
    Fintype.card (bundle r A) = Fintype.card A * (13 ^ r * 5) := by
  rw [bundle, grid_card, Entrance.region_count, grid_card,
    show Fintype.card U = 1 by decide, show Fintype.card five = 5 by decide,
    show Fintype.card Sites = 13 by decide, Nat.mul_one, Nat.mul_assoc]

def supply (r : ℕ) {A : Ports} (x : LevelReduction.Wire A bit) :
    LevelReduction.Wire (bundle r A) bit :=
  Entrance.duplicate (Entrance.repetition Sites r (Entrance.duplicate (S := U) x))

def tallyBits (r : ℕ) (B : Ports) :
    LevelReduction.Wire (bundle r B) bit → LevelReduction.Wire B bit :=
  liftBit.read ∘ sourceDecoder.ballot r (grid B U) ∘ panel.read

theorem digit_repetition (r : ℕ) {A : Ports} (x : LevelReduction.Wire A bit) :
    Entrance.repetition Sites r (Q := fieldPorts 17) (digit ∘ x) =
      digit ∘ Entrance.repetition Sites r x := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (Entrance.duplicate (S := Sites) x)

theorem supply_eq (r : ℕ) (A : Ports) :
    (panel.load ∘ Entrance.repetition Sites r ∘ liftBit.load) =
      supply (A := A) r := by
  funext x i
  let y : LevelReduction.Wire (grid A U) bit := Entrance.duplicate x
  change bitPattern (Entrance.repetition Sites r (Q := fieldPorts 17) (digit ∘ y) i.1) i.2 =
    Entrance.repetition Sites r y i.1
  rw [digit_repetition]
  exact panel_digit _ _

end

end Thirteen

section

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

/-!
## Universal compilation from mixed qubit gates to noisy qubit hardware

The circuit runs on raw repeated input bits. The fixed hardware
substitution and its positive rate are independent of the source
alphabet, including its arity bound.
-/

section

local instance dx1222Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

local instance dx26one : Nonempty LevelReduction.one.Carrier :=
  inferInstanceAs (Nonempty Unit)

local instance dx26five : Nonempty five.Carrier := inferInstanceAs (Nonempty (Fin 5))

theorem universal_qubits (W : Target.SetUp bit) (h : W.Valid) :
    ∃ Y : Backend (panel.gates G₁) (Target.alphabet W) sourceLimit, 0 < Y.threshold ∧
      ∀ b : ℕ, ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet W) I (bundle r A) (bundle r B)),
        Entrance.Compiled u z (supply r) (tallyBits r B)
          w d 13 Count Period Storage 5 Y.slots Y.ticks (5 * Y.width) Y.threshold ε := by
  obtain ⟨Y, hy, hall⟩ := universal_registers W h panel
  refine ⟨Y, hy, fun b => ?_⟩
  obtain ⟨w, d, hw, hs⟩ := hall bit LevelReduction.one liftBit b
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hs K hk J A B u ht ε he
  rw [supply_eq, show Fintype.card LevelReduction.one = 1 by decide,
    show Fintype.card five = 5 by decide, show Fintype.card Sites = 13 by decide,
    Nat.one_mul, Nat.one_mul] at hz
  exact ⟨r, I, z, hz⟩

end

/-!
## Theorem 14 for timed qubit circuits

The target chooses just one positive threshold. The source chooses
three polynomial overheads. The circuit and its depth work for all
inputs, classical postprocessing and admissible noise simultaneously.
The first statement allows bounded mixed sources. The second gives
the input-qubit space bound for a Definition 19 source with waits.
The last bound uses the unhalved distance of footnote 3 on page 1223.
-/

section

local instance dx2173Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem theorem14_mixed (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet W) I (bundle r A) (bundle r B)),
        z.Numbered ∧ z.Timed ∧ C.Holds u z u.space ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
          z.LocalOutput (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q (ε / 2) := by
  obtain ⟨Y, hy, hs⟩ := universal_qubits W hw
  refine ⟨Y.threshold, hy, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs b
  refine ⟨(Entrance.charges w d Storage Period Count (5 * Y.width) Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.numbered, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩

theorem theorem14_qubits (K W : Target.SetUp bit) (hk : K.Valid) (hw : W.Valid) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet W) I (bundle r A) (bundle r B)),
        z.Numbered ∧ z.Timed ∧ C.Holds u z (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
        ∀ η : ℝ, 0 ≤ η → η < q →
        ∀ d : PostGate (Target.alphabet W) I, d.Within η →
          let out := z.noisy d.after (Entrance.density (supply r x)) (f ∘ tallyBits r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨q, hq, hs⟩ := theorem14_mixed W hw
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f η hη h d hd
  obtain ⟨ho, hδ⟩ := hz x O f η hη h d.after (hd.close hη)
  exact ⟨ho, Entrance.variation_le hδ⟩

end

end Thirteen

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
