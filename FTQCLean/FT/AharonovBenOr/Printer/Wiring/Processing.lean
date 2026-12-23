/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Words
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Requests

/-!
# Polynomial-time initialization and final decoding of the complete machine
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime jrjoint2321Inst1 jrjoint34one jrjoint34five
attribute [local irreducible] SignedClock.limit

open CircuitCode Turing FinitePrecision.BitTime

local notation "U" => LevelReduction.one
local notation "Sites" => positionsOf (Fin 13)
local notation "Q₁" => fieldPorts 17

variable {E : Type} (c : ℕ) (a : E → Bits)

def before (p : Request E × Bits) := prepareWord (levels c p.1) p.2

def after (p : Request E × Bits) := recoverWord (levels c p.1) p.2

theorem before_fast : Fast (payload a) (lists flag) (before (E := E) c) := by
  have hl : Fast (payload a) (lists flag) Prod.snd := Fast.snd
  have h := (height_fast a c).comp (Fast.fst (b := lists flag))
  have hf := (broadcast_fast flag (Fintype.card U)).comp hl
  have hr := broadcast_levels_fast (Fintype.card Sites) Fintype.card_pos hf h
    (payload_bound a c)
  exact (broadcast_fast flag (Fintype.card five)).comp hr

theorem after_fast : Fast (payload a) (lists flag) (after (E := E) c) := by
  let e := Fintype.equivFin Q₁
  have hl : Fast (payload a) (lists flag) Prod.snd := Fast.snd
  have h := (height_fast a c).comp (Fast.fst (b := lists flag))
  have hf := (groups_fast five flag_tests (symbol e) panel.report false).comp hl
  have hr := ballot_fast sourceDecoder (0 : ZMod 17) e hf h
  exact (groups_fast U (symbol_tests e) flag liftBit.report (0 : ZMod 17)).comp hr

variable {K : Alphabet bit} {A B : Ports}

theorem before_exact (u : Net K J A B) (k : ℕ) (x : LevelReduction.Wire A bit) :
    let r := rounds c k u.events.length
    before c (query u k, logicalWord x) = hardwareWord r (supply r x) := by
  dsimp only [before]
  rw [levels_query, prepare_word]

theorem after_exact (u : Net K J A B) (k : ℕ)
    (x : LevelReduction.Wire (bundle (rounds c k u.events.length) B) bit) :
    after c (query u k, hardwareWord _ x) =
      logicalWord (tallyBits (rounds c k u.events.length) B x) := by
  dsimp only [after]
  rw [levels_query, recover_word]

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
