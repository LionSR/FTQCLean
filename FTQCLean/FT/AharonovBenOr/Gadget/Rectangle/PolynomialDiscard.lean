/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialAlphabet
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialFieldSchedule
import FTQCLean.FT.AharonovBenOr.Network.Induction.UniformLine

/-!
# Protected qudit disposal over the physical alphabet

The entire block is traced out by one simultaneous line. The two
leading passes align its duration with the field gates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

namespace RecoveryCircuit

local instance rndisInst1 : IsEmpty LevelReduction.start.Carrier := ⟨fun e => Empty.elim e⟩

variable [Nonempty I] {f} {hp : 0 < f.degree} {n m : ℕ}
    (u : f.RecoveryCircuit hp (Extra.alphabet p) n) (e : Packing I n m)

local instance rndisInst2 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

def discardLine (p : ℕ) [Fact p.Prime] :
    Stage (polynomialAlphabet p) m Γi (width false) LevelReduction.start :=
  lineOf (G := polynomialAlphabet p) (Sum.inr Extra.discard) (gateSlot e)

theorem discard_tick (p : ℕ) [Fact p.Prime] : Tick (gateSlot e) (discardLine e p) :=
  line_tick (G := polynomialAlphabet p) (Sum.inr Extra.discard) (gateSlot e)

def disposal : Stage (polynomialAlphabet p) m Γi one LevelReduction.start :=
  (u.copyBank e false false).thenDo ((u.copyBank e true false).thenDo (discardLine e p))

theorem discard_assembly (hk : 0 < f.budget) :
    f.Assembly hp hk (traceWord Σp one) (u.disposal e) :=
  .discard (u.copy_wired e false false) (u.copy_wired e true false) (discardLine e p)

theorem discard_once : (u.disposal e).events.Nodup := u.tick_once e (discard_tick e p)

theorem discard_timed : (u.disposal e).Timed :=
  ⟨(u.copy_cost e false false).1, (u.copy_cost e true false).1, (discard_tick e p).timed⟩

theorem discard_ticks : (u.disposal e).ticks = u.net.ticks + (u.net.ticks + 1) :=
  congrArg₂ Nat.add (u.copy_cost e false false).2.1
    (congrArg₂ Nat.add (u.copy_cost e true false).2.1 (discard_tick e p).ticks)

theorem discard_space : (u.disposal e).space = max u.net.space (Fintype.card I) := by
  have h1 : Fintype.card (width false) = 1 := Fintype.card_unit
  have h0 : Fintype.card LevelReduction.start = 0 := Fintype.card_empty
  change max (u.copyBank e false false).space
    (max (u.copyBank e true false).space (discardLine e p).space) = _
  rw [(u.copy_cost e false false).2.2.1, (u.copy_cost e true false).2.2.1,
    (discard_tick e p).space, h1, h0, max_eq_left (by decide : (0 : ℕ) ≤ 1), one_mul,
    mul_one, ← max_assoc, max_self]
  rfl

end RecoveryCircuit

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
