/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Timed

/-!
# One synthesis program serves every target and tolerance

A valid finite input determines a list of addresses by primitive
recursion. Its assembled program has a diamond error guarantee
for every target represented by the same input.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open PolynomialDensity FinitePrecision

variable {Q : Ports} {G : Alphabet Q} {X : Type} [Fintype X] [DecidableEq X]
  {L : Layout Q X} {S : Set (Matrix.unitaryGroup X ℂ)} {w k d : ℕ} {ε : ℝ}

local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

namespace Builder

variable (B : Builder G L S w)

theorem addresses : Primrec (emit B.q B.on) := emit_primrec _ _

theorem valid [Nonempty X] (V : Un) (ε : ℝ) :
    ∃ p : Tape B.m B.d, p.1 = request ε ∧ ValidFor B.q B.e B.g V p :=
  valid_for _ _ _ _ _

theorem diamond [Nonempty X] {V : Un} {p : Tape B.m B.d}
    (hp : ValidFor B.q B.e B.g V p) :
    Diamond ((B.compile p).channel.map - (KrausFamily.single V.val).map)
      (2 * FinitePrecision.radius p.1) := by
  obtain ⟨z, hz, he⟩ := B.book.correct B.ready hp
  rw [compile, (B.assemble_line _).unitary_channel]
  exact Diamond.of_phase _ _ hz he.le

def degree := 3 * B.q.fan + 1

def charge := multiplier B.q.baseline B.degree

theorem charge_pos : 0 < B.charge := Nat.succ_pos _

theorem cost {p : Tape B.m B.d} (hk : p.1 = request ε) :
    (B.compile p).Within w (budget (w * B.charge) B.degree ε) := by
  have hl := emit_length B.ready B.A B.on p
  rw [List.length_map, hk] at hl
  have ht := (Nat.succ_le_succ hl).trans (request_length B.q.baseline B.degree ε)
  have hc := B.assemble_cost (emit B.q B.on p)
  rw [budget, Nat.mul_assoc]
  exact ⟨hc.space, hc.time.trans (Nat.mul_le_mul_left _ ht),
    hc.size.trans (Nat.mul_le_mul_left _ ht)⟩

theorem correct [Nonempty X] {V : Un} {p : Tape B.m B.d} (hε : 0 < ε)
    (hk : p.1 = request ε) (hp : ValidFor B.q B.e B.g V p) :
    (B.compile p).Within w (budget (w * B.charge) B.degree ε) ∧
      Diamond ((B.compile p).channel.map - (KrausFamily.single V.val).map) ε :=
  ⟨B.cost hk, (B.diamond hp).mono (by rw [hk]; exact request_bound hε)⟩

end Builder

end

end FTQCLean.AharonovBenOr.LevelReduction.Program
