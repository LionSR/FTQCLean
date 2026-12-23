/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Clock
import FTQCLean.FT.AharonovBenOr.Network.Channel.UnitaryDiamond

/-!
# Finite gate addresses with fixed physical implementations

The only nonuniform data are a constant instruction table and
the constants in the approximation algorithm. Assembly uses
one fixed program per address and an initial identity.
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

structure Builder (G : Alphabet Q) (L : Layout Q X) (S : Set Un) (w : ℕ) where
  m : ℕ
  d : ℕ
  e : Fin d ≃ X
  q : Data (Fin m) d
  g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ
  A : Fin m → Un
  on : Fin m → Bool
  ready : Ready q g
  book : Addresses S e g A on
  empty : Program G L L
  cell : Fin m → Program G L L
  initial : empty.Line (1 : Mat)
  realize : ∀ i, (cell i).Line (A i).val
  initial_cost : empty.Within w w
  cell_cost : ∀ i, (cell i).Within w w

theorem build_synthesizer [Nonempty X] (hs : Universal S)
    (h : ∀ V ∈ insert (1 : Un) S, ∃ P : Program G L L, P.Line V.val ∧ P.Within w w) :
    Nonempty (Builder G L S w) := by
  let e := (Fintype.equivFin X).symm
  obtain ⟨m, q, g, A, on, hq, ha⟩ := install hs e
  have hv (i) : A i ∈ insert 1 S := by
    cases h : on i with
    | true => exact .inr (ha.active _ h)
    | false => exact .inl (ha.idle _ h)
  choose P hp ht using fun i => h (A i) (hv i)
  obtain ⟨R, hr, hrw⟩ := h _ (Set.mem_insert _ _)
  exact ⟨⟨m, _, e, q, g, A, on, hq, ha, R, P, hr, hp, hrw, ht⟩⟩

namespace Builder

variable (B : Builder G L S w)

def assemble : List (Fin B.m) → Program G L L
  | [] => B.empty
  | i :: u => (assemble u).seq (B.cell i)

def compile (p : Tape B.m B.d) := B.assemble (emit B.q B.on p)

theorem assemble_line (u : List (Fin B.m)) :
    (B.assemble u).Line (u.map B.A).prod.val := by
  induction u with
  | nil => exact B.initial
  | cons i u ih => exact ih.seq (B.realize i)

theorem assemble_cost (u : List (Fin B.m)) :
    (B.assemble u).Within w (w * (u.length + 1)) := by
  induction u with
  | nil => simpa only [assemble, List.length_nil, zero_add, mul_one] using B.initial_cost
  | cons i u ih =>
    rw [List.length_cons, Nat.mul_succ]
    exact ih.seq (B.cell_cost i)

end Builder

end

end FTQCLean.AharonovBenOr.LevelReduction.Program
