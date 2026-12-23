/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Gates

/-!
# A complete tick on a register

Every letter of a nonempty register receives a separate occurrence,
including the waits used to align clean reversible computations. An
allocation uses independent blank vertices and a discard uses one
trace per letter.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

class Occupied (L : Layout Σp X) : Prop where
  site : Nonempty L.ports

instance : Occupied (cell p) := ⟨⟨()⟩⟩

instance : Occupied (twoCells p) := ⟨⟨none⟩⟩

instance : Occupied (threeCells p) := ⟨⟨Sum.inr ()⟩⟩

instance [Fintype I] [DecidableEq I] [Nonempty I] : Occupied (registers p I) :=
  ⟨inferInstanceAs (Nonempty I)⟩

instance {L : Layout Σp X} {M : Layout Σp Y} [Occupied L] : Occupied (L.pair M) where
  site := (Occupied.site (L := L)).map Sum.inl

instance [Fintype I] [DecidableEq I] [Nonempty I] {L : Layout Σp X}
    [Occupied L] : Occupied (L.many I) where
  site := (Occupied.site (L := L)).map (fun x => (x, Classical.arbitrary I))

def flatten (L : Layout Σp X) : Wiring L ((cell p).many L.ports) where
  ports := ⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩
  basis := L.unpack.symm
  law _ _ := rfl

def nilView (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (vacuum p) ((vacuum p).many I) := Wiring.noWires _ _

def origin (L : Layout Σp X) : X := L.unpack fun _ => (0 : κ)

def freshState [DecidableEq X] (x : X) : Matrix X Unit ℂ :=
  Matrix.of fun i _ => if i = x then 1 else 0

def report [DecidableEq X] (x : X) : Matrix Unit X ℂ :=
  Matrix.of fun _ j => if x = j then 1 else 0

variable (L : Layout (fieldPorts p) X) [Occupied L]

def broadcast {M : Layout Σp Y} {N : Layout Σp Z} (u : Program G₁ M N) :
    Program.Batch (fun _ : L.ports => u) u.time :=
  letI := Occupied.site (L := L)
  Program.Batch.assemble _ (fun _ => rfl)

def hold : Program G₁ L L :=
  (broadcast L (single .idle)).program.route (flatten L) (flatten L)

def load : Program G₁ ∅ₚ L :=
  (broadcast L (blank p)).program.route (nilView p L.ports) (flatten L)

def unload : Program G₁ L ∅ₚ :=
  (broadcast L (drop p)).program.route (flatten L) (nilView p L.ports)

theorem hold_time : (hold L).time = 1 := (broadcast L (single .idle)).time

theorem load_time : (load L).time = 1 := (broadcast L (blank p)).time

theorem unload_time : (unload L).time = 1 := (broadcast L (drop p)).time

theorem hold_exact [DecidableEq X] : (hold L).Exact 1 := by
  intro T h
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  rw [(broadcast L (single .idle)).exact_all (fun _ => idle_matrix) _ ha,
    Matrix.piKron_one, Matrix.submatrix_one_equiv]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
