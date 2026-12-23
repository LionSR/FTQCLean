/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Register
import FTQCLean.FT.AharonovBenOr.Density.Universal.Relabel
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Frame

/-!
# Compiling an extended letter to a real target tick

The letter acts on its selected ports. Every unused wire receives
one wait. The bound is independent of the letter and placement.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open PolynomialDensity

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

variable (L : Layout Q X) (C : Ports) [Nonempty C]

local instance bus_live : Nonempty (Script.bus Q C).ports.Carrier :=
  inferInstanceAs (Nonempty C)

def dispatch (e : L.ports ≃ T.arity ⊕ C) :
    Wiring L ((Script.bus Q T.arity).pair (Script.bus Q C)) where
  ports := e.symm
  basis := L.unpack.symm.trans (cut Q e)
  law _ j := by cases j <;> rfl

def send (e : L.ports ≃ T.arity ⊕ C) (u : T.letters) : Program T₁ L L :=
  ((unitary T u).par (hold T (Script.bus Q C))
    (hold_time T (Script.bus Q C)).symm).route (dispatch T L C e) (dispatch T L C e)

def bill : ℕ :=
  let P := hold T (Script.bus Q C)
  let a := Fintype.card T.arity
  (max a a + P.space) + max 1 P.time + (1 + P.size)

theorem send_charge (e : L.ports ≃ T.arity ⊕ C) (u : T.letters) :
    (send T L C e u).charge = bill T C := by
  have hh : (send T L C e u).size = 1 + (hold T (Script.bus Q C)).size := by
    change ([()] ++ (hold T (Script.bus Q C)).net.events).length = 1 + _
    rw [List.length_append]
    rfl
  rw [Program.charge, hh]
  rfl

variable [Fintype X] [DecidableEq X]

def letters (T : SetUp Q) (L : Layout Q X) (C : Ports) :
    Set (Matrix.unitaryGroup X ℂ) :=
  relabel L.unpack.symm '' placements L.ports C T.letters

theorem send_matrix (e : L.ports ≃ T.arity ⊕ C) (u : T.letters) :
    (send T L C e u).Exact (relabel L.unpack.symm (located (cut Q e) u.val)).val := by
  rw [relabel_apply]
  exact ((unitary_matrix T u).par (hold_exact T (Script.bus Q C))
    (hold_time T (Script.bus Q C)).symm).route (dispatch T L C e) (dispatch T L C e)

omit [Nonempty C] in
theorem letters_universal (h : T.Valid) (e : L.ports ≃ T.arity ⊕ C) :
    Universal (letters T L C) := by
  let := h.fan_in
  exact (h.universal.extension e).relabeling _

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
