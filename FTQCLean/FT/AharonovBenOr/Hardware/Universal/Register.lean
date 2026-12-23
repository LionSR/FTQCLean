/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Vertex

/-!
# One physical tick on every wire of the target bus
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

def flatten (L : Layout Q X) : Wiring L ((Layout.atom Q).many L.ports) where
  ports := ⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩
  basis := L.unpack.symm
  law _ _ := rfl

def nilView (Q : Ports) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (Layout.nil Q) ((Layout.nil Q).many I) := Wiring.noWires _ _

def origin (L : Layout Q X) : X := L.unpack fun _ => T.blank

variable (L : Layout Q X) [Nonempty L.ports]

def broadcast {M : Layout Q Y} {N : Layout Q Z} (u : Program T₁ M N) :
    Program.Batch (fun _ : L.ports => u) u.time :=
  Program.Batch.assemble _ (fun _ => rfl)

def hold : Program T₁ L L :=
  (broadcast T L (waiting T)).program.route (flatten L) (flatten L)

def load : Program T₁ Vacuum L :=
  (broadcast T L (blank T)).program.route (nilView Q L.ports) (flatten L)

def unload : Program T₁ L Vacuum :=
  (broadcast T L (drop T)).program.route (flatten L) (nilView Q L.ports)

theorem hold_time : (hold T L).time = 1 := (broadcast T L (waiting T)).time

theorem load_time : (load T L).time = 1 := (broadcast T L (blank T)).time

theorem unload_time : (unload T L).time = 1 := (broadcast T L (drop T)).time

theorem hold_exact [DecidableEq X] : (hold T L).Exact 1 := by
  intro M h
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  rw [(broadcast T L (waiting T)).exact_all (fun _ => idle_matrix T) _ ha,
    Matrix.piKron_one, Matrix.submatrix_one_equiv]

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
