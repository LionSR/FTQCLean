/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Hardware
import FTQCLean.FT.AharonovBenOr.Network.Induction.Vertex
import FTQCLean.FT.AharonovBenOr.Network.Induction.Layouts

/-!
# Native vertices at the actual wire labels

The matrix for each gate in the chosen Boolean layout is obtained
by applying the inverse indexing change to the installed operation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

open LevelReduction

variable {X : Type} [Fintype X] [DecidableEq X]

theorem expose (L : Layout bit X) (u : Matrix.unitaryGroup X ℂ) :
    (relabel L.unpack u).val.submatrix L.unpack.symm L.unpack.symm = u.val := by
  rw [relabel_apply, Matrix.submatrix_submatrix]
  simp

def single (g : Unary) : Program alphabet cell cell :=
  Program.vertex (G := alphabet) (Gate.single g) cell.unpack cell.unpack

def double (g : Binary) : Program alphabet duo duo :=
  Program.vertex (G := alphabet) (Gate.pair g) duo.unpack duo.unpack

def product : Program alphabet triple triple :=
  Program.vertex (G := alphabet) Gate.toffoli triple.unpack triple.unpack

theorem single_exact (g : Unary) : (single g).Exact (unary g).val := by
  have h := Program.vertex_exact (G := alphabet) (Gate.single g) cell.unpack cell.unpack
    (relabel cell.unpack (unary g)).val rfl
  exact fun _ ht => (h _ ht).trans (expose cell (unary g))

theorem double_exact (g : Binary) : (double g).Exact (binary g).val := by
  have h := Program.vertex_exact (G := alphabet) (Gate.pair g) duo.unpack duo.unpack
    (relabel duo.unpack (binary g)).val rfl
  exact fun _ ht => (h _ ht).trans (expose duo (binary g))

theorem product_exact : product.Exact (permutation toffoli).val := by
  have h := Program.vertex_exact (G := alphabet) Gate.toffoli triple.unpack triple.unpack
    (relabel triple.unpack (permutation toffoli)).val rfl
  exact fun _ ht => (h _ ht).trans (expose triple (permutation toffoli))

def idle := single .wait
def idle2 := idle.par idle rfl
def idle3 := idle2.par idle rfl

theorem idle_exact : idle.Exact 1 := single_exact .wait

theorem idle2_exact : idle2.Exact 1 := by
  have h := idle_exact.par idle_exact rfl
  rw [Matrix.one_kronecker_one] at h
  exact h

theorem idle3_exact : idle3.Exact 1 := by
  have h := idle2_exact.par idle_exact rfl
  rw [Matrix.one_kronecker_one] at h
  exact h

end

end FTQCLean.AharonovBenOr.CSSGates
