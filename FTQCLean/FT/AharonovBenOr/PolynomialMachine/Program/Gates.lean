/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialAlphabet
import FTQCLean.FT.AharonovBenOr.Network.Induction.Vertex
import FTQCLean.FT.AharonovBenOr.Network.Induction.Layouts
import FTQCLean.FT.AharonovBenOr.Network.Induction.BatchSpread

/-!
# Primitive programs on the polynomial alphabet

Input and output layouts expose the actual field elements on
each port. The order of the controlled sum and the sign of the
Fourier transform are fixed by their action on basis vectors.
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

abbrev cell (q : ℕ) [Fact q.Prime] : Layout (fieldPorts q) (ZMod q) :=
  Layout.atom (fieldPorts q)

abbrev vacuum (q : ℕ) [Fact q.Prime] : Layout (fieldPorts q) Unit :=
  Layout.nil (fieldPorts q)

abbrev registers (q : ℕ) [Fact q.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    Layout (fieldPorts q) (I → ZMod q) := Layout.word (fieldPorts q) I

abbrev twoCells (q : ℕ) [Fact q.Prime] : Layout (fieldPorts q) (ZMod q × ZMod q) :=
  ⟨two, twoBasis (fieldPorts q)⟩

abbrev threeCells (q : ℕ) [Fact q.Prime] :
    Layout (fieldPorts q) ((ZMod q × ZMod q) × ZMod q) := ⟨three, tripleBasis q⟩

local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p

def single (g : FieldGate p false) : Program G₁ C₁ C₁ :=
  Program.vertex (G := G₁) (Sum.inl ⟨_, g⟩) (cell p).unpack (cell p).unpack

def double (g : FieldGate p true) : Program G₁ (twoCells p) (twoCells p) :=
  Program.vertex (G := G₁) (Sum.inl ⟨_, g⟩) (twoCells p).unpack (twoCells p).unpack

def multiply (q : ℕ) [Fact q.Prime] :
    Program (polynomialAlphabet q) (threeCells q) (threeCells q) :=
  Program.vertex (G := polynomialAlphabet q) (Sum.inr Extra.toffoli)
    (threeCells q).unpack (threeCells q).unpack

def fourier (a : κˣ) : Program G₁ C₁ C₁ :=
  Program.vertex (G := G₁) (Sum.inr (Extra.fourier a)) (cell p).unpack (cell p).unpack

def blank (q : ℕ) [Fact q.Prime] :
    Program (polynomialAlphabet q) (vacuum q) (cell q) :=
  Program.vertex (G := polynomialAlphabet q) (Sum.inr Extra.blank)
    (vacuum q).unpack (cell q).unpack

def drop (q : ℕ) [Fact q.Prime] :
    Program (polynomialAlphabet q) (cell q) (vacuum q) :=
  Program.vertex (G := polynomialAlphabet q) (Sum.inr Extra.discard)
    (cell q).unpack (vacuum q).unpack

theorem single_matrix (g : FieldGate p false) :
    (single g).Exact (g.matrix.submatrix (cell p).unpack.symm (cell p).unpack.symm) :=
  Program.vertex_exact (G := G₁) (Sum.inl ⟨_, g⟩) _ _ _ rfl

theorem double_matrix (g : FieldGate p true) :
    (double g).Exact (g.matrix.submatrix (twoCells p).unpack.symm (twoCells p).unpack.symm) :=
  Program.vertex_exact (G := G₁) (Sum.inl ⟨_, g⟩) _ _ _ rfl

theorem idle_matrix : (single (.idle : FieldGate p false)).Exact 1 := by
  intro T h
  rw [single_matrix _ T h]
  exact Matrix.submatrix_one_equiv (cell p).unpack.symm

theorem shift_matrix (a : κ) :
    (single (.shift a)).Exact (forwardMatrix (Equiv.addRight a)) :=
  fun T h => (single_matrix _ T h).trans (Program.exposed_perm (cell p).unpack _)

theorem sum_matrix : (double (.plus : FieldGate p true)).Exact
    (forwardMatrix (controlledAdd (id : κ → κ))) :=
  fun T h => (double_matrix _ T h).trans (Program.exposed_perm (twoCells p).unpack _)

theorem multiply_matrix :
    (multiply p).Exact (forwardMatrix (controlledAdd (fun x : κ × κ => x.1 * x.2))) := by
  intro T h
  have he := Program.vertex_exact (G := G₁) (Sum.inr Extra.toffoli)
    (threeCells p).unpack (threeCells p).unpack (forwardMatrix (productShift p)) rfl
  exact (he T h).trans (Program.exposed_perm (threeCells p).unpack _)

theorem fourier_matrix (a : κˣ) : (fourier a).Exact (weightedFourier p a) := by
  intro T h
  have he := Program.vertex_exact (G := G₁) (Sum.inr (Extra.fourier a))
    (cell p).unpack (cell p).unpack (rotation a) rfl
  rw [he _ h]
  rfl

theorem blank_matrix :
    (blank p).Exact (Matrix.of fun (i : κ) (_ : Unit) => if i = 0 then 1 else 0) := by
  intro T h
  have he := Program.vertex_exact (G := G₁) (Sum.inr Extra.blank)
    (vacuum p).unpack (cell p).unpack (loadWord (A := one) (Q := Σp) (fun _ => (0 : κ))) rfl
  rw [he _ h]
  ext x y
  change (if (fun _ : Unit => x) = (fun _ => (0 : κ)) then (1 : ℂ) else 0) = _
  simp [funext_iff]

theorem drop_matrix {T : Matrix Unit κ ℂ} (h : (drop p).act 0 T) :
    ∃ y, T = Matrix.of (fun _ j => if y = j then 1 else 0) := by
  obtain ⟨i, rfl⟩ := Program.vertex_act (G := G₁) (Sum.inr Extra.discard)
    (cell p).unpack (vacuum p).unpack h
  let y : Unit → κ := i
  refine ⟨y (), ?_⟩
  ext x j
  change (if y = (fun _ => j) then (1 : ℂ) else 0) = _
  have he : y = (fun _ => j) ↔ y () = j :=
    ⟨fun hv => congrFun hv (), fun hv => funext fun _ => hv⟩
  simp only [he, Matrix.of_apply]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
