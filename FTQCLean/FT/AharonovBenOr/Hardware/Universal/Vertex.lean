/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Alphabet

/-!
# Actual instructions on the target architecture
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

def unitary (u : T.letters) : Program T₁ Active Active :=
  Program.vertex (G := T₁) (Instruction.apply u) (Equiv.refl _) (Equiv.refl _)

def waiting : Program T₁ Cell Cell :=
  Program.vertex (G := T₁) Instruction.wait (Layout.atom Q).unpack (Layout.atom Q).unpack

def blank : Program T₁ Vacuum Cell :=
  Program.vertex (G := T₁) Instruction.fresh (Layout.nil Q).unpack (Layout.atom Q).unpack

def drop : Program T₁ Cell Vacuum :=
  Program.vertex (G := T₁) Instruction.discard (Layout.atom Q).unpack (Layout.nil Q).unpack

theorem unitary_matrix (u : T.letters) : (unitary T u).Exact u.val.val :=
  Program.vertex_exact (G := T₁) (Instruction.apply u) _ _ _ rfl

theorem idle_matrix : (waiting T).Exact 1 := by
  intro M h
  rw [Program.vertex_exact (G := T₁) Instruction.wait
    (Layout.atom Q).unpack (Layout.atom Q).unpack (1 : Act Q one one) rfl M h]
  exact Matrix.submatrix_one_equiv _

theorem blank_matrix :
    (blank T).Exact (Matrix.of fun (i : Q) (_ : Unit) => if i = T.blank then 1 else 0) := by
  intro M h
  have he := Program.vertex_exact (G := T₁) Instruction.fresh
    (Layout.nil Q).unpack (Layout.atom Q).unpack
    (loadWord (A := one) (Q := Q) (fun _ => T.blank)) rfl
  rw [he _ h]
  ext x y
  change (if (fun _ : Unit => x) = (fun _ => T.blank) then (1 : ℂ) else 0) = _
  simp [funext_iff]

theorem drop_matrix {M : Matrix Unit Q ℂ} (h : (drop T).act 0 M) :
    ∃ y, M = Matrix.of (fun _ j => if y = j then 1 else 0) := by
  obtain ⟨i, rfl⟩ := Program.vertex_act (G := T₁) Instruction.discard
    (Layout.atom Q).unpack (Layout.nil Q).unpack h
  let y : Unit → Q := i
  refine ⟨y (), ?_⟩
  ext x j
  change (if y = (fun _ => j) then (1 : ℂ) else 0) = _
  have he : y = (fun _ => j) ↔ y () = j :=
    ⟨fun hv => congrFun hv (), fun hv => funext fun _ => hv⟩
  simp only [he, Matrix.of_apply]

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
