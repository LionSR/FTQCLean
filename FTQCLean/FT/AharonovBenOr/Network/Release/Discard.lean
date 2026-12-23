/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Procedures

/-!
# Letter preparation and destructive discard

Preparation is a basis column with no input wires. The discard
device traces out the complete register. Its Kraus span contains
every logical row, so there is no marginal obligation on the last
discard tick of a protected procedure.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

local instance rdropInst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

def loadWord (x : Wire A Q) : Act Q A start :=
  Matrix.of fun i _ => if i = x then 1 else 0

theorem loadWord_tp (x : Wire A Q) : (KrausFamily.single (loadWord x)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq, Matrix.mul_apply]
  simp [loadWord]

def traceWord (Q A : Ports) : Device Q A start where
  Index := Wire A Q
  op x := Matrix.of fun _ j => if x = j then 1 else 0

theorem traceWord_tp (Q A : Ports) : (traceWord Q A).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext i j
  change (∑ x : Wire A Q, ((traceWord Q A).op x)ᴴ * (traceWord Q A).op x) i j = _
  simp [Matrix.sum_apply, Matrix.mul_apply, traceWord, Matrix.one_apply, eq_comm]

theorem traceWord_span (T : Act Q start A) :
    T ∈ Submodule.span ℂ (Set.range (traceWord Q A).op) := by
  have h : T = ∑ x : Wire A Q, T default x • (traceWord Q A).op x := by
    ext i j
    rw [Subsingleton.elim i default]
    simp [Matrix.sum_apply, traceWord]
  rw [h]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

theorem traceWord_sent (b : Boundary Q X) (T : Matrix (Wire start X) (Wire A Q) ℂ) :
    T ∈ b.sent (Submodule.span ℂ (Set.range (traceWord Q A).op)) := by
  let R : start → Mat X Q := fun _ => 0
  let L : Act Q start A := Matrix.of fun _ j => T default j
  refine Submodule.subset_span ⟨R, L, fun i => isEmptyElim i, traceWord_span _, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim i default]
  change T default j = (∏ a : start, R a ((default : Wire start X) a)
    ((default : Wire start Q) a)) * T default j
  rw [Fintype.prod_empty, one_mul]

theorem discard_procedure {G : Alphabet Q} {S : Ports} {m : ℕ} {c : Coding Q S}
    {x y : Stage G m S A A} (hx : Repair c x) (hy : Repair c y) (v : Stage G m S A start) :
    Procedure c (Submodule.span ℂ (Set.range (traceWord Q A).op))
      (x.thenDo (y.thenDo v)) :=
  .repaired x y v hx hy (fun _ _ => traceWord_sent _ _) fun _ _ _ _ => traceWord_sent _ _

end

end FTQCLean.AharonovBenOr.LevelReduction
