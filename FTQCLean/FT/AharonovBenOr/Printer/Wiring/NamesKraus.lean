/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.NamesOrder

/-!
# The Kraus interpretation respects relabelled wires and indices
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def Relates (k : Device Q A B) (l : Device Q C D) (i : A ≃ C) (o : B ≃ D) :=
  ∃ e : k.Index ≃ l.Index, ∀ j,
    k.op j = (l.op (e j)).submatrix (move Q o) (move Q i)

theorem Relates.refl (k : Device Q A B) :
    Relates k k (Equiv.refl _) (Equiv.refl _) :=
  ⟨Equiv.refl _, fun _ => rfl⟩

variable {k : Device Q A B} {l : Device Q C D} {i : A ≃ C} {o : B ≃ D}

theorem Relates.seq {u : Device Q B S} {v : Device Q D T} {p : S ≃ T}
    (h : Relates k l i o) (g : Relates u v o p) : Relates (u.comp k) (v.comp l) i p := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  refine ⟨Equiv.prodCongr f e, fun j => ?_⟩
  change u.op j.1 * k.op j.2 = (v.op (f j.1) * l.op (e j.2)).submatrix _ _
  rw [hf, he, Matrix.submatrix_mul_equiv]

theorem Relates.par {u : Device Q S X} {v : Device Q T Y} {p : S ≃ T} {q : X ≃ Y}
    (h : Relates k l i o) (g : Relates u v p q) :
    Relates (tensorDevice k u) (tensorDevice l v) (Equiv.sumCongr i p) (Equiv.sumCongr o q) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  refine ⟨Equiv.prodCongr e f, fun j => ?_⟩
  change (k.op j.1 ⊗ₖ u.op j.2).submatrix (split B X Q) (split A S Q) = _
  rw [he, hf]
  rfl

theorem Relates.wires (h : Relates k l i o) (a : S ≃ A) (b : X ≃ B) (c : T ≃ C) (d : Y ≃ D) :
    Relates (k.reindex (move Q a) (move Q b)) (l.reindex (move Q c) (move Q d))
      ((a.trans i).trans c.symm) ((b.trans o).trans d.symm) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun j => ?_⟩
  have aux {U V Z R : Ports} (p : U ≃ V) (s : V ≃ Z) (t : R ≃ Z) (x : Wire U Q) :
      move Q t (move Q ((p.trans s).trans t.symm) x) = move Q s (move Q p x) := by
    funext z
    simp [move]
  apply Matrix.ext
  intro x y
  simp only [KrausFamily.reindex_op, Matrix.submatrix_apply, aux]
  rw [he j]
  rfl

theorem Relates.equal {u v : Device Q A B}
    (h : Relates u v (Equiv.refl _) (Equiv.refl _)) : u.map = v.map := by
  obtain ⟨e, he⟩ := h
  apply LinearMap.ext
  intro ρ
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [he]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
