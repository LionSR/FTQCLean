/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Contract

/-!
# Exact preservation of the graph and all gate replacements
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Concise

theorem packed_diagram (u : Net G J A B) (i : C ≃ A) (o : D ≃ B)
    (t : ℕ) (x : C → Tip G J E) :
    diagram (pack u i o) t x = diagram (u.wires i o) t x := by
  induction u generalizing C D t with
  | gate => rfl
  | thenDo u v hu hv =>
    simp only [pack, diagram, hu, hv, (packed_cost u (.refl _) (.refl _)).2.1,
      Equiv.refl_apply, Equiv.refl_symm]
  | both u v hu hv =>
    rw [pack, diagram, diagram, diagram, diagram, hu, hv]
    rfl
  | wires u a b hu => exact hu _ _ _ _

theorem compact_graph (u : Net G J A B) : graph (compact u) = graph u := by
  rw [graph, compact, packed_diagram]
  rfl

theorem packed_run (u : Net G J A B) (i : C ≃ A) (o : D ≃ B)
    (f : J → Bool) (z : Hardware G J) :
    (pack u i o).run f z = (u.wires i o).run f z := by
  induction u generalizing C D with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    rw [pack, Net.run, Net.run, hu, hv]
    rfl
  | wires u a b hu => exact hu _ _

theorem compact_run (u : Net G J A B) (f : J → Bool) (z : Hardware G J) :
    (compact u).run f z = u.run f z := by
  rw [compact, packed_run]
  rfl

theorem compact_ideal (u : Net G J A B) : (compact u).ideal = u.ideal :=
  compact_run _ _ _

end Concise

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
