/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Compression
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Guard

/-!
# Exact ideal semantics for arbitrary mixed source gates

The comparison is for every observable, before restricting to
computational-basis inputs and classical readout.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

open SupportedChannel

variable (a : Adapter Q T)

theorem Net.guard_ideal (u : Net G J A B) (M : Act T B B) :
    (a.pack A).adjoint.map ((u.guard a).ideal.adjoint.map M) =
      u.ideal.adjoint.map ((a.pack B).adjoint.map M) := by
  induction u with
  | gate j g =>
    change (a.pack _).adjoint.map (((a.pack _).comp
      ((G.gate g).comp (a.unpack _))).adjoint.map M) = (G.gate g).adjoint.map _
    rw [mixed_pull_comp, mixed_pull_comp, a.pack_unpack_pull]
  | thenDo u v hu hv =>
    change (a.pack _).adjoint.map (((v.guard a).ideal.comp (u.guard a).ideal).adjoint.map M) =
      (v.ideal.comp u.ideal).adjoint.map _
    rw [pull_comp, pull_comp, hu, hv]
  | both u v hu hv =>
    change (a.pack _).adjoint.map
      ((tensorDevice (u.guard a).ideal (v.guard a).ideal).adjoint.map M) =
        (tensorDevice u.ideal v.ideal).adjoint.map _
    rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [side_single, pull_tensor, a.pack_pair, hu, hv, a.pack_pair, pull_tensor]
  | wires u i o hu =>
    change (a.pack _).adjoint.map
      (((u.guard a).ideal.reindex (move T i) (move T o)).adjoint.map M) =
        (u.ideal.reindex (move Q i) (move Q o)).adjoint.map _
    rw [← move_back o M, pull_move, a.pack_move, hu, a.pack_move o, pull_move]

theorem Entrance.expected_guard [DecidableEq O] (u : Net G J A B) (x : Wire A Q)
    (f : Wire B Q → O) :
    expected (u.guard a) (a.input x) (f ∘ a.output) = expected u x f := by
  unfold expected
  rw [← a.compress_born]
  funext z
  rw [born, born, Terminal.Records.mass_at, Terminal.Records.mass_at,
    a.compress_pull, u.guard_ideal, a.pack_unpack_pull]

end

end FTQCLean.AharonovBenOr.LevelReduction
