/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.GuardedBudget

/-!
# Discard contracts all functionals, including branches on arbitrary inputs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def discardLine (W : Target.SetUp Q) (S : Ports) [Nonempty S] :
    Script (Target.alphabet W).clocked (grid one S) (grid start S) :=
  (lineOf (G := (Target.alphabet W).clocked) (some Target.Instruction.discard)
    (Fintype.equivFin S).toEmbedding).forget

theorem discard_timed (W : Target.SetUp Q) (S : Ports) [Nonempty S] :
    (discardLine W S).Timed :=
  (Net.forget_timed _).mpr (line_tick (G := (Target.alphabet W).clocked)
    (some Target.Instruction.discard) (Fintype.equivFin S).toEmbedding).timed

theorem through_discard [Nonempty Q] {c : Code Q S} {u : Script G S S}
    (hc : Corrects c q u) (hr : RecoveryRange c u) (hk : k ≤ q)
    (M : Act (words S Q) start A) :
    M ∈ (cut c k).through (Clean A) (Clean start)
      (Submodule.span ℂ (Set.range (traceWord Q A).op)) := by
  let D := KrausFamily.pi (fun _ : A => useBlock c u)
  have he : D.effect = 1 := KrausFamily.isTP_iff_effect_eq_one.mp
    (KrausFamily.isTP_pi (fun _ : A => hr.use_tp))
  rw [← Matrix.mul_one M, ← he, KrausFamily.effect, Matrix.mul_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [← Matrix.mul_assoc]
  exact through_sent (traceWord_sent _ _)
    (fun j => hc.logical_reads hk (i j))

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
