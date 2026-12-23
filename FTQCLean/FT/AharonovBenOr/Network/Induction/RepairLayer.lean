/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.RepairBank
import FTQCLean.FT.AharonovBenOr.Network.Induction.CleanCut

/-!
# An independent correction on each live block

The two properties concern a single correction circuit on one
level only. A bank of any number of such circuits inherits them.
Disjoint quantum tensors make no assertion about fault probabilities.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {G : Alphabet Q} {m : ℕ}
    {c : Coding Q S}

abbrev Stage (G : Alphabet Q) (m : ℕ) (S A B : Ports) :=
  Net G (Fin m) (grid A S) (grid B S)

structure Repair (c : Coding Q S) (u : Stage G m S A A) : Prop where
  quiet : grouping (u.path (fun _ => false)) ≤ onBlocks (Reset c.cut c.encode) A
  noisy : ∀ h : Fin m → Bool, tally h ≤ 1 →
    grouping (u.path h) ≤ onBlocks (ContainsErrors c.cut) A

theorem Repair.single {u : Stage G m S one one}
    (quiet : ∀ T ∈ grouping (u.path (fun _ => false)), Reset c.cut c.encode (stripOne T))
    (noisy : ∀ h : Fin m → Bool, tally h ≤ 1 →
      ∀ T ∈ grouping (u.path h), ContainsErrors c.cut (stripOne T)) : Repair c u :=
  ⟨one_block quiet, fun h hh => one_block (noisy h hh)⟩

def pairStages (u : Stage G m S A A) (v : Stage G m S B B) :
    Stage G m S (side A B) (side A B) :=
  .wires (.both u v) (splitGrid A B S) (splitGrid A B S)

theorem Repair.pair {u : Stage G m S A A} {v : Stage G m S B B}
    (hu : Repair c u) (hv : Repair c v) : Repair c (pairStages u v) where
  quiet := (grouping_parallel _).trans (parallel_blocks hu.quiet hv.quiet)
  noisy h ht := (grouping_parallel _).trans (parallel_blocks (hu.noisy h ht) (hv.noisy h ht))

def moveStage (e : B ≃ A) (u : Stage G m S A A) : Stage G m S B B :=
  .wires u (gridMove S e) (gridMove S e)

theorem Repair.move {u : Stage G m S A A} (e : B ≃ A)
    (hu : Repair c u) : Repair c (moveStage e u) where
  quiet := (grouping_route e e).trans (route_blocks e hu.quiet)
  noisy h ht := (grouping_route e e).trans (route_blocks e (hu.noisy h ht))

end

end FTQCLean.AharonovBenOr.LevelReduction
