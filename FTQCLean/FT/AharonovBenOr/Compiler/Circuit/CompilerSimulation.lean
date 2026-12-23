/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerComparison

/-!
# A single implementation at each accuracy

The two models use the same occurrence set, timing and repetition
depth. The circuit is fixed before inputs and noise are chosen.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PhysicalClock Program

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]
    {I : Type} [Fintype I] [DecidableEq I] {p : ℕ}

structure Simulation (u : Net K J A B) (v : Net G I A B)
    (w d t p r : ℕ) (q η ε : ℝ) : Prop where
  translation : Translation u v w d (min ε 1)
  depth_eq : r = depth 1 (volume v) (min ε 1 / 2 / 2)
  timed : (executed P L R r v).Timed
  count : Fintype.card (Occurrence P L R r v) = (executed P L R r v).events.length
  packed : (physical P L R r v).Numbered
  clock : (physical P L R r v).Timed
  cost : Resources u (physical P L R r v) w d (Fintype.card S) m
    (cycleTime L R t) (workspace L R p) (min ε 1)
  joint : ∀ (a : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    JointOutput P L R r v timed a f (expected u a f) q ε
  coherent : ∀ (a : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    (physical P L R r v).LocalOutput (repetition S r a) (f ∘ R.ballot r B)
      (expected u a f) η ε

theorem simulation {u : Net K J A B} {v : Net G I A B} (hε : 0 < ε)
    (tr : Translation u v w d (min ε 1)) (hm : 1 ≤ m) (ht : 1 ≤ t) (hs : 1 ≤ p)
    (hc : Bounds P L R t p 1 (min ε 1 / 2 / 2) (depth 1 (volume v) (min ε 1 / 2 / 2)) v)
    (hj : ∀ (a : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
      Accuracy P L R (depth 1 (volume v) (min ε 1 / 2 / 2)) v hc.timed a f q
        (min ε 1 / 2 / 2))
    (hl : ∀ (a : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
      Coherent P L R (SignedClock.depth 1 (volume v) (min ε 1 / 2)) v a f η
        (min ε 1 / 2)) :
    Simulation P L R u v w d t p (depth 1 (volume v) (min ε 1 / 2 / 2)) q η ε := by
  have hp : 0 < min ε 1 := lt_min hε zero_lt_one
  have he : min ε 1 / 2 / 2 ≤ 1 / 2 := by linarith [min_le_right ε 1]
  rw [SignedClock.depth, min_eq_left he] at hl
  exact ⟨tr, rfl, hc.timed, count P L R hc.once, physical_numbered P L R hc.once,
    (physical_resources P L R _ v).2.2.2.mpr hc.timed, resources P L R tr hp hm ht hs hc,
    fun a O _ _ f => joint_output P L R tr hp (min_le_left _ _) (hj a O f),
    fun a O _ _ f => local_output P L R tr hp (min_le_left _ _) (hl a O f)⟩

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
