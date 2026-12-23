/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Footprint
import FTQCLean.FT.AharonovBenOr.Computation.Input.CodeSynthesis

/-!
# A translation and its charged packed execution
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ} {p : ℕ}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Fintype I] [DecidableEq I]

structure SupplyPlan (P : Book G S m) (L R : Reader G S m) (u : Net K J A B)
    (v : Net G I A B) (w d t p n r : ℕ) (ε : ℝ) : Prop where
  translation : Translation u v w d (min ε 1)
  depth_eq : r = depth 1 (volume v) (min ε 1 / 2 / 2)
  packed : (physical P L R r v).Numbered
  clock : (physical P L R r v).Timed
  cost : Resources u (physical P L R r v) n d (Fintype.card S) m
    (cycleTime L R t) (workspace L R p) (min ε 1)

namespace InputCompiler

variable (Y : InputCompiler W S 1)

theorem supply {u : Net K J A B} {y : Net (alphabet W).clocked I A B}
    (tr : Translation u y w d (min ε 1)) (hε : 0 < ε) :
    SupplyPlan Y.book Y.loader Y.reader u y w d Y.period Y.width
      (registerPrice W w) (depth 1 (volume y) (precision ε)) ε := by
  let ho := Y.expense Nat.one_pos y tr.numbered tr.timed ε
  exact ⟨tr, rfl, physical_numbered Y.book Y.loader Y.reader ho.once,
    (physical_resources Y.book Y.loader Y.reader _ y).2.2.2.mpr ho.timed,
    Y.footprint hε (price_translation tr) rfl ho⟩

end InputCompiler

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
