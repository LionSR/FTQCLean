/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Precision

/-!
# Transfer the approximation through every choice of the source permutation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

variable [Fintype J] [Nonempty A] {u : Net G J A B}
    {L : Implementation (symbols G x) H s}

theorem translated_error [Fintype O] [DecidableEq O] (hg : G.Bounded k) (hn : u.Numbered)
    (ht : L.Fits t w) (ha : L.Approximates (perGate k u.events.length ε)) (he : 0 < ε)
    (b : Wire A Q) (f : Wire B Q → O) :
    statDist ((chosenRun (L.expand (first G J x A)) x b (L.expand (rest x u))).expected f)
      (Entrance.expected u b f) ≤ ε / 2 := by
  let v := chosenRun (first G J x A) x b (rest x u)
  have hc : Diamond ((L.expand v).ideal.map - v.ideal.map) ε :=
    (ht.translate ha (perGate_pos _ _ he).le v).mono
      (perGate_error (selected_size hg hn x b) he)
  rw [← diagram x u b f, div_eq_mul_one_div, mul_comm]
  exact measured_error hc f

omit [Nonempty A] in
theorem translated_size (hg : G.Bounded k) (hn : u.Numbered) (w d : ℕ) (ε : ℝ) :
    Fintype.card (((Labels A J) × Fin (count k w d u.events.length ε)) ⊕ B) ≤
      volume k u.events.length * scale k w d u.events.length ε := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  let a := scale k w d u.events.length ε
  have hc : count k w d u.events.length ε ≤ a := by
    have hh := Entrance.factor_scale w d (volume k u.events.length) (min ε 1)
    unfold count
    exact (Nat.le_mul_of_pos_left _ (show 0 < 7 by decide)).trans hh
  refine le_trans ?_ (Nat.mul_le_mul_right a (labels_volume u hg hn))
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Entrance.flat_bound _ _ _ _ _)

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
