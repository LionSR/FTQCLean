/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Subalphabet

/-!
# Wire balance for a clean correction circuit

If no gate increases the wire count, or if no gate decreases it,
an overall equality forces equality at every transition. The proof
tracks the image of the identity through series, parallel and wire
composition.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Net

def moves (up : Bool) (m n : ℕ) := if up then m ≤ n else n ≤ m

def Balance (up : Bool) (u : Net G J A B) :=
  moves up (Fintype.card A) (Fintype.card B) ∧
    (Fintype.card A = Fintype.card B → u.ideal.map 1 = 1)

private theorem side_one (Q A B : Ports) :
    beside (1 : Act Q A A) (1 : Act Q B B) = 1 := by
  rw [beside, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem balance {up : Bool}
    (h : ∀ g, moves up (Fintype.card (G.input g)) (Fintype.card (G.output g)) ∧
      (Fintype.card (G.input g) = Fintype.card (G.output g) → (G.gate g).map 1 = 1))
    (u : Net G J A B) : u.Balance up := by
  induction u with
  | gate _ g => exact h g
  | thenDo u v hu hv =>
    obtain ⟨pu, eu⟩ := hu
    obtain ⟨pv, ev⟩ := hv
    unfold moves at pu pv
    refine ⟨by unfold moves; split_ifs at * <;> omega, fun he => ?_⟩
    change (v.ideal.comp u.ideal).map 1 = 1
    rw [KrausFamily.map_comp, eu (by split_ifs at * <;> omega), ev (by split_ifs at * <;> omega)]
  | @both A B C D u v hu hv =>
    obtain ⟨pu, eu⟩ := hu
    obtain ⟨pv, ev⟩ := hv
    have hs (A B : Ports) : Fintype.card (side A B) = Fintype.card A + Fintype.card B :=
      Fintype.card_sum
    unfold moves at pu pv
    rw [Balance, hs, hs]
    refine ⟨by unfold moves; split_ifs at * <;> omega, fun he => ?_⟩
    change (tensorDevice u.ideal v.ideal).map 1 = 1
    rw [← forward_product, ← side_one Q A C, pullPair_apply,
      eu (by split_ifs at * <;> omega), ev (by split_ifs at * <;> omega), side_one]
  | wires u i o hu =>
    rw [Balance, Fintype.card_congr i, Fintype.card_congr o]
    refine ⟨hu.1, fun he => ?_⟩
    change (u.ideal.reindex (move Q i) (move Q o)).map 1 = 1
    rw [← forward_route, realign_apply, rename, rename, Matrix.submatrix_one_equiv,
      hu.2 he, Matrix.submatrix_one_equiv]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
