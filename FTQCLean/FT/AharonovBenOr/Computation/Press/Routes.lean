/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Decode
import FTQCLean.FT.AharonovBenOr.Network.Basis.Volume

/-!
# Both explicit selector permutations in polynomial bit time
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

def reorder (q n h i : ℕ) :=
  if decide (i < n) then i * (1 + q) else swapDigit q h 1 (i - n)

def layoutIn (q n h : ℕ) := (List.range (n + q * n)).map (reorder q n h)
def layoutOut (q n h : ℕ) := (List.range (q * n)).map (swapDigit q h 0)

theorem layout_in_fast (q : ℕ) : Fast₂ unary unary (lists unary) (layoutIn q) := by
  have hn : Fast (both unary unary) unary Prod.fst := Fast.fst
  have ht := indices_fast.comp (Fast₂.add.comp hn (Fast₂.mul.comp (Fast.const q) hn))
  apply Fast₂.mk
  exact ht.map ((Fast₂.lt.comp Fast.snd (hn.comp Fast.fst)).cond
    (Fast₂.mul.comp Fast.snd (Fast.const (1 + q)))
    ((swap_fast q 1).comp (Fast.snd.comp Fast.fst)
      (Fast₂.sub.comp Fast.snd (hn.comp Fast.fst))))

theorem layout_out_fast (q : ℕ) : Fast₂ unary unary (lists unary) (layoutOut q) := by
  have hn : Fast (both unary unary) unary Prod.fst := Fast.fst
  apply Fast₂.mk
  exact (indices_fast.comp (Fast₂.mul.comp (Fast.const q) hn)).map
    ((swap_fast q 0).comp (Fast.snd.comp Fast.fst) Fast.snd)

def inputOrder (Q : Ports) := concatenate (position one) (position Q)

def switchIn (Q : Ports) (p : S → ℕ) :=
  byColumn (S := S) (A := side one Q) p (inputOrder Q) ∘ Selector.connect Q S

theorem route_out (Q S : Ports) (r : ℕ) {p : A → ℕ} (hp : Numbering (A := A) p) :
    RouteFor (A := grid Q (region S r A)) (bankOrder (A := A) Q S r p)
      (entries (A := region S r A) Q (regionOrder S r p))
      (layoutOut (Fintype.card Q) (Fintype.card (region S r A)) (Fintype.card S ^ r)) := by
  refine positions_route (bank_order Q S r hp) _ _ (grid_card _ _) (fun i => ?_)
  rw [bank_slot]
  simp only [Nat.zero_add]
  rfl

theorem route_in (Q S : Ports) (r : ℕ) {p : A → ℕ} (hp : Numbering (A := A) p) :
    RouteFor (A := side (region S r A) (grid Q (region S r A)))
      (concatenate (regionOrder S r p) (bankOrder (A := A) Q S r p))
      (switchIn (S := region S r A) Q (regionOrder S r p))
      (layoutIn (Fintype.card Q) (Fintype.card (region S r A)) (Fintype.card S ^ r)) := by
  have hs : Fintype.card (side one Q) = 1 + Fintype.card Q := by
    change Fintype.card (Unit ⊕ Q) = _
    rw [Fintype.card_sum, Fintype.card_unit]
  refine positions_route ((hp.region S r).side (bank_order Q S r hp)) _ _ ?_ ?_
  · exact Fintype.card_sum.trans (congrArg (_ + ·) (grid_card _ _))
  rintro (i | i)
  · change reorder _ _ _ (regionOrder S r p i) =
      regionOrder S r p i * Fintype.card (side one Q) + position one ()
    have he : position one () < 1 := (natural_order one).lt _
    simp only [reorder, (hp.region S r).lt i, decide_true, ite_true, hs]
    omega
  change reorder _ _ _ (Fintype.card (region S r A) + bankOrder (A := A) Q S r p i) =
    regionOrder S r p i.2 * Fintype.card (side one Q) + (1 + position Q i.1)
  simp only [reorder, Nat.not_lt_of_ge (Nat.le_add_right _ _), decide_false,
    Bool.false_eq_true, ite_false, Nat.add_sub_cancel_left, hs, bank_slot]

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
