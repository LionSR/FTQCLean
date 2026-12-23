/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Pass
import FTQCLean.FT.AharonovBenOr.Printer.File.StepSize

/-!
# Panel and suffix contributions to the bit cost
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable (a : E → Bits)

theorem serial_size (x y : List (Token E)) :
    (file a (x ++ y ++ [serial])).length ≤
      (file a x).length + (file a y).length + (file a [serial]).length :=
  (append_size _ _ _).trans (Nat.add_le_add_right (append_size _ _ _) _)

theorem repeated_size (l : List (Token E)) (n : ℕ) :
    (file a (repeatFile n l)).length ≤
      n * ((file a l).length + (file a [adjacent]).length) + 2 := by
  have h : (file a (List.replicate (n - 1) adjacent)).length ≤
      n * (file a [adjacent]).length + 1 := by
    have he (k : ℕ) : (List.replicate k [adjacent (E := E)]).flatten =
        List.replicate k adjacent := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]
        rfl
    rw [← he]
    exact (concat_size _ _ _).trans (Nat.succ_le_succ
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  refine (append_size (tokenCode a) (List.replicate n l).flatten
    (List.replicate (n - 1) adjacent)).trans ?_
  apply (Nat.add_le_add (concat_size _ _ _) h).trans
  simp only [Nat.mul_add, file]
  omega

variable (P : Book G S m) (R : Reader G S m) (b : G.Symbol → Bits)

def panelCharge := (file b (normalize (encode R.body))).length + (file b [adjacent]).length

theorem panel_size (i : ℕ) :
    (file b (panelFile R i)).length ≤ i * panelCharge R b + 2 :=
  repeated_size _ _ _

def multiplier [Fintype G.Symbol] := limitSize b (recipe P) (Fintype.card S)

variable [Fintype G.Symbol]

theorem grow_size (l : List (Token G.Symbol)) :
    (file b (growFile P l)).length ≤ multiplier P b * (file b l).length :=
  replace_size _ _ _ _ _

theorem end_size (i : ℕ) (l : List (Token G.Symbol)) :
    (file b (endFile P R i l)).length ≤ multiplier P b * (file b l).length +
      (i * panelCharge R b + 2) + (file b [serial]).length := by
  unfold endFile
  split
  · exact (panel_size R b i).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  exact (serial_size _ _ _).trans
    (Nat.add_le_add_right (Nat.add_le_add (grow_size _ _ _) (panel_size _ _ _)) _)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
