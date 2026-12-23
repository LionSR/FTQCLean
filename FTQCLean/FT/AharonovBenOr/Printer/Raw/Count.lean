/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Stack
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Precision

/-!
# Parsing on arbitrary stacks forces conservation of the printed gate count
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Wiring

def total (s : List (Wiring G)) := (s.map Wiring.size).sum

theorem total_next (s : List (Wiring G)) (x : Token G.Symbol) :
    total (next s x) = total s + count [x] ∨ next s x = [] := by
  rcases x with g | ⟨n, i, o⟩
  · left
    change 1 + total s = total s + 1
    exact Nat.add_comm _ _
  rw [count_routing, Nat.add_zero]
  rcases s with _ | ⟨q, _ | ⟨p, s⟩⟩
  · rcases n with _ | _ | _ | n <;> exact .inr rfl
  · rcases n with _ | _ | _ | n
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl rfl
    exact .inr rfl
  rcases n with _ | _ | _ | n
  · left
    change p.size + q.size + total s = q.size + (p.size + total s)
    omega
  · left
    change p.size + q.size + total s = q.size + (p.size + total s)
    omega
  · exact .inl rfl
  exact .inr rfl

theorem total_fold (l : List (Token G.Symbol)) (s : List (Wiring G)) :
    total (l.foldl next s) = total s + count l ∨ total (l.foldl next s) ≤ count l := by
  induction l generalizing s with
  | nil => exact .inl (Nat.add_zero _).symm
  | cons x l ih =>
    have he : count (x :: l) = count [x] + count l := count_append [x] l
    rw [List.foldl_cons, he]
    rcases ih (next s x) with h | h
    · rw [h]
      rcases total_next s x with hx | hx
      · exact .inl (by rw [hx, Nat.add_assoc])
      rw [hx]
      change _ ∨ 0 + _ ≤ _
      omega
    exact .inr (h.trans (Nat.le_add_left _ _))

theorem Parses.count_eq {l : List (Token G.Symbol)} {p : Wiring G} (h : Parses l p) :
    count l = p.size := by
  have hc := total_fold l [{p with size := count l + 1}]
  rw [h] at hc
  change p.size + (count l + 1 + 0) = count l + 1 + 0 + count l ∨
    p.size + (count l + 1 + 0) ≤ count l at hc
  omega

end Wiring

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
