/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Order
import FTQCLean.FT.AharonovBenOr.Network.Basis.Size
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerMenu

/-!
# Uniform token length and occupied width
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Concise

theorem token_limit (u : Net G J A B) (a : G.Symbol → Bits)
    (ha : ∀ g, (a g).length ≤ m) (h : u.space ≤ n) :
    ∀ z ∈ encode u, (tokenCode a z).length ≤ tokenCost n m := by
  induction u with
  | gate _ g =>
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    change (a g).length + 1 ≤ _
    unfold tokenCost
    have := ha g
    omega
  | thenDo u v hu hv =>
    intro z hz
    rw [encode, List.mem_append, List.mem_append, List.mem_singleton] at hz
    rcases hz with (h' | h') | rfl
    · exact hu ((le_max_left _ _).trans h) _ h'
    · exact hv ((le_max_right _ _).trans h) _ h'
    exact route_limit _ _ (by decide)
      (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  | both u v hu hv =>
    intro z hz
    rw [encode, List.mem_append, List.mem_append, List.mem_singleton] at hz
    rcases hz with (h' | h') | rfl
    · exact hu ((Nat.le_add_right _ _).trans h) _ h'
    · exact hv ((Nat.le_add_left _ _).trans h) _ h'
    exact route_limit _ _ (by decide)
      (sum_limit _ _ ((Nat.add_le_add (Entrance.input_space u) (Entrance.input_space v)).trans h))
      (sum_limit _ _ ((Nat.add_le_add u.output_space v.output_space).trans h))
  | wires u i o hu =>
    intro z hz
    rw [encode, List.mem_append, List.mem_singleton] at hz
    rcases hz with h' | rfl
    · exact hu h _ h'
    exact route_limit _ _ (by decide) (map_limit _ ((Entrance.input_space u).trans h))
      (map_limit _ (u.output_space.trans h))

theorem occupied_width (h : G.Bounded m) (u : Net G J A B) :
    u.space ≤ m * u.events.length := by
  induction u with
  | gate _ g =>
    rw [Net.events, List.length_singleton, mul_one]
    exact (h g).2
  | thenDo u v hu hv =>
    rw [Net.events, Net.space, List.length_append, mul_add]
    exact max_le (hu.trans (Nat.le_add_right _ _)) (hv.trans (Nat.le_add_left _ _))
  | both u v hu hv =>
    rw [Net.events, List.length_append, mul_add]
    exact Nat.add_le_add hu hv
  | wires _ _ _ hu => exact hu

end Concise

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
