/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Token
import FTQCLean.FT.AharonovBenOr.Printer.Request.Preserve
import FTQCLean.FT.AharonovBenOr.Printer.File.Substitution

/-!
# A cubic request bound in locations and unary precision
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

def totalCost (w b n : ℕ) :=
  4 * n + 6 * (w * n) + (4 * n) * (2 * tokenCost (w * n) b + 2) + 6

theorem cubic (w b : ℕ) : Bound id (totalCost w b) := by
  let e := Bound.same (id : ℕ → ℕ)
  let c := Bound.const (id : ℕ → ℕ)
  have f := (c w).mul e
  have g := (f.mul (((c 2).mul f).add (c 2))).succ
  have h := (c (10 + b)).add ((c 3).mul g)
  have j := (c 4).mul e
  exact ((j.add ((c 6).mul f)).add (j.mul (((c 2).mul h).add (c 2)))).add (c 6)

theorem request_bits (u : Net G J A B) (k : ℕ) (a : G.Symbol → Bits)
    (ha : ∀ g, (a g).length ≤ m) (hg : G.Bounded w) :
    (input a (query (compact u) k)).length ≤ totalCost w m (u.events.length + k) := by
  let n := u.events.length + k
  have he : u.events.length ≤ n := Nat.le_add_right _ _
  have hk : k ≤ n := Nat.le_add_left _ _
  have hw := (occupied_width hg u).trans (Nat.mul_le_mul_left _ he)
  have hv := (compact_cost u).2.2.1.trans_le hw
  have hA := (Entrance.input_space u).trans hw
  have hB := u.output_space.trans hw
  have hl : (encode (compact u)).length ≤ 4 * n := by
    have := packed_length u (.refl _) (.refl _)
    unfold compact
    omega
  have ht := (lists_bound (token_limit (compact u) a ha hv)).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ hl))
  rw [query_length, file]
  change _ ≤ totalCost w m n
  unfold totalCost
  omega

theorem compact_length [Finite G.Symbol] (a : G.Symbol → Bits) (hg : G.Bounded w) :
    ∃ p : Polynomial ℕ, ∀ (J : Type) (A B : Ports) (u : Net G J A B) (k : ℕ),
      (input a (query (compact u) k)).length ≤ p.eval (u.events.length + k) := by
  classical
  let := Fintype.ofFinite G.Symbol
  let b := ∑ g, (a g).length
  have hb (g) : (a g).length ≤ b := Finset.single_le_sum (f := fun i => (a i).length)
    (fun _ _ => Nat.zero_le _) (mem_univ g)
  obtain ⟨p, hp⟩ := cubic w b
  exact ⟨p, fun _ _ _ u k => (request_bits u k a hb hg).trans (hp _)⟩

end Concise

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
