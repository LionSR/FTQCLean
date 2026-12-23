/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Iteration
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits

/-!
# The recursive ballot and both digit maps are finite classical operations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem ballot_word (R : Reader G S m) [Nonempty S] (zero : Q) (r : ℕ)
    {x : A → ℕ} (hx : Numbering (A := A) x) (a : Wire (region S r A) Q) :
    (groups S R.vote zero)^[r] (symbols (hx.region S r) a) =
      symbols hx (R.ballot r A a) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    change (groups S R.vote zero)^[r + 1] (symbols ((hx.blocks S).region S r) a) = _
    rw [Function.iterate_succ_apply', ih (hx.blocks S) a, groups_word S]
    rfl

theorem digit_word (a : Adapter Q (words S T)) [Nonempty S] (zero : T)
    {x : A → ℕ} (hx : Numbering (A := A) x) (v : Wire (grid A S) T) :
    groups S a.report zero (symbols (hx.blocks S) v) = symbols hx (a.read v) :=
  groups_word S a.report zero hx v

theorem ballot_fast (R : Reader G S m) [Nonempty S] (zero : Q)
    {a : I → Bits} {l : I → List Q} {j : I → ℕ}
    (e : Q ≃ Fin n) (hl : Fast a (lists (symbol e)) l) (hj : Fast a unary j) :
    Fast a (lists (symbol e)) fun x => (groups S R.vote zero)^[j x] (l x) := by
  have hv := groups_fast S (symbol_tests e) (symbol e) R.vote zero
  refine symbol_passes 1 Nat.zero_lt_one hl hj hv ?_ ?_
  · intro s
    rw [groups_length, Nat.mul_one]
    exact Nat.div_le_self _ _
  simpa only [one_pow] using Bound.const (FinitePrecision.BitTime.length a) 1

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
