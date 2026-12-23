/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Iteration

/-!
# Computing the classical schedule from the same machine input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def levels (c : ℕ) (p : Request E) := rounds c p.1.1 (count p.2)

theorem levels_query (c : ℕ) (u : Net G J A B) (k : ℕ) :
    levels c (query u k) = rounds c k u.events.length := by
  rw [levels, query, count_encode]

theorem height_fast (a : E → Bits) (c : ℕ) :
    Fast (input a) unary (levels c) :=
  rounds_fast c (Fast.fst.comp Fast.fst) ((count_fast _).comp Fast.snd)

theorem height_bound (a : E → Bits) (c : ℕ) :
    Bound (FinitePrecision.BitTime.length (input a)) (fun p => 2 ^ levels c p) :=
  rounds_bound c (Fast.fst.comp Fast.fst) ((count_fast _).comp Fast.snd)

def payload (a : E → Bits) := both (input a) (lists flag)

theorem payload_bound (a : E → Bits) (c : ℕ) :
    Bound (FinitePrecision.BitTime.length (payload a)) (fun p => 2 ^ levels c p.1) := by
  have h : Fast (payload a) (input a) Prod.fst := Fast.fst
  exact h.size.trans ((height_bound a c).pull Prod.fst)

theorem payload_length (a : E → Bits) (p : Request E) (s : Bits) :
    (payload a (p, s)).length = 2 * (input a p).length + 4 * s.length + 2 := by
  have h (l : Bits) : (lists flag l).length = 4 * l.length + 1 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [lists_cons, ih, List.length_cons, show (flag x).length = 1 from rfl]
      omega
  rw [payload, both, pair_length]
  dsimp only
  rw [h]
  omega

theorem flag_injective : Function.Injective flag := fun _ _ h => (List.cons.inj h).1

theorem payload_injective (M : Printer G K) : Function.Injective (payload M.read) :=
  both_inj M.request_unique (lists_inj flag_injective)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
