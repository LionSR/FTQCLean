/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerAlgebraicSubstitution

/-!
# The printer obtains the needed precision from the gate count

At v occurrences and k target bits the local work precision is
k plus the bit length of v. Unary counting and binary conversion
are both included in the running time.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

def count (l : List (Token E)) :=
  (l.flatMap (Sum.elim (fun _ => [true]) (fun _ => []))).length

theorem count_append (u v : List (Token E)) : count (u ++ v) = count u + count v := by
  rw [count, List.flatMap_append, List.length_append]
  rfl

theorem count_routing (r : Route) : count ([.inr r] : List (Token E)) = 0 := rfl

theorem count_encode (u : Net G J A B) : count (encode u) = u.events.length := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    simp only [encode, Net.events, count_append, hu, hv, List.length_append, serial,
      parallel, count_routing, Nat.add_zero]
  | wires u i o hu =>
    simp only [encode, Net.events, count_append, hu, routing, count_routing, Nat.add_zero]

theorem count_fast (a : E → Bits) : Fast (file a) unary count := by
  have h : Fast (tokenCode a) (lists flag)
      (Sum.elim (fun _ => [true]) (fun _ => [])) :=
    (Fast.const [true]).sum (Fast.const [])
  exact (Fast.list_length flag).comp
    ((Fast.identity _).flatMap (h.comp Fast.snd))

theorem binary_fast : Fast unary binary id := by
  have h := Fast.identity unary
  have hr := ((Bound.const _ 4).mul h.unary_bound).succ
  refine Fast.iterate (s := fun _ i => i) h (Fast.const 0) Fast.binary_succ
    (fun _ _ _ => rfl) hr ?_
  intro k i hi
  rw [binary_length]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans hi))

def bitCount (k v : ℕ) := k + v.size

theorem count_bound (k v : ℕ) :
    (v : ℝ) * FinitePrecision.radius (bitCount k v) ≤ FinitePrecision.radius k := by
  rw [bitCount, radius_add, mul_left_comm]
  apply mul_le_of_le_one_right (radius_pos _).le
  rw [FinitePrecision.radius, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (Nat.lt_size_self v).le

def job (a : E → Bits) := both unary (file a)

theorem bits_fast (a : E → Bits) :
    Fast (job a) unary fun p => bitCount p.1 (count p.2) :=
  Fast₂.add.comp Fast.fst
    (Fast.binary_size.comp (binary_fast.comp ((count_fast a).comp Fast.snd)))

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
