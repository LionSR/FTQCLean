/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Wait

/-!
# Polynomial-time printing and exact charges for synchronization
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Script

namespace Wait

variable (r : Wait G A B w) {u : ℕ → Script G A B}

theorem length_bound (a : G.Symbol → Bits) (u : Script G A B) (n : ℕ) :
    (file a (encode (r.step^[n] u))).length ≤
      (file a (encode u)).length + n * ((file a r.before).length + (file a r.after).length) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', r.print, Nat.succ_mul]
    apply (append_size (tokenCode a) _ _).trans
    have hh := append_size (tokenCode a) r.before (encode (r.step^[n] u))
    unfold file at ih ⊢
    omega

theorem printing (hu : Printed u) {n : ℕ → ℕ} (hn : Fast unary unary n) :
    Printed fun k => r.step^[n k] (u k) := by
  constructor
  · apply (Fast₂.add.comp hu.ticks hn).of_eq
    intro k
    induction n k with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', r.ticks, ← ih]
      rfl
  intro a
  let f (l : List (Token G.Symbol)) := r.before ++ l ++ r.after
  have hf : Fast (file a) (file a) f :=
    Fast₂.append.comp (Fast₂.append.comp (Fast.const _) (Fast.identity _)) (Fast.const _)
  let c := (file a r.before).length + (file a r.after).length
  exact Fast.iterate (s := fun k i => encode (r.step^[i] (u k))) hn (hu.code a) hf
    (fun _ _ _ => by rw [Function.iterate_succ_apply', r.print])
    ((hu.code a).size.add (hn.unary_bound.mul (Bound.const _ c)))
    (fun k i hi => (r.length_bound a (u k) i).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))

def pad (r : Wait G A B w) (d : ℕ) (u : ℕ → Script G A B) (k : ℕ) :=
  r.step^[clock w d k - (u k).ticks] (u k)

theorem padded (d : ℕ) (hu : Printed u) : Printed (r.pad d u) :=
  r.printing hu (Fast₂.sub.comp (clock_fast _ _) hu.ticks)

theorem pad_spec {k : ℕ} (hu : Charge (u k) w (clock w d k)) :
    Charge (r.pad d u k) w (slots w (clock w d k)) ∧
      (r.pad d u k).ticks = clock w d k ∧ (r.pad d u k).ideal.map = (u k).ideal.map := by
  obtain ⟨hc, ht, he⟩ := r.spec hu (clock w d k - (u k).ticks)
  exact ⟨hc.mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _),
    ht.trans (Nat.add_sub_of_le hu.time), he⟩

end Wait

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
