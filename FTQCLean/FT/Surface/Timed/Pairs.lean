/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Thresholds.Basis

/-!
# Pairing the register at a common boundary

An instruction determines a permutation of the live patches using
only its operands. Its active pair occupies port zero. All remaining
pairs can undergo memory extraction concurrently. A read takes the
first member of the zero pair, at its terminal feedback layer.

The argument assumes arbitrary pairing. The permutation is an
assignment of wires to physical ports, with no routing delay.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (EndDraw Frame Live MemTape)
open Relay (Packet Follows)
variable {m n w : ℕ}

abbrev Pairs (n w : ℕ) := (Fin (w + 1) × Bool) ≃ Fin n

namespace Pairs

def regular (size : n = (w + 1) * 2) : Pairs n w where
  toFun u := ⟨u.1.val * 2 + u.2.toNat, by
    have : u.2.toNat < 2 := by cases e : u.2 <;> decide
    omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left_inv := by
    rintro ⟨i, b⟩
    cases b <;> apply Prod.ext <;> simp [Fin.ext_iff]
    omega
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega

def front (s : Pairs n w) (i : Fin n) : Pairs n w :=
  s.trans (Equiv.swap (s (0, false)) i)

theorem at_front (s : Pairs n w) (i : Fin n) : s.front i (0, false) = i :=
  Equiv.swap_apply_left ..

def both (s : Pairs n w) (i j : Fin n) : Pairs n w :=
  let e := s.front i
  e.trans (Equiv.swap (e (0, true)) j)

theorem at_both (s : Pairs n w) {i j : Fin n} (ne : i ≠ j) :
    s.both i j (0, false) = i ∧ s.both i j (0, true) = j := by
  have h : i ≠ s.front i (0, true) := by
    intro e
    have k := (s.front i).injective ((s.at_front i).trans e)
    exact Bool.false_ne_true (Prod.mk.inj k).2
  exact ⟨by rw [both, Equiv.trans_apply, at_front, Equiv.swap_apply_of_ne_of_ne h ne],
    Equiv.swap_apply_left ..⟩

def plan (size : n = (w + 1) * 2) : Act n → Pairs n w
  | .merge g => (regular size).both g.i g.j
  | .gate _ i j _ => (regular size).both i j
  | .read i _ => (regular size).front i

theorem active (size : n = (w + 1) * 2) (a : Act n) :
    let e := plan size a
    match a with
    | .merge g => e (0, false) = g.i ∧ e (0, true) = g.j
    | .gate _ i j _ => e (0, false) = i ∧ e (0, true) = j
    | .read i _ => e (0, false) = i := by
  cases a with
  | merge g => exact at_both _ g.ne
  | gate _ _ _ h => exact at_both _ h
  | read i _ => exact at_front _ i

theorem partition (e : Pairs n w) (i : Fin n) : ∃! u, e u = i :=
  ⟨e.symm i, e.apply_symm_apply _, fun _ h => e.injective (h.trans (e.apply_symm_apply i).symm)⟩

theorem apart (e : Pairs n w) (u : Fin (w + 1)) :
    e (u, false) ≠ e (u, true) :=
  fun h => Bool.false_ne_true (Prod.mk.inj (e.injective h)).2

theorem separated (e : Pairs n w) (u : Fin w) (a b : Bool) :
    e (u.succ, a) ≠ e (0, b) :=
  fun h => Fin.succ_ne_zero _ (Prod.mk.inj (e.injective h)).1

end Pairs

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
