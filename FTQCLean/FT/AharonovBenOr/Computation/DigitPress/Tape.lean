/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Stamp

/-!
# Printing the marked relay in polynomial time
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Stored Press

variable (x : Q)

def small (k : Fin 3) : List (Token (stamped (alphabet x)).Symbol) :=
  specify (flag (pad (idle x) k) true) (natural_order one) (natural_order one)

def cap (k : Fin 3) : List (Token (stamped (alphabet x)).Symbol) :=
  specify (flag (pad (shrink x) k) false) ((natural_order one).blocks Cell)
    (natural_order one)

def update (t : ℕ) (l : List (Token (stamped (alphabet x)).Symbol)) :=
  if decide (prior t = 0) then small x (digit t)
  else growFile (marked (book x)) l ++ cap x (digit t) ++ [CircuitCode.serial]

def tape := unfoldPlan [] (update x)

variable (e : (stamped (alphabet x)).Symbol ≃ Fin n)

theorem update_fast : Fast₂ unary (file (symbol e)) (file (symbol e)) (update x) :=
  (Fast.isZero.comp (prior_fast.comp Fast.fst)).cond
    ((fixed_digit _ (small x)).comp Fast.fst)
    ((serial_fast _).comp ((grow_fast (marked (book x)) e).comp Fast.snd)
      ((fixed_digit _ (cap x)).comp Fast.fst))

theorem tape_fast : Fast unary (file (symbol e)) (tape x) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  let a := symbol e
  let m := multiplier (marked (book x)) a
  let b := univ.sup fun i => (file a (small x i)).length
  let c := univ.sup fun i => (file a (cap x i)).length
  let s := (file a [CircuitCode.serial]).length
  let k := m + b + c + s
  apply unfold_fast (k := k) _ (update_fast x e)
  intro t y
  have hb : (file a (small x (digit t))).length ≤ b :=
    le_sup (f := fun i => (file a (small x i)).length) (mem_univ _)
  have hc : (file a (cap x (digit t))).length ≤ c :=
    le_sup (f := fun i => (file a (cap x i)).length) (mem_univ _)
  have hk : m ≤ k := by unfold k; omega
  unfold update
  split
  · exact hb.trans ((show b ≤ k by unfold k; omega).trans (Nat.le_add_left _ _))
  apply (serial_size a _ _).trans
  rw [Nat.add_assoc]
  exact Nat.add_le_add ((grow_size (marked (book x)) a _).trans (Nat.mul_le_mul_right _ hk))
    ((Nat.add_le_add_right hc s).trans (show c + s ≤ k by unfold k; omega))

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
