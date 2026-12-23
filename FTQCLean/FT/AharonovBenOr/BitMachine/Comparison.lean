/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Aligned

/-!
# Signed comparison uses two directional comparisons of naturals
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def columnLe (b r : Bool × Bool) := if b.1 && !b.2 then !r.2 else r.1

def order (p : Pair) := (decide (p.1 ≤ p.2), decide (p.2 ≤ p.1))

def columnOrder (b r : Bool × Bool) := (columnLe b r, columnLe b.swap r.swap)

theorem columnLe_fast : Fast₂ (both flag flag) (both flag flag) flag columnLe := by
  apply Fast₂.mk
  exact ((Fast.fst.comp Fast.fst).and (Fast.snd.comp Fast.fst).not).cond
    (Fast.snd.comp Fast.snd).not (Fast.fst.comp Fast.snd)

theorem columnOrder_fast : Fast₂ (both flag flag) (both flag flag) (both flag flag)
    columnOrder := by
  have hs : Fast (both flag flag) (both flag flag) Prod.swap := Fast.snd.pair Fast.fst
  apply Fast₂.mk
  exact Fast.pair columnLe_fast (columnLe_fast.comp (hs.comp Fast.fst) (hs.comp Fast.snd))

theorem columnLe_spec (p : Pair) :
    columnLe (low p) (order (high p 1)) = decide (p.1 ≤ p.2) := by
  have ha := Nat.mod_two_of_bodd p.1
  have hb := Nat.mod_two_of_bodd p.2
  apply Bool.eq_iff_iff.mpr
  cases h : p.1.bodd <;> cases k : p.2.bodd <;>
    simp [columnLe, low, order, high, h, k] at ha hb ⊢ <;> omega

theorem columnOrder_spec (p : Pair) :
    columnOrder (low p) (order (high p 1)) = order p :=
  Prod.ext (columnLe_spec p) (columnLe_spec p.swap)

theorem Fast₂.binary_le : Fast₂ binary binary flag (fun m n => decide (m ≤ n)) := by
  have hr : Bound (length numerals) (fun p => (both flag flag (order p)).length) :=
    Bound.const _ 4
  have hh := Fast.columns_rec (F := order) columnOrder_fast columnOrder_spec hr
  exact Fast.fst.comp hh

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
