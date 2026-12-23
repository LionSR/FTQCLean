/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Select
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.History

/-!
# Lengths and numbers of enumerated words

The bounds are independent of the success of any comparison.
They apply even to malformed input names.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

def Short (l : Table Γ) (L : ℕ) := ∀ w ∈ l, w.length ≤ L

theorem Short.mono {l : Table Γ} (h : Short l a) (hle : a ≤ b) :
    Short l b := fun w hw => (h w hw).trans hle

theorem Short.selection {l : Table Γ} (h : Short l a)
    (x : Input Γ d) (b k : ℕ) (Y : Grid d) : (select x b k Y l).length ≤ a := by
  rcases pick_mem (fun w => Grid.close 7 (evaluate x b k w) Y) l with hm | he
  · exact h _ hm
  rw [select, he]
  exact Nat.zero_le _

theorem cross_length (f : Word Γ → Word Γ → Word Γ) (l r : Table Γ) :
    (cross f l r).length = l.length * r.length := by
  unfold cross
  induction l with
  | nil => simp
  | cons u l ih => rw [List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, ih, Nat.add_mul, one_mul, add_comm]

theorem Short.chain {l r : Table Γ} (h : Short l a) (g : Short r b) :
    Short (chain l r) (a + b) := by
  intro w hw
  obtain ⟨u, hu, huv⟩ := List.mem_flatMap.mp hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp huv
  rw [List.length_append]
  exact Nat.add_le_add (h u hu) (g v hv)

theorem powers_length (l : Table Γ) (m : ℕ) :
    (powers l m).length = l.length ^ m := by
  induction m with
  | zero => simp [powers]
  | succ m ih => rw [powers, chain, cross_length, ih, pow_succ']

theorem Short.powers_bound {l : Table Γ} (h : Short l a) (m : ℕ) :
    Short (powers l m) (m * a) := by
  induction m with
  | zero => simp [powers, Short]
  | succ m ih => rw [powers, Nat.succ_mul, Nat.add_comm]; exact h.chain ih

end

end FTQCLean.AharonovBenOr.FinitePrecision
