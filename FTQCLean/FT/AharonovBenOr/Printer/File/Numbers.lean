/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Format
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Grid

/-!
# Order the external ports independently of internal choices

An input or output has one number for each port, starting at zero.
Parallel composition concatenates the orders. A replacement by blocks
uses the site as the low digit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

structure Numbering {A : Ports} (x : A → ℕ) : Prop where
  lt : ∀ i, x i < Fintype.card A
  inj : Function.Injective x

def concatenate {A B : Ports} (x : A → ℕ) (y : B → ℕ) : side A B → ℕ :=
  Sum.elim x fun j => Fintype.card A + y j

def productOrder {A B : Ports} (x : A → ℕ) (y : B → ℕ) (j : grid A B) : ℕ :=
  x j.1 * Fintype.card B + y j.2

def blocksOf {A : Ports} (S : Ports) (x : A → ℕ) : grid A S → ℕ :=
  productOrder x (position S)

theorem natural_order (A : Ports) : Numbering (A := A) (position A) :=
  ⟨fun i => (Fintype.equivFin A i).isLt,
    fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)⟩

variable {x : A → ℕ} {y : B → ℕ}

theorem Numbering.along (h : Numbering (A := A) x) (e : C ≃ A) :
    Numbering (A := C) (x ∘ e) := by
  refine ⟨fun i => ?_, h.inj.comp e.injective⟩
  rw [Fintype.card_congr e]
  exact h.lt _

theorem Numbering.side (h : Numbering (A := A) x) (g : Numbering (A := B) y) :
    Numbering (A := LevelReduction.side A B) (concatenate x y) := by
  constructor
  · rw [show Fintype.card (LevelReduction.side A B) =
      Fintype.card A + Fintype.card B from Fintype.card_sum]
    rintro (i | j)
    · exact lt_of_lt_of_le (h.lt i) (Nat.le_add_right _ _)
    exact Nat.add_lt_add_left (g.lt j) _
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (h.inj he)
  · change x i = Fintype.card A + y j at he
    exact (((h.lt i).trans_le (Nat.le_add_right _ (y j))).ne he).elim
  · change Fintype.card A + y i = x j at he
    exact (((h.lt j).trans_le (Nat.le_add_right _ (y i))).ne he.symm).elim
  exact congrArg Sum.inr (g.inj (Nat.add_left_cancel he))

theorem digit_inj {a b c e : ℕ} (ha : a < n) (hb : b < n)
    (h : c * n + a = e * n + b) : c = e ∧ a = b := by
  have aux (u v i j : ℕ) (hi : i < n) (hl : u < v) :
      u * n + i < v * n + j := by
    have := Nat.mul_le_mul_right n (show u + 1 ≤ v from hl)
    rw [Nat.add_mul, one_mul] at this
    omega
  rcases lt_trichotomy c e with hc | rfl | hc
  · exact ((aux _ _ _ b ha hc).ne h).elim
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  exact ((aux _ _ _ a hb hc).ne h.symm).elim

theorem Numbering.product (h : Numbering (A := A) x) (g : Numbering (A := B) y) :
    Numbering (A := grid A B) (productOrder x y) := by
  constructor
  · intro i
    rw [grid_card]
    have he := Nat.mul_le_mul_right (Fintype.card B) (h.lt i.1)
    rw [Nat.succ_mul] at he
    exact (Nat.add_lt_add_left (g.lt i.2) _).trans_le he
  intro i j he
  have hh := digit_inj (g.lt i.2) (g.lt j.2) he
  exact Prod.ext (h.inj hh.1) (g.inj hh.2)

theorem Numbering.blocks (h : Numbering (A := A) x) (S : Ports) :
    Numbering (A := grid A S) (blocksOf S x) :=
  h.product (natural_order _)

def Numbering.rank (h : Numbering (A := A) x) : A ≃ Fin (Fintype.card A) :=
  Equiv.ofBijective (fun i => ⟨x i, h.lt i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => h.inj (congrArg Fin.val e), (Fintype.card_fin _).symm⟩)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
