/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Layers
import FTQCLean.FT.Readout.Parity

/-!
# Simultaneously optimal CNOT depth and count for repeated controls

Start each nonempty group with its input bit on wire zero and fresh
zeroes elsewhere. One program copies every word, with exactly one
CNOT per extra wire and depth the least `h` with `max a ≤ 2^h`.
Lower bounds allow arbitrary intermediate mixing between groups.
-/

open Finset

namespace PauliReadout

variable {κ : Type*} {a : κ → ℕ} {h : ℕ}

/-- Labels on the first `n` positions of each group, padded with zeroes. -/
def ramp (a : κ → ℕ) (n : ℕ) (b : κ → F2) (u : Wires a) : F2 :=
  if u.2.val < n then b u.1 else 0

theorem ramp_full (ha : ∀ j, a j ≤ 2 ^ h) (b : κ → F2) :
    ramp a (2 ^ h) b = copies a b := by
  funext u
  exact ite_eq_left (u.2.isLt.trans_le (ha _))

private def back (n : ℕ) (u : Wires a) : Wires a :=
  ⟨u.1, ⟨u.2.val - n, lt_of_le_of_lt (Nat.sub_le _ _) u.2.isLt⟩⟩

variable [Fintype κ]

/-- Simultaneously double each prefix, clipping at the group sizes. -/
def double (a : κ → ℕ) (n : ℕ) : Layer (Wires a) where
  targets := univ.filter fun u => n ≤ u.2.val ∧ u.2.val < 2 * n
  source := back n
  unique := by
    rintro ⟨j, x⟩ hx ⟨k, y⟩ hy he
    change (⟨j, _⟩ : Wires a) = ⟨k, _⟩ at he
    have hj : j = k := congrArg Sigma.fst he
    subst k
    have hxy : x.val - n = y.val - n := congrArg (fun u : Wires a => u.2.val) he
    have h₁ : n ≤ x.val := (mem_filter.mp hx).2.1
    have h₂ : n ≤ y.val := (mem_filter.mp hy).2.1
    rw [show x = y from Fin.ext (by omega)]
  disjoint := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and, back] at hu ⊢
    omega

theorem double_act [DecidableEq κ] (n : ℕ) (b : κ → F2) :
    (double a n).act (ramp a n b) = ramp a (2 * n) b := by
  funext u
  simp only [Layer.act, double, mem_filter, mem_univ, true_and, ramp, back]
  split_ifs <;> first | rfl | omega | simp_all

/-- All targets in the program are fresh. Consequently, every CNOT
contributes exactly one to the population on the all-ones test. -/
theorem double_size (a : κ → ℕ) (n : ℕ) :
    hammingNorm (ramp a (2 * n) 1) =
      hammingNorm (ramp a n 1) + #(double a n).targets := by
  classical
  let U := univ.filter fun u : Wires a => u.2.val < n
  have hu : Disjoint U (double a n).targets := by
    rw [disjoint_left]
    exact fun i h₁ h₂ => (not_le_of_gt (mem_filter.mp h₁).2) (mem_filter.mp h₂).2.1
  have hs (k : ℕ) : hammingNorm (ramp a k 1) = #(univ.filter fun u : Wires a => u.2.val < k) := by
    simp [hammingNorm, ramp]
  rw [hs, hs, ← card_union_of_disjoint hu]
  congr 1
  ext i
  simp only [U, double, mem_filter, mem_univ, true_and, mem_union]
  omega

/-- A particular program attaining both bounds. -/
def tree (a : κ → ℕ) : ℕ → List (Layer (Wires a))
  | 0 => []
  | n + 1 => double a (2 ^ n) :: tree a n

@[simp] theorem length_tree (a : κ → ℕ) (h : ℕ) : (tree a h).length = h := by
  induction h <;> simp_all [tree]

theorem tree_act [DecidableEq κ] (a : κ → ℕ) (h : ℕ) (b : κ → F2) :
    Layer.run (tree a h) (ramp a 1 b) = ramp a (2 ^ h) b := by
  induction h with
  | zero => simp [tree]
  | succ h ih => rw [tree, Layer.run_cons, ih, double_act, pow_succ']

theorem tree_size (a : κ → ℕ) (h : ℕ) :
    hammingNorm (ramp a (2 ^ h) 1) =
      hammingNorm (ramp a 1 1) + Layer.gates (tree a h) := by
  induction h with
  | zero => simp [tree, Layer.gates]
  | succ h ih =>
    rw [pow_succ', double_size, ih, tree, Layer.gates_cons]
    omega

theorem ramp_start (ha : ∀ j, 0 < a j) (b : κ → F2) :
    hammingNorm (ramp a 1 b) = hammingNorm b := by
  apply card_bij (fun u _ => u.1)
  · intro u hu
    have hb := (mem_filter.mp hu).2
    simp only [ramp, ne_eq, ite_eq_right_iff, not_forall] at hb
    exact mem_filter.mpr ⟨mem_univ _, hb.2⟩
  · rintro ⟨j, x⟩ hx ⟨k, y⟩ hy (h : j = k)
    subst k
    simp [ramp] at hx hy
    rw [show x = y from Fin.ext (by omega)]
  intro j hj
  refine ⟨⟨j, ⟨0, ha j⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
  simpa [ramp] using (mem_filter.mp hj).2

theorem copies_weight (a : κ → ℕ) (b : κ → F2) :
    hammingNorm (copies a b) = ∑ j, if b j ≠ 0 then a j else 0 := by
  rw [hammingNorm, card_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : b j = 0 <;> simp [copies, hj]

variable [DecidableEq κ]

/-- Fan out a computational basis input, with clean zero ancillas.
Linearity gives the action on arbitrary superpositions. -/
def Fanout (a : κ → ℕ) (L : List (Layer (Wires a))) : Prop :=
  ∀ b, Layer.run L (ramp a 1 b) = copies a b

theorem tree_fanout (ha : ∀ j, a j ≤ 2 ^ h) : Fanout a (tree a h) :=
  fun b => (tree_act a h b).trans (ramp_full ha b)

variable {L : List (Layer (Wires a))}

omit [Fintype κ] in
theorem Fanout.depth [Finite κ] (hL : Fanout a L) (ha : ∀ j, 0 < a j) (j : κ) :
    a j ≤ 2 ^ L.length := by
  let := Fintype.ofFinite κ
  have he := Layer.depth_bound L (ramp a 1 (Pi.single j 1))
  rw [hL, ramp_start ha, hammingNorm_single j one_ne_zero, mul_one, copies_weight] at he
  simpa using he

theorem Fanout.size (hL : Fanout a L) (ha : ∀ j, 0 < a j) :
    ∑ j, a j ≤ Fintype.card κ + Layer.gates L := by
  have he := Layer.size_bound L (ramp a 1 1)
  rw [hL, ramp_start ha, copies_weight] at he
  simpa [hammingNorm] using he

omit [DecidableEq κ] in
theorem tree_gates (ha : ∀ j, 0 < a j) (hb : ∀ j, a j ≤ 2 ^ h) :
    Fintype.card κ + Layer.gates (tree a h) = ∑ j, a j := by
  have he := tree_size a h
  rw [ramp_full hb, copies_weight, ramp_start ha] at he
  simpa [hammingNorm] using he.symm

/-- **Exact resource criterion for repetition** including integer
depth, width and gate count. -/
theorem fanout_iff (ha : ∀ j, 0 < a j) (h g : ℕ) :
    (∃ L : List (Layer (Wires a)), Fanout a L ∧ L.length ≤ h ∧ Layer.gates L ≤ g) ↔
      (∀ j, a j ≤ 2 ^ h) ∧ ∑ j, a j ≤ Fintype.card κ + g := by
  constructor
  · rintro ⟨L, hL, h₁, h₂⟩
    exact ⟨fun j => (hL.depth ha j).trans (Nat.pow_le_pow_right (by decide) h₁),
      (hL.size ha).trans (Nat.add_le_add_left h₂ _)⟩
  rintro ⟨h₁, h₂⟩
  rw [← tree_gates ha h₁] at h₂
  exact ⟨tree a h, tree_fanout h₁, (length_tree _ _).le, by omega⟩

end PauliReadout
