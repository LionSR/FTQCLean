/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Std

/-!
# Hierarchical support sparsity in Aharonov–Ben-Or

Sections 7.3–7.4 of Aharonov and Ben-Or, arXiv:quant-ph/9906129.
Leaves are locations. Rectangles have bounded branching and are represented
in a regular tree; a missing child can be padded with an empty support.
The same representation applies to the fixed-size blocks of encoded wires.

This file proves the support calculus, not the physical simulation
statement of Lemma 8.
-/

namespace FTQCLean.AharonovBenOr

/-- Count a finite Boolean family by peeling off its last entry. -/
def tally : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => tally (fun i : Fin n => f i.castSucc) + (if f (Fin.last n) then 1 else 0)

theorem tally_le_size {n : Nat} (f : Fin n → Bool) : tally f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      have h := ih (fun i => f i.castSucc)
      cases hlast : f (Fin.last n) <;> simp [tally, hlast] <;> omega

theorem tally_false (n : Nat) : tally (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tally, ih]

theorem tally_complement {n : Nat} (f : Fin n → Bool) :
    tally (fun i => !f i) + tally f = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h := ih (fun i => f i.castSucc)
      cases hlast : f (Fin.last n) <;> simp [tally, hlast] <;> omega

theorem tally_mono {n : Nat} {f g : Fin n → Bool}
    (h : ∀ i, f i = true → g i = true) : tally f ≤ tally g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      have h₁ := ih (fun i hi => h i.castSucc hi)
      have h₂ := h (Fin.last n)
      cases hf : f (Fin.last n) <;> cases hg : g (Fin.last n) <;>
        simp [tally, hf, hg] at h₂ ⊢ <;> omega

theorem tally_or_le {n : Nat} (f g : Fin n → Bool) :
    tally (fun i => f i || g i) ≤ tally f + tally g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      have h := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
      cases hf : f (Fin.last n) <;> cases hg : g (Fin.last n) <;>
        simp [tally, hf, hg] <;> omega

/-- An assignment of Boolean labels to leaves of a depth-`r`, arity-`m` tree.
Its labels can be fault flags or classical readout bits. -/
def Labels (m : Nat) : Nat → Type
  | 0 => Bool
  | r + 1 => Fin m → Labels m r

namespace Labels

/-- Pointwise binary operation on the leaf labels. -/
def zip {m : Nat} (f : Bool → Bool → Bool) :
    {r : Nat} → Labels m r → Labels m r → Labels m r
  | 0, x, y => f x y
  | _r + 1, x, y => fun i => zip f (x i) (y i)

/-- The same label at every leaf. -/
def constant {m : Nat} (b : Bool) : (r : Nat) → Labels m r
  | 0 => b
  | r + 1 => fun _ => constant b r

/-- A zero-level rectangle is bad precisely when it contains its one fault.
A higher-level rectangle is bad when more than `k` children are bad. -/
def bad {m : Nat} (k : Nat) : {r : Nat} → Labels m r → Bool
  | 0, x => x
  | _r + 1, x => decide (k < tally (fun i => bad k (x i)))

/-- Aharonov–Ben-Or Definitions 17 and 18, restricted to one root block. -/
def Sparse {m r : Nat} (k : Nat) (x : Labels m r) : Prop :=
  bad k x = false

theorem sparse_succ {m r k : Nat} (x : Labels m (r + 1)) :
    Sparse k x ↔ tally (fun i => bad k (x i)) ≤ k := by
  simp [Sparse, bad]

theorem sparse_empty {m r k : Nat} : Sparse k (constant (m := m) false r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [sparse_succ]
      simp only [constant, show bad k (constant (m := m) false r) = false from ih,
        tally_false]
      exact Nat.zero_le _

/-- Subadditivity of the hierarchy budget, as used for the deviation
triangle inequality immediately after Definition 17. -/
theorem sparse_union {m r k₁ k₂ : Nat} {x y : Labels m r}
    (hx : Sparse k₁ x) (hy : Sparse k₂ y) :
    Sparse (k₁ + k₂) (zip (· || ·) x y) := by
  induction r with
  | zero =>
      change x = false at hx
      change y = false at hy
      simp [hx, hy, Sparse, bad, zip]
  | succ r ih =>
      rw [sparse_succ] at hx hy ⊢
      have hchild : ∀ i : Fin m,
          bad (k₁ + k₂) (zip (· || ·) (x i) (y i)) = true →
          (bad k₁ (x i) || bad k₂ (y i)) = true := by
        intro i hi
        cases hxi : bad k₁ (x i) <;> cases hyi : bad k₂ (y i)
        · have hb := ih hxi hyi
          change bad (k₁ + k₂) (zip (· || ·) (x i) (y i)) = false at hb
          rw [hb] at hi
          contradiction
        all_goals rfl
      calc
        _ ≤ tally (fun i => bad k₁ (x i) || bad k₂ (y i)) := tally_mono hchild
        _ ≤ tally (fun i => bad k₁ (x i)) + tally (fun i => bad k₂ (y i)) :=
          tally_or_le _ _
        _ ≤ k₁ + k₂ := Nat.add_le_add hx hy

end Labels
end FTQCLean.AharonovBenOr
