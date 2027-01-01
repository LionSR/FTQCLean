/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import FTQCLean.FT.Readout.Clocks.Letters
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Depth and gate count of disjoint CNOT layers

The population of a computational basis word grows by at most a
factor of two in one layer, and by at most one per individual CNOT.
The input-output permutation of the program acts linearly on
amplitudes by a unitary product of the layer matrices.
-/

open Finset Matrix

namespace PauliReadout

/-- An arbitrary parallel layer of pairwise disjoint controlled NOTs.
The source function is used only on the target set. -/
structure Layer (X : Type*) where
  targets : Finset X
  source : X → X
  unique : Set.InjOn source ↑targets
  disjoint : ∀ i ∈ targets, source i ∉ targets

namespace Layer

variable {X : Type*} [DecidableEq X]

/-- Action on computational basis labels. -/
def act (l : Layer X) (x : X → F2) (i : X) : F2 :=
  if i ∈ l.targets then x i + x (l.source i) else x i

theorem invol (l : Layer X) : Function.Involutive l.act := by
  intro x
  funext i
  by_cases hi : i ∈ l.targets
  · simp [act, hi, l.disjoint i hi, add_assoc, F2.add_self]
  simp [act, hi]

def perm (l : Layer X) : Equiv.Perm (X → F2) := l.invol.toPerm

/-- A list in operator order, last layer first. -/
def run : List (Layer X) → Equiv.Perm (X → F2)
  | [] => 1
  | l :: L => l.perm * run L

@[simp] theorem run_nil (x : X → F2) : run [] x = x := rfl

theorem run_cons (l : Layer X) (L : List (Layer X)) (x : X → F2) :
    run (l :: L) x = l.act (run L x) := rfl

/-- Number of CNOTs in an entire program. -/
def gates (L : List (Layer X)) := (L.map fun l => #l.targets).sum

omit [DecidableEq X] in
theorem gates_cons (l : Layer X) (L : List (Layer X)) :
    gates (l :: L) = #l.targets + gates L := rfl

variable [Fintype X]

/-- Both restrictions on support growth in one layer. -/
theorem growth (l : Layer X) (x : X → F2) :
    hammingNorm (l.act x) ≤ hammingNorm x + min (hammingNorm x) #l.targets := by
  let S := univ.filter fun i => x i ≠ 0
  let T := l.targets.filter fun i => x (l.source i) ≠ 0
  have ht : #T ≤ #S := by
    rw [← card_image_of_injOn (f := l.source)
      (l.unique.mono (show (T : Set X) ⊆ ↑l.targets from filter_subset _ _))]
    apply card_le_card
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  refine le_trans ?_ ((card_union_le S T).trans
    (Nat.add_le_add_left (le_min ht (card_le_card (filter_subset _ _))) _))
  apply card_le_card
  intro i hi
  have hn := (mem_filter.mp hi).2
  by_cases hx : x i = 0
  · apply mem_union_right
    by_cases h : i ∈ l.targets
    · exact mem_filter.mpr ⟨h, by simpa [act, h, hx] using hn⟩
    simp [act, h, hx] at hn
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx⟩)

/-- A depth bound that applies even if the program uses wires
outside the desired output group as temporary workspace. -/
theorem depth_bound (L : List (Layer X)) (x : X → F2) :
    hammingNorm (run L x) ≤ 2 ^ L.length * hammingNorm x := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [run_cons, List.length_cons, pow_succ', mul_assoc]
    exact (l.growth _).trans (by rw [two_mul]; gcongr; exact min_le_of_left_le ih)

/-- Additive lower bound from the input and output populations. -/
theorem size_bound (L : List (Layer X)) (x : X → F2) :
    hammingNorm (run L x) ≤ hammingNorm x + gates L := by
  induction L with
  | nil => simp [gates]
  | cons l L ih =>
    rw [run_cons, gates_cons]
    have := l.growth (run L x)
    omega

noncomputable section

/-- On amplitudes one uses the inverse permutation to look up the input. -/
def matrix (L : List (Layer X)) := ((run L)⁻¹).permMatrix ℂ

theorem matrix_cons (l : Layer X) (L : List (Layer X)) :
    matrix (l :: L) = matrix [l] * matrix L := by
  simp only [matrix, run, mul_one, _root_.mul_inv_rev, permMatrix_mul]

theorem matrix_unitary (L : List (Layer X)) : (matrix L)ᴴ * matrix L = 1 := by
  rw [matrix, conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem matrix_apply (L : List (Layer X)) (v : (X → F2) → ℂ) (x : X → F2) :
    (matrix L *ᵥ v) (run L x) = v x := by
  simp [matrix, permMatrix_mulVec]

end

end Layer
end PauliReadout
