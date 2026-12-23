/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Expansion
import FTQCLean.FT.AharonovBenOr.Foundation.PhysicalAccuracy

/-!
# Connecting the threshold tree to the actual executed vertices

The circuit interpreter associates child addresses left to right.
The probability calculation uses a root and a right-associated tree.
The explicit equivalence below proves that every gate replacement
reads exactly its prescribed physical flag.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock

variable {m k r : ℕ} {J L : Type}

def address (m : ℕ) : (r : ℕ) → (J : Type) → sites m r J ≃ J × Address m r
  | 0, _ => ⟨fun j => (j, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩
  | r + 1, J => (address m r (J × Fin m)).trans (Equiv.prodAssoc _ _ _)

theorem flatten_get (a : J → Labels m r) (x : sites m r J) :
    flatten m r a x = Address.get (a (address m r J x).1) (address m r J x).2 := by
  induction r generalizing J with
  | zero => rfl
  | succ r ih => exact ih (descendants a) x

variable [DecidableEq J]

def marks (F : Finset (J × Address m r)) (j : J) : Labels m r :=
  Address.faultLabels (slot m r j) F

theorem flatten_marks (F : Finset (J × Address m r)) (x : sites m r J) :
    flatten m r (marks F) x = decide (address m r J x ∈ F) := by
  rw [flatten_get, marks, Address.faultLabels, Address.get_label]
  rfl

variable [Fintype J]

theorem classified (F : Finset (J × Address m r)) :
    classify k F = ∅ ↔ ∀ j, Labels.Sparse k (marks F j) := by
  simp [classify, marks, Labels.Sparse, eq_empty_iff_forall_notMem]

variable [DecidableEq L]

theorem physical_hit (wire : J × Address m r → Option L) (F : Finset L) (x : sites m r J) :
    flatten m r (marks (pull wire F)) x = true ↔
      ∃ a ∈ F, wire (address m r J x) = some a := by
  rw [flatten_marks, decide_eq_true_eq, mem_pull]

end

end FTQCLean.AharonovBenOr.LevelReduction
