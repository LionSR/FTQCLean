/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Terminal

/-!
# Irrevocable spatial frame updates at a short operation

At an open cut use the signal of a cheapest frontier entry.
Commit the difference from the previous frame. The crossing
readout edge is the current report plus the syndrome of the
new frame, so it can be recovered from the register. At the
last sheet replace the open signal with the terminal correction
and use the same difference rule. No emitted increment is edited.
The auxiliary cost table can represent other paths. In particular
the emitted path need not have minimum total weight.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

variable {P Q : Type} [Fintype P] {k : ℕ}

/-- An open cut, before imposing a terminal row. -/
noncomputable def best (a : Book Q P k) := least fun s => (a s).val

noncomputable def provisional (s : Register Q P k) : Word P := (best s.2).2

omit [Fintype P] in
theorem best_le (a : Book Q P k) (s : Key Q P) : (a (best a)).val ≤ (a s).val :=
  least_le (fun t => (a t).val) s

omit [Fintype P] in
theorem started : provisional (0, emptyBook Q P k) = (0 : Word P) := by
  classical
  have a := best_le (emptyBook Q P k) 0
  have h : best (emptyBook Q P k) = 0 := by
    by_contra ne
    simp [emptyBook, clip, ne] at a
  exact congrArg Prod.snd h

variable (H : Matrix Q P F2) (s u : Register Q P k)

noncomputable def pending : Word Q := s.1 + H *ᵥ provisional s

noncomputable def delta (x : Word P) := provisional s + x

omit [Fintype P] in
theorem accumulated (x : Word P) : provisional s + delta s x = x := by
  rw [delta, ← add_assoc, F2.vec_add_self, zero_add]

theorem sealed :
    H *ᵥ delta s (provisional u) + pending H u = u.1 + s.1 + pending H s := by
  rw [delta, Matrix.mulVec_add, pending, pending, add_add_add_comm, F2.vec_add_self, add_zero,
    add_assoc u.1, ← add_assoc s.1, F2.vec_add_self, zero_add, add_comm]

theorem terminated (w : Word Q) (x : Word P) (h : H *ᵥ x = w) :
    provisional s + delta s x = x ∧ H *ᵥ delta s x = w + s.1 + pending H s := by
  refine ⟨accumulated _ _, ?_⟩
  rw [delta, Matrix.mulVec_add, h, pending, add_assoc w, ← add_assoc s.1,
    F2.vec_add_self, zero_add, add_comm]

variable {N : ℕ} {O V : Type} [Fintype Q] [Fintype O] [Fintype V]
    {D : DistProblem (Fin N × Q) O V} (B : Port D P)

theorem Port.commit (first : Word Q → Word Q) (i : ℕ) (r : Word Q) :
    let next := B.push first i s r
    let x := delta s (provisional next)
    provisional s + x = provisional next ∧
      H *ᵥ x + pending H next = r + s.1 + pending H s :=
  ⟨accumulated s _, sealed H s _⟩

end SurfaceComputation.Frontier
