/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Stage

/-!
# Propagation through all opportunities in a stage

Before the first hit the frame may already have moved. Once
a hit has been processed the old endpoint is no longer possible.
Unlimited clean rounds after the last stage preserve the new
endpoint through the unmeasured final data slot.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q] {T : ℕ}
    (A : Checks P Q) (r : Fin (T + 1) → Q → F2) (b : ℕ)
    (base x y : P → F2)
    {s t : ℕ}

theorem across (edge : Link A b x y) (ht : t ≤ T + 2)
    (start : At A r b base x s)
    (aim : ∀ i : Fin (T + 2), s ≤ i.val → i.val < t → Targets A r b base y i)
    (j : Fin (T + 1)) (hs : s ≤ j.val) (hj : j.val < t)
    (hit : r j = A.H *ᵥ base + A.H *ᵥ y) :
    At A r b base y t := by
  have go (n : ℕ) (lo : s ≤ n) (hi : n ≤ t) :
      At A r b base y n ∨ (At A r b base x n ∧ n ≤ j.val) := by
    induction n, lo using Nat.le_induction with
    | base => exact Or.inr ⟨start, hs⟩
    | succ n lo ih =>
      let i : Fin (T + 2) := ⟨n, by omega⟩
      have e := aim i lo hi
      rcases ih (by omega) with u|⟨u,v⟩
      · exact Or.inl (stays A r b base y (i := i) u edge.right edge.sites.finish e)
      by_cases last : j.val = n
      · exact Or.inl (advances A r b base x y (i := i) edge e u j last hit)
      rcases stays_or_advances A r b base x y (i := i) edge e u with a|a
      · exact Or.inr ⟨a, by omega⟩
      exact Or.inl a
  exact (go t (by omega) le_rfl).resolve_right fun h => (not_le_of_gt hj) h.2

theorem rest (hs : s ≤ T + 2) (start : At A r b base x s)
    (deep : Deep A.H b (A.H *ᵥ x)) (one : hammingNorm (A.H *ᵥ x) = 1)
    (quiet : ∀ j : Fin (T + 1), s ≤ j.val → r j = A.H *ᵥ base) :
    A.state true (base + final (emitted A.H r b)) = A.state true x := by
  have go (n : ℕ) (lo : s ≤ n) (hi : n ≤ T + 2) : At A r b base x n := by
    induction n, lo using Nat.le_induction with
    | base => exact start
    | succ n lo ih =>
      let i : Fin (T + 2) := ⟨n, by omega⟩
      exact stays A r b base x (i := i) (ih (by omega)) deep one fun j hj =>
        Or.inl (quiet j (lo.trans (mem_filter.mp hj).2.1))
  have a := go _ hs le_rfl
  rwa [At, site, prior_last] at a

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
