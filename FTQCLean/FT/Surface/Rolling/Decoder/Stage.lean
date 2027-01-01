/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Step

/-!
# A stage aimed at one neighboring check

Throughout this stage the hardware may flip only the indicated
Z report in the component being followed. All other Pauli
coordinates remain unrestricted. Once the decoder reaches the
new endpoint, further pulses at that same check cannot undo it.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q] {T : ℕ}
    (A : Checks P Q) (r : Fin (T + 1) → Q → F2) (b : ℕ)
    (base x y : P → F2)
    {i : Fin (T + 2)}

def Targets (i : Fin (T + 2)) : Prop :=
  ∀ j ∈ visible T i.val b, r j = A.H *ᵥ base ∨ r j = A.H *ᵥ base + A.H *ᵥ y

theorem stays (atY : At A r b base y i.val)
    (deep : Deep A.H b (A.H *ᵥ y)) (one : hammingNorm (A.H *ᵥ y) = 1)
    (pulses : Targets A r b base y i) :
    At A r b base y (i.val + 1) := by
  have e : jump A.H r b i = 0 := by
    apply still _ _ _ _ _ deep one
    intro j hj
    rw [adjusted_eq _ _ _ _ _ atY]
    rcases pulses j hj with h|h
    · exact Or.inl (by rw [h, F2.vec_add_self, zero_add])
    exact Or.inr (by rw [h, add_right_comm (A.H *ᵥ base),
      F2.vec_add_self, zero_add, F2.vec_add_self])
  unfold At
  rw [next_site, e, add_zero]
  exact atY

theorem shape (atX : At A r b base x i.val) (pulses : Targets A r b base y i) :
    ∀ j ∈ visible T i.val b,
      adjusted A.H r b i j = A.H *ᵥ x ∨ adjusted A.H r b i j = A.H *ᵥ x + A.H *ᵥ y := by
  intro j hj
  rw [adjusted_eq _ _ _ _ _ atX]
  rcases pulses j hj with h|h
  · exact Or.inl (by rw [h, F2.vec_add_self, zero_add])
  exact Or.inr (by rw [h, add_right_comm (A.H *ᵥ base),
      F2.vec_add_self, zero_add, add_comm])

structure Link : Prop where
  distance : 2 < A.distance
  step : hammingNorm (x + y) = 1
  left : Deep A.H b (A.H *ᵥ x)
  right : Deep A.H b (A.H *ᵥ y)
  sites : Neighbor A.H (A.H *ᵥ x) (A.H *ᵥ y)

variable (edge : Link A b x y) (pulses : Targets A r b base y i)
include edge pulses

theorem stays_or_advances (atX : At A r b base x i.val) :
    At A r b base x (i.val + 1) ∨ At A r b base y (i.val + 1) := by
  have h := shape _ _ _ _ _ _ atX pulses
  rcases alternatives _ _ _ _ _ _ edge.left edge.sites h with e|e
  · left
    unfold At
    rw [next_site, e, add_zero]
    exact atX
  exact Or.inr (landed _ _ _ _ _ _ atX edge.distance edge.step e)

theorem advances (atX : At A r b base x i.val)
    (j : Fin (T + 1)) (time : j.val = i.val) (hit : r j = A.H *ᵥ base + A.H *ᵥ y) :
    At A r b base y (i.val + 1) := by
  have e : adjusted A.H r b i j = A.H *ᵥ x + A.H *ᵥ y := by
    rw [adjusted_eq _ _ _ _ _ atX, hit, add_right_comm (A.H *ᵥ base),
      F2.vec_add_self, zero_add, add_comm]
  exact landed _ _ _ _ _ _ atX edge.distance edge.step
    (immediate _ _ _ _ _ _ edge.left edge.sites (shape _ _ _ _ _ _ atX pulses) j time e)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
