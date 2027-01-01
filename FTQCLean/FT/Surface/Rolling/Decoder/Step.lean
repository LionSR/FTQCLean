/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Decision

/-!
# A carried syndrome and its logical frame

Follow the base physical X error plus all emitted increments.
Equal syndromes alone would not control the logical observable.
A step between two consecutive prefixes is certified in both
coordinates by the distance of the prepared patch.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q] {T : ℕ}
    (A : Checks P Q) (r : Fin (T + 1) → Q → F2) (b : ℕ)
    (base x y : P → F2)

noncomputable def site (t : ℕ) :=
  base + prior t (emitted A.H r b)

def At (t : ℕ) : Prop := A.state true (site A r b base t) = A.state true x

theorem at_zero : At A r b base base 0 := by simp [At, site, prior_zero]

theorem next_site (i : Fin (T + 2)) :
    site A r b base (i.val + 1) = site A r b base i.val + jump A.H r b i := by
  rw [site, prior_step, site, jump, add_assoc]

theorem adjusted_eq {i : Fin (T + 2)} (atX : At A r b base x i.val) (j : Fin (T + 1)) :
    adjusted A.H r b i j = r j + A.H *ᵥ base + A.H *ᵥ x := by
  have e : A.H *ᵥ (base + prior i.val (emitted A.H r b)) = A.H *ᵥ x :=
    congrArg Prod.fst atX
  rw [adjusted, ← e, Matrix.mulVec_add, add_assoc, ← add_assoc (A.H *ᵥ base),
    F2.vec_add_self, zero_add]

omit [DecidableEq Q] in
theorem same_state (hd : 2 < A.distance) {j k : P → F2}
    (one : hammingNorm j = 1) (two : hammingNorm k = 1) (eq : A.H *ᵥ j = A.H *ᵥ k) :
    A.state true j = A.state true k := by
  have h : A.H *ᵥ (j + k) = 0 := by rw [Matrix.mulVec_add, eq, F2.vec_add_self]
  have w := hammingNorm_add_le j k
  have e := A.protects _ h (by omega)
  rw [dotProduct_add] at e
  refine Prod.ext eq ?_
  exact add_right_cancel (e.trans (CharTwo.add_self_eq_zero _).symm)

theorem landed {i : Fin (T + 2)} (atX : At A r b base x i.val)
    (hd : 2 < A.distance) (step : hammingNorm (x + y) = 1)
    (move : Lands A.H (A.H *ᵥ x) (A.H *ᵥ y) (jump A.H r b i)) :
    At A r b base y (i.val + 1) := by
  have h := same_state A hd move.1 step (by rw [Matrix.mulVec_add]; exact move.2)
  unfold At at atX
  unfold At
  rw [next_site, map_add, atX, h, ← map_add, ← add_assoc, F2.vec_add_self, zero_add]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
