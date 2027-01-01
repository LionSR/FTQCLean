/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Capacity

/-!
# The rolling state during a solve

Keep the old queue, boundary and accumulators while testing
candidates. The only new input to the commit is the next raw word.
The state during the solve includes the slice index, so the count
applies even if that index is stored at run time.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (rows band slide)

abbrev Work (i : ℕ) :=
  A.Store known b i × Search.State ((band A.H known (Fintype.card P)).Rows i b)
    ((band A.H known (Fintype.card P)).Sites i b)

abbrev Active := Σ i : Fin (Fintype.card P + 2), A.Work known b i.val

instance finiteWork [DecidableEq P] (i : ℕ) : Fintype (A.Work known b i) :=
  inferInstanceAs (Fintype (A.Store known b i × Search.State
    ((band A.H known (Fintype.card P)).Rows i b) ((band A.H known (Fintype.card P)).Sites i b)))

def tests (i : ℕ) := 2 ^ Fintype.card ((band A.H known (Fintype.card P)).Sites i b)

noncomputable def beginAt (i : ℕ) (s : A.Store known b i) : A.Work known b i :=
  let D := band A.H known (Fintype.card P)
  (s, Search.start (D.residual i b s.2.2.1 (rows A.H known _ i s.1)))

noncomputable def testNext (i : ℕ) (u : A.Work known b i) : A.Work known b i :=
  let D := band A.H known (Fintype.card P)
  (u.1, Search.tick (D.mat i b) (Fintype.equivFin _) u.2)

def commitAt (i : ℕ) (u : A.Work known b i) (new : Q → F2) : A.Store known b (i + 1) :=
  let D := band A.H known (Fintype.card P)
  let z : D.Layer i → F2 := fun v =>
    u.2.2.2 ⟨v.val, v.property.ge, v.property.trans_lt (by omega)⟩
  (slide u.1.1 new, u.1.2.1, D.pass i z, u.1.2.2.2 + A.summary (D.stamp i z))

theorem running (i : ℕ) (s : A.Store known b i) (k : ℕ) :
    let D := band A.H known (Fintype.card P)
    (A.testNext known b i)^[k] (A.beginAt known b i s) =
      (s, Search.run (D.mat i b) (Fintype.equivFin _)
        (D.residual i b s.2.2.1 (rows A.H known _ i s.1)) k) := by
  intro D
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Search.next]
    rfl

theorem iterates (i : ℕ) (s : A.Store known b i) (new : Q → F2) :
    A.advance known b i s new =
      A.commitAt known b i
        ((A.testNext known b i)^[A.tests known b i] (A.beginAt known b i s)) new := by
  rw [running]
  rfl

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
