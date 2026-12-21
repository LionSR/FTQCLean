/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowCapacity

/-!
# Space and lookahead certificates for the feedback rule

Between advances the state of either check family takes at most
3(d+6)d² bits. A local solve has at most 3(d+1)d² rows and twice
as many columns. No bound on its runtime or scratch space follows.
The carry and summary after committing through slice i depend only
on the actual raw reports up to and including i+d.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

variable [DecidableEq P]

structure Local : Prop where
  implemented : ∀ r, A.buffered known b r =
    A.finish known b (A.drive known b r (Fintype.card P + 2))
  state : ∀ i, Fintype.card (A.Store known b i) ≤ 2 ^ (3 * (b + 6) * b ^ 2)
  checks : ∀ i, Fintype.card ((band A.H known (Fintype.card P)).Rows i b) ≤
    3 * (b + 1) * b ^ 2
  sites : ∀ i, Fintype.card ((band A.H known (Fintype.card P)).Sites i b) ≤
    6 * (b + 1) * b ^ 2
  causal : ∀ i (r s : Reports P Q), (∀ j : Fin (Fintype.card P + 1), j.val ≤ i + b → r j = s j) →
    (A.drive known b r (i + 1)).2.2 = (A.drive known b s (i + 1)).2.2

theorem locality (size : Fintype.card P + 1 ≤ 3 * b ^ 2) : A.Local known b where
  implemented := A.one_pass known b
  state i := (A.stored known b i).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left (b + 6) (show Fintype.card P ≤ 3 * b ^ 2 by omega)).trans_eq
      (by ring)))
  checks i := (A.rows_size known b i).trans
    ((Nat.mul_le_mul_left (b + 1) (show Fintype.card P ≤ 3 * b ^ 2 by omega)).trans_eq
      (by ring))
  sites i := (A.sites_size known b i).trans
    ((Nat.mul_le_mul_left (b + 1) (Nat.mul_le_mul_left 2
      (show Fintype.card P ≤ 3 * b ^ 2 by omega))).trans_eq (by ring))
  causal i r s h := by
    rw [drive_eq, drive_eq]
    exact Detector.observed A.H known b (i + 1) (fun j hj => h j (by omega)) A.summary

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
