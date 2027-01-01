/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.During

/-!
# Space and lookahead certificates for the feedback rule

Between advances the state of either check family takes at most
3(d+6)d² bits. A local solve has at most 3(d+1)d² rows and twice
as many columns. Its counter, residual and current best pattern fit
in 15(d+1)d²+1 bits. One step tests a candidate against a fixed
matrix. Arithmetic inside a step and classical latency are unpriced.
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
  solve : ∀ i, A.Trial known b i
  step : ∀ i s new, A.advance known b i s new =
    A.commitAt known b i
      ((A.testNext known b i)^[A.tests known b i] (A.beginAt known b i s)) new
  peak : Fintype.card (A.Active known b) ≤ 2 ^ ((18 * b + 36) * b ^ 2 + 1)
  total : A.cost known b ≤ (3 * b ^ 2 + 1) * 2 ^ (6 * (b + 1) * b ^ 2)
  halt : ∀ r, (A.step known b r)^[A.duration known b] (A.idle known b) =
    .inr (.inr (A.buffered known b r))
  order : ∀ r, A.logReads known b r (A.duration known b) = List.range (Fintype.card P + 1)
  live : ∀ r i, i ≤ Fintype.card P + 2 →
    A.During known b r (A.launch known b i (A.drive known b r i))
  exact_cost : ∀ r, A.work known b r (Fintype.card P + 1) = A.cost known b
  fixed : ∀ r s t, A.request known b ((A.step known b r)^[t] (A.idle known b)) =
    A.request known b ((A.step known b s)^[t] (A.idle known b))
  register : Nonempty P →
    Fintype.card (A.Machine known b) ≤ 2 ^ ((6 * b + 12) * Fintype.card P + 2)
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
  solve := A.trial known b size
  step := A.iterates known b
  peak := A.peak known b size
  total := A.total_trials known b size
  halt := A.returns known b
  order := A.reads known b
  live := A.during known b
  exact_cost := A.work_eq known b
  fixed := A.predictable known b
  register := A.machine_area known b
  causal i r s h := by
    rw [drive_eq, drive_eq]
    exact Detector.observed A.H known b (i + 1) (fun j hj => h j (by omega)) A.summary

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
