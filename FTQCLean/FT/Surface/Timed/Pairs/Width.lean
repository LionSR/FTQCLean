/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Logical

/-!
# Pairability at every source width

At most one extra data position is sufficient. It is an ordinary
zero of the same preparation circuit. The original logarithmic
width parameter is unchanged even at width zero.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Pad

variable {n k : ℕ} {Y : Type}
variable {p : ℕ}

def width (n : ℕ) := n / 2 * 2 + 1

theorem fits (n : ℕ) : Fits (width n) := by unfold Fits width; omega

theorem overhead (n : ℕ) : n ≤ width n ∧ width n ≤ n + 1 := by unfold width; omega

theorem steps (n k : ℕ) : Sweep.steps (width n) k = Sweep.steps n k := by
  have h : width n / 2 = n / 2 := by unfold width; omega
  simp only [Sweep.steps, Sweep.width, h]

inductive Shift (n : ℕ) : ℕ → Type
  | same : Shift n n
  | plus : Shift n (n + 1)

def choose (n : ℕ) : Shift n (width n) := by
  by_cases h : width n = n
  · rw [h]; exact .same
  · have e : width n = n + 1 := by have := overhead n; omega
    rw [e]
    exact .plus

namespace Shift

def bits : Shift n p → Logical.Bits n → Logical.Bits p
  | .same, x => x
  | .plus, x => Logical.extend x

def source : Shift n p → Logical.Circuit n Y k → Logical.Circuit p Y k
  | .same, P => P
  | .plus, P => circuit P

theorem correct [DecidableEq Y] (s : Shift n p) (P : Logical.Circuit n Y k) (x : Logical.Bits n) :
    (s.source P).law (Logical.ket (s.bits x)) = P.law (Logical.ket x) := by
  cases s with
  | same => rfl
  | plus => rw [source, bits, ← basis, law]

end Shift

end Pad

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
