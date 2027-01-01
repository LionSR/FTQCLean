/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Execution

/-!
# At most one request per reserved block of rows

On any path, a T load uses one ordinary sweep and W additional
sweeps before consuming the output. Two such loads are separated
by at least this full interval, even when other instructions skip
the extra sweeps. The quotient of the row number by the interval
length is therefore strictly increasing along the requests.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Sweep.Latency.Concurrent

variable {n K k W N o : ℕ} {Y : Type} [DecidableEq Y]

def block (n W : ℕ) := 1 + pairs n W

theorem block_pos (n W : ℕ) : 0 < block n W := by unfold block; omega

def group (i : Fin (steps n W k)) : Fin (8 * k) :=
  ⟨i.val / block n W, (Nat.div_lt_iff_lt_mul (block_pos _ _)).mpr
    (by rw [Nat.mul_comm]; exact i.isLt)⟩

/-- A path specifies a possible decoded bit at each row. No restrictions
on these bits are necessary for separation of the requests. -/
def requests (W : ℕ) (bits : ℕ → F2) :
    {k : ℕ} → Controller (n + 1) 1 Y k → ℕ → List ℕ
  | _, .output _, _ => []
  | _, .step _ (.read _ .t) next, o =>
    let t := o + width n + W * width n
    t :: requests W bits (next (bits t)) (t + 1)
  | _, .step _ _ next, o =>
    let t := o + width n
    requests W bits (next (bits t)) (t + 1)

omit [DecidableEq Y] in
theorem requests_ordinary (bits : ℕ → F2) (c : Fin 1) (a : Act (n + 1))
    (free : Device.Clifford a) (next : F2 → Controller (n + 1) 1 Y k) :
    requests W bits (.step c a next) o =
      requests W bits (next (bits (o + width n))) (o + width n + 1) := by
  cases a with
  | gate | merge => rfl
  | read i x =>
    cases x with
    | zero | plus | y => rfl
    | t => exact (free rfl).elim

/-- Each reached factory has a complete preparation interval. All
other requests on the same path use different, later blocks. -/
theorem Executes.separated {D : Rows (K + 1)} {hn : 0 < n}
    {P : Controller (n + 1) 1 Y k} {U : Vector n (K + 1) → Y → ℝ}
    (e : Executes hn K W N D P o U) (bits : ℕ → F2) :
    (∀ i ∈ requests W bits P o, o + block n W ≤ i + 1 ∧ i < N ∧
      Timing.Production K W (D i).supply) ∧
    (requests W bits P o).Pairwise (fun i j => i / block n W < j / block n W) := by
  induction e with
  | out z fit => simp [requests]
  | @ordinary k o c a free next U fit tail ih =>
    rw [requests_ordinary _ _ _ free]
    obtain ⟨later, sorted⟩ := ih (bits (o + width n))
    refine ⟨?_, sorted⟩
    intro i hi
    obtain ⟨lo, rest⟩ := later i hi
    exact ⟨by omega, rest⟩
  | @load k o c i next U fit ready tail ih =>
    let t := o + width n + W * width n
    obtain ⟨later, sorted⟩ := ih (bits t)
    rw [requests]
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, sorted⟩⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact ⟨by unfold block pairs; omega, fit, ready⟩
      · obtain ⟨lo, rest⟩ := later j h
        exact ⟨by omega, rest⟩
    · intro j hj
      have lo := (later j hj).1
      have gap : t + block n W ≤ j := by unfold t; omega
      refine lt_of_lt_of_le ?_ (Nat.div_le_div_right gap)
      rw [Nat.add_div_right _ (block_pos _ _)]
      exact Nat.lt_succ_self _

end Sweep.Latency.Concurrent

end LatticeSurgery.Seam.Parallel.Register.Factory
