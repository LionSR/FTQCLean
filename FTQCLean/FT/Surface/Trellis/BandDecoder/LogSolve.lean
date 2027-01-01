/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.ShortLaw

/-!
# One logarithmic deadline that suffices

At distance d at least 32, use four times the bit-length of d
reports. This is at most d reports. The failure probability is
at most 24 / d under the same physical support law, for every
horizon with at least that many reports.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Short

def width (m : ℕ) := 4 * (Nat.log 2 (m + 1) + 1)

theorem nonzero : 1 ≤ width m := by unfold width; omega

theorem fits (hm : 32 ≤ m + 1) : width m ≤ m + 1 := by
  have large : 5 ≤ Nat.log 2 (m + 1) :=
    Nat.le_log_of_pow_le (by decide) (show 2 ^ 5 ≤ m + 1 from hm)
  have h (a : ℕ) (ha : 5 ≤ a) : 4 * (a + 1) ≤ 2 ^ a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a _ ih => rw [pow_succ]; omega
  exact (h _ large).trans (Nat.pow_log_le_self _ (by omega))

theorem wide (m : ℕ) : (m + 1 : ℝ) ^ 4 ≤ 2 ^ width m := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 1)
  unfold width
  rw [Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h.le) 4

theorem error (hm : 32 ≤ m + 1) : cost m (width m - 1) target ≤ 24 / (m + 1 : ℝ) := by
  have a := nonzero (m := m)
  have t := fits hm
  refine (cost_bound (show width m - 1 ≤ m by omega)).trans ?_
  rw [Nat.sub_add_cancel a]
  calc
    _ ≤ 24 * (m + 1 : ℝ) ^ 3 / (m + 1 : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (wide m)
    _ = _ := by field_simp

theorem ready (ht : width m ≤ T + 1) :
    Commits (width m) (decide (m := m) (show width m - 1 ≤ T by omega)) := by
  intro o v h
  apply early
  intro i hi
  exact h i (by have := nonzero (m := m); omega)

noncomputable def policy (m : ℕ) (ht : width m ≤ T + 1) : Decision m T (width m) :=
  deterministic (ready ht)

theorem logarithmic {Ω : Type} [Fintype Ω] {p : ℝ}
    (path : Ω → Support m T) (labels : Ω → Location m T → Stamp)
    (μ : Ω → ℝ) (valid : IsProbDist μ)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (hp : 0 ≤ p)
    (hsmall : p ≤ rate) (hm : 32 ≤ m + 1) (ht : width m ≤ T + 1) :
    ∀ b, 1 - 24 / (m + 1 : ℝ) ≤
      ∑ ω, μ ω * ∑ o, born (Merged.draw path labels ω) b o * (policy m ht).answer o b := by
  intro b
  have hr : width m - 1 ≤ T := by omega
  exact (sub_le_sub_left (error hm) _).trans (reliable hr path labels μ valid noise hp hsmall b)

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
