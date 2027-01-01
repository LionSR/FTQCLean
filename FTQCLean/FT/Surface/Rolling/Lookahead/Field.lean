/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Upper

/-!
# The lower-bound instance belongs to the upper-bound class

Split a product of native supports by probe. Every marginal is
the exact Bernoulli law. The construction does not choose any
mark using even the support of another probe.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
open Memory.Extraction (Stamp)

open ToggleLaw

variable {m k : ℕ} {p : ℝ}

abbrev Field (m k : ℕ) := Fin k → Finset (Joint.Scene m)

noncomputable def iid (p : ℝ) (T : Field m k) := ∏ i, weight p (T i)

noncomputable def selected (m b : ℕ) (i : Fin k) : Source (Field m k) m where
  path T := T i
  mark _ := Wiring.label (square m) (Row.plan m b (Row.stages m b))
  flips T := Joint.mask (T i)
  fit T q hq := by
    by_contra a
    exact F2.mem_support.mp hq (ite_eq_right a)

theorem iid_prob (hp : 0 ≤ p) (hu : p ≤ 1) (m k : ℕ) :
    IsProbDist (iid (m := m) (k := k) p) := by
  constructor
  · exact fun T => prod_nonneg fun i _ =>
      faultWeight_nonneg (fun _ => hp) (fun _ => hu) (T i)
  unfold iid
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun _ _ => sum_faultWeight _

theorem marginal (p : ℝ) (m : ℕ) (i : Fin k) :
    fiberWeight (fun T : Field m k => T i) (iid p) = weight p := by
  funext S
  let h (j : Fin k) (L : Finset (Joint.Scene m)) := if j = i ∧ L ≠ S then 0 else weight p L
  have a (T : Field m k) : (if T i = S then iid p T else 0) = ∏ j, h j (T j) := by
    by_cases e : T i = S
    · rw [ite_eq_left e]
      refine prod_congr rfl fun j _ => (ite_eq_right ?_).symm
      rintro ⟨rfl,g⟩
      exact g e
    rw [ite_eq_right e]
    exact (prod_eq_zero (mem_univ i) (show h i (T i) = 0 from ite_eq_left ⟨rfl,e⟩)).symm
  rw [fiberWeight, sum_filter]
  simp_rw [a]
  rw [← Fintype.prod_sum, prod_eq_single i]
  · simp [h]
  · intro j _ ne
    simp [h, ne, weight, sum_faultWeight]
  simp

theorem eligible (hp : 0 ≤ p) (hu : p ≤ 1) (m b k : ℕ) :
    Local (selected (k := k) m b) (iid p) p := by
  intro i
  change IsLocalStochastic (fiberWeight (fun T : Field m k => T i) (iid p)) _
  rw [marginal]
  exact isLocalStochastic_faultWeight (fun _ => hp) (fun _ => hu)

theorem agreement (m b k : ℕ) (p : ℝ) :
    law (selected (k := k) m b) b (iid p) =
      Row.trials (fun _ => m) (fun _ => b) p := by
  funext y
  rw [Row.trials]
  simp_rw [← Joint.one_draw p b m]
  unfold mix
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [iid, record, ← prod_mul_distrib]
  rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified
