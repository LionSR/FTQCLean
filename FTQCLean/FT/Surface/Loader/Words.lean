/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Envelope

/-!
# Ambiguous coordinates on a word of independent preparations

Different calls may have different distances and lookaheads.
The comparison changes the input as well as the support.
Retaining the original desired answer makes the map injective.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {k : ℕ} {p : ℝ} (m b : Fin k → ℕ)

abbrev Bits (k : ℕ) := Fin k → F2

abbrev Field (m : Fin k → ℕ) := (i : Fin k) → Finset (Row.Site (m i))

noncomputable def probability (p : ℝ) (S : Field m) := ∏ i, weight p (S i)

noncomputable def allowance (p : ℝ) (S : Field m) := ∏ i, cap (S i) p (b i)

noncomputable def shifted (x : Bits k) (S : Field m) : Bits k :=
  fun i => switch (S i) (b i) (x i)

noncomputable def reduced (S : Field m) : Field m :=
  fun i => reduce (S i) (b i)

noncomputable def pair :
    (Bits k × Field m) ↪ (Bits k × Field m) × Bits k where
  toFun z := ((shifted m b z.1 z.2,reduced m b z.2),z.1)
  inj' := by
    rintro ⟨x,S⟩ ⟨y,T⟩ e
    obtain ⟨e,rfl⟩ := Prod.mk.inj e
    obtain ⟨a,c⟩ := Prod.mk.inj e
    congr 1
    funext i
    have h : switch (S i) (b i) (x i) = switch (T i) (b i) (x i) := congrFun a i
    have g : reduce (S i) (b i) = reduce (T i) (b i) := congrFun c i
    have r := invert (S i) (b i) (x i)
    rwa [h,g,invert,eq_comm] at r

theorem probability_dist (hp : 0 ≤ p) (hu : p ≤ 1) :
    IsProbDist (probability m p) := by
  constructor
  · exact fun T => prod_nonneg fun i _ =>
      faultWeight_nonneg (fun _ => hp) (fun _ => hu) (T i)
  unfold probability
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun _ _ => sum_faultWeight _

theorem allowance_total (p : ℝ) :
    ∑ S : Field m, allowance m b p S = ∏ i, (1 - loss p (m i) (b i)) := by
  unfold allowance
  rw [← Fintype.prod_sum (fun (i : Fin k) (S : Finset (Row.Site (m i))) => cap S p (b i))]
  exact prod_congr rfl fun _ _ => cap_mass ..

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
