/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Read
import FTQCLean.FT.Surface.Rolling.Lookahead.Cylinders

/-!
# Independent noise on the destructive measurement

Every data readout now flips independently at the same p as
the preparation. Use the circuit's minimum-weight decoder and
the existing cluster bound on its witness.
-/

open Finset Matrix SurfaceComputation
open ComposableFT (clusterBound)
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {p : ℝ}

noncomputable def risk (m : ℕ) (p : ℝ) :=
  clusterBound (Fintype.card (SurfaceQubit m)) 6 (m + 1) p

def Pass {m : ℕ} (L : Finset (SurfaceQubit m)) : Prop :=
  ¬ Readout.Fails (F2.indicator L)

noncomputable def reliability (m : ℕ) (p : ℝ) :=
  Odds.chance p (fun L : Finset (SurfaceQubit m) => Pass L)

theorem budget (m : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) :
    1 - risk m p ≤ reliability m p := by
  classical
  let I := SurfaceQubit m
  let path : Finset I → Finset I := id
  let μ : Finset I → ℝ := weight p
  let bad (L : Finset I) := Readout.Fails (F2.indicator L)
  have cert : Witnessed path (fun _ => p) (univ.map (Function.Embedding.refl I)) bad
      (risk m p) := by
    exact witnessed_readStep (path := path) (readProblem m).minWeightDecoder
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving (Target.ket m .zero)
      (Target.mem m .zero) (Function.Embedding.refl I) hp hr id (by
        intro L x hx
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
        exact ha) 0 0
  have h : fiberWeight path μ = μ := by
    funext L
    simp [fiberWeight, path, sum_filter]
  have noisy : IsLocalStochastic (fiberWeight path μ) (fun _ => p) := by
    rw [h]
    exact isLocalStochastic_faultWeight (fun _ => hp) (fun _ => hu)
  have e := Witnessed.prob_le
    (fun L => faultWeight_nonneg (fun _ => hp) (fun _ => hu) L) noisy cert
  have t : ∑ L, μ L = 1 := sum_faultWeight _
  have q : (∑ L with bad L, μ L) + reliability m p = 1 := by
    refine Eq.trans (congrArg ((∑ L with bad L, μ L) + ·) ?_)
      ((sum_filter_add_sum_filter_not univ bad μ).trans t)
    unfold reliability Odds.chance
    exact sum_congr (by ext L; rw [mem_filter, mem_filter]; rfl) (fun _ _ => rfl)
  exact sub_le_iff_le_add'.mpr (q.ge.trans (add_le_add_left e _))

theorem reliable (m : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) : 0 ≤ reliability m p :=
  sum_nonneg fun L _ => faultWeight_nonneg (fun _ => hp) (fun _ => hu) L

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read
