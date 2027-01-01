/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Transfer
import FTQCLean.FT.Surface.Rolling.Lookahead.Uniform

/-!
# An online bound on precisely this same physical draw

The failure certificate sees only the joint fault support,
so summing it does not condition on quantum outcomes. Its
weight depends on the patch distance alone.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint

open SurfaceComputation.Window FrameDem

open SurfaceUniversal ToggleLaw

variable {m : ℕ} {p : ℝ} (b : ℕ)

noncomputable def threshold := Initialization.rate (Charges.sideRate Row.rate)

theorem threshold_pos : 0 < threshold := by
  have h := Row.rate_pos
  exact Initialization.rate_pos (by unfold Charges.sideRate; positivity)

theorem below : threshold ≤ Row.rate := by
  have a := Row.rate_pos.le
  have u : Row.rate ≤ 1 := (Row.small a le_rfl).1.trans (by norm_num)
  have h := Charges.side_le a u
  exact (Initialization.rate_le (sq_nonneg _) (h.trans u)).trans h

def Bad (T : Finset (Scene m)) := Readout.Fails (combined (noisy b T) (mask T))

theorem read_charge {Ω : Type} (path : Ω → Finset (Scene m)) (v : Ω → PatchWord m)
    (hp : 0 ≤ p) (charge : Charges path (fun _ => p) univ (fun ω => F2.support (v ω)) Row.rate) :
    Witnessed path (fun _ => p) univ (fun ω => Readout.Fails (v ω)) (Read.risk m Row.rate) := by
  let loc (ω : Ω) := F2.support (v ω)
  have hr := (Row.small Row.rate_pos.le le_rfl).2
  refine charge.transfer (fun _ => hp) (S := univ.map (Function.Embedding.refl _)) ?_
  have a := witnessed_readStep (path := loc) (readProblem m).minWeightDecoder
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving (Target.ket m .zero)
    (Target.mem m .zero) (Function.Embedding.refl _) Row.rate_pos.le hr loc (by
      intro T x hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact hv) 0 0
  change Witnessed loc _ _ (fun T => Readout.Fails (F2.indicator (loc T))) _ at a
  simp only [loc, F2.indicator_support] at a
  exact a

theorem witnessed (hp : 0 ≤ p) (h : p ≤ threshold) :
    Witnessed id (fun _ => p) univ (Bad (m := m) b) (Read.risk m Row.rate) := by
  have u : Row.rate ≤ 1 := (Row.small Row.rate_pos.le le_rfl).1.trans (by norm_num)
  have t := Row.rate_pos.le
  refine read_charge id (fun T : Finset (Scene m) => combined (noisy b T) (mask T)) hp ?_
  refine paired id (fun T => (square m).onlineError false (noisy b T)) mask ?_ hp t u h ?_
  · intro T q hq
    by_contra a
    exact F2.mem_support.mp hq (ite_eq_right a)
  exact (square m).onlineCharge false _ (fun _ => Wiring.label (square m)
    (Row.plan m b (Row.stages m b))) (fun _ => hp) (fun _ => h)
    (sq_nonneg _) ((Charges.side_le t u).trans u)

theorem tail (hp : 0 ≤ p) (h : p ≤ threshold) :
    Odds.chance p (Bad (m := m) b) ≤ Read.risk m Row.rate := by
  classical
  have u : p ≤ 1 := (Row.small hp (h.trans below)).1.trans (by norm_num)
  have g : fiberWeight (id : Finset (Scene m) → _) (weight p) = weight p := by
    funext L
    simp [fiberWeight, sum_filter]
  have noise : IsLocalStochastic (fiberWeight (id : Finset (Scene m) → _) (weight p))
      (fun _ => p) := by
    rw [g]
    exact isLocalStochastic_faultWeight (fun _ => hp) (fun _ => u)
  exact Witnessed.prob_le (fun T => faultWeight_nonneg (fun _ => hp) (fun _ => u) T)
    noise (witnessed b hp h)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint
