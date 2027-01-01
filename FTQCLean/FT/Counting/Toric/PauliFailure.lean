/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.SpacetimePeierls
import FTQCLean.Codes.Quantum.Toric.SpacetimePauliDecoding
import FTQCLean.FT.AlgorithmicFT.Propagation

/-!
# Failure probability for joint toric phenomenological recovery

The two binary supports are projections of the same random physical history. Their
distributions may be correlated, including when both arise from a single Y fault. The final
readout is perfect. The cluster count applies to labelled mechanisms of this memory experiment.
-/

open Finset Filter

namespace Toric.Spacetime.PauliRun

variable {L T : ℕ}

/-- Labelled faults seen by the star decoder and by the plaquette decoder in dual coordinates. -/
def sectorSupports (f : PauliRun L T) : Finset (Location L T) × Finset (Location L T) :=
  (F2.support (faultVector f.starHistory), F2.support (faultVector (dualHistory f.faceHistory)))

/-- Failure in either of the two sector fits on the actual detector record. -/
def jointFailure (starCut faceCut : Site L) (zW xW : Weights) (f : PauliRun L T) : Bool :=
  logicalFailure starCut zW.data zW.readout f.sectorSupports.1 ||
    logicalFailure faceCut.swap xW.data xW.readout f.sectorSupports.2

/-- Passing both winding tests is equivalent to the physical decoder correcting modulo phase. -/
theorem jointFailure_eq_false_iff (hL : 2 ≤ L) (starCut faceCut : Site L) (zW xW : Weights)
    (f : PauliRun L T) :
    jointFailure starCut faceCut zW xW f = false ↔
      ∃ c, decodeJoint zW xW f.detectors = some c ∧
        ∃ a : ZMod 4, GenPauli.scalar a * (c.finalError * f.finalError) ∈
          (toricCode L hL).toStabCode := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp
    ((decode_isSome_iff hL zW.data zW.readout _).mpr ⟨f.starHistory, rfl⟩)
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp
    ((decode_isSome_iff hL xW.data xW.readout _).mpr ⟨dualHistory f.faceHistory, rfl⟩)
  let c := assemble z (dualHistory x)
  have fit : decodeJoint zW xW f.detectors = some c := by
    change (do
      let s ← decode zW.data zW.readout (chainBoundary f.starHistory)
      let d ← decode xW.data xW.readout (chainBoundary (dualHistory f.faceHistory))
      pure (assemble s (dualHistory d))) = _
    simp [hz, hx, c]
  simp only [fit, Option.some.injEq, exists_eq_left']
  rw [corrects_iff hL starCut faceCut (decodeJoint_spec hL fit).1]
  simp only [jointFailure, logicalFailure, sectorSupports, ofSet_support, hz, Option.any_some,
    project_dualHistory, hx, Bool.or_eq_false_iff, bne_eq_false_iff_eq, finalError_z,
    starHistory_assemble, dualWinding, finalError_x, faceHistory_assemble, dualChain_dualChain, c]
  exact and_congr eq_comm eq_comm

open scoped Classical in
/-- Probability of a failed physical correction is at most the sum of the two sector failure
probabilities under their actual marginal laws. No independence across sectors is used. -/
theorem jointFailure_union_le {Ω : Type*} [Fintype Ω] (run : Ω → PauliRun L T)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (starCut faceCut : Site L) (zW xW : Weights) :
    ∑ ω with jointFailure starCut faceCut zW xW (run ω), w ω ≤
      (∑ S with logicalFailure starCut zW.data zW.readout S,
        ∑ ω with (run ω).sectorSupports.1 = S, w ω) +
      (∑ S with logicalFailure faceCut.swap xW.data xW.readout S,
        ∑ ω with (run ω).sectorSupports.2 = S, w ω) := by
  classical
  rw [sum_fiberwise_eq_sum_filter univ _ (fun ω => (run ω).sectorSupports.1) w,
    sum_fiberwise_eq_sum_filter univ _ (fun ω => (run ω).sectorSupports.2) w]
  simp only [mem_filter, mem_univ, true_and]
  simp_rw [sum_filter]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  unfold jointFailure
  split <;> split <;> split <;> simp_all

/-- The chosen integer costs admit a common upper bound on all normalized location moments. -/
def Weights.BoundsRate (W : Weights) (p : Location L T → ℝ) (u : ℝ) : Prop :=
  ∃ b : ℝ, 1 ≤ b ∧ ∀ i, p i ≤ 1 ∧ momentFactor b (edgeCost W.data W.readout i) (p i) ≤ u

/-- Horizontal and temporal rates matched to the decoder's integer odds costs give the
larger of their two geometric-mean factors as a valid uniform bound. -/
theorem Weights.boundsRate_of_odds (W : Weights) {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hb : 1 ≤ b) (oh : p * b ^ (2 * W.data) = 1 - p)
    (ov : q * b ^ (2 * W.readout) = 1 - q) :
    W.BoundsRate (L := L) (T := T) (Sum.elim (fun _ => p) (fun _ => q))
      (max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q)))) := by
  have rate_le_one {r : ℝ} {c : ℕ} (hr : 0 ≤ r) (h : r * b ^ (2 * c) = 1 - r) : r ≤ 1 :=
    sub_nonneg.mp (h ▸ mul_nonneg hr (pow_nonneg (by linarith) _))
  refine ⟨b, hb, ?_⟩
  rintro (i | i)
  · exact ⟨rate_le_one hp oh, (momentFactor_of_odds hp hb oh).le.trans (le_max_left _ _)⟩
  · exact ⟨rate_le_one hq ov, (momentFactor_of_odds hq hb ov).le.trans (le_max_right _ _)⟩

open scoped Classical in
/-- The distribution on binary fault sets obtained by reading one support of a physical run. -/
noncomputable def supportLaw {Ω : Type*} [Fintype Ω] (support : Ω → Finset (Location L T))
    (w : Ω → ℝ) (S : Finset (Location L T)) : ℝ := ∑ ω with support ω = S, w ω

/-- Finite-size Pauli recovery bound for one joint distribution. Different costs, marginal
rates and exponential decay factors may be chosen for the two sectors. -/
theorem prob_jointFailure_le {Ω : Type*} [Fintype Ω] (run : Ω → PauliRun L T)
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hL : 2 ≤ L) (starCut faceCut : Site L)
    (zW xW : Weights) {pZ pX : Location L T → ℝ} {uZ uX : ℝ}
    (zNoise : IsLocalStochastic (supportLaw (fun ω => (run ω).sectorSupports.1) w) pZ)
    (xNoise : IsLocalStochastic (supportLaw (fun ω => (run ω).sectorSupports.2) w) pX)
    (zRate : zW.BoundsRate pZ uZ) (xRate : xW.BoundsRate pX uX)
    (hz0 : 0 ≤ uZ) (hx0 : 0 ≤ uX)
    (hz : Real.exp 1 * 10 * uZ < 1) (hx : Real.exp 1 * 10 * uX < 1) :
    ∑ ω with jointFailure starCut faceCut zW xW (run ω), w ω ≤
      clusterTail L T uZ + clusterTail L T uX := by
  obtain ⟨bz, hbz, z⟩ := zRate
  obtain ⟨bx, hbx, x⟩ := xRate
  exact (jointFailure_union_le run w hw starCut faceCut zW xW).trans (add_le_add
    (prob_logicalFailure_le_clusterTail zNoise hL starCut _ _ hbz hz0
      (fun i => (z i).1) (fun i => (z i).2) hz)
    (prob_logicalFailure_le_clusterTail xNoise hL faceCut.swap _ _ hbx hx0
      (fun i => (x i).1) (fun i => (x i).2) hx))

private theorem tendsto_clusterTail {T : ℕ → ℕ} {a : ℕ} {A u : ℝ}
    (hT : ∀ n, (T n : ℝ) ≤ A * ((n + 2 : ℕ) : ℝ) ^ a)
    (hu : 0 ≤ u) (hr : Real.exp 1 * 10 * u < 1) :
    Tendsto (fun n => clusterTail (n + 2) (T n) u) atTop (nhds 0) := by
  apply AFT.tendsto_zero_of_poly_in_dist (Δ := 10) (A := 3 * A) (a := a + 2)
    (by decide) (by positivity) hr (fun _ => by positivity)
  · intro n
    calc
      _ ≤ 3 * (A * ((n + 2 : ℕ) : ℝ) ^ a) * ((n + 2 : ℕ) : ℝ) ^ 2 := by
        gcongr
        exact hT n
      _ = _ := by rw [pow_add]; ring
  · exact tendsto_add_atTop_nat 2

/-- With polynomially many noisy rounds in the torus side length, the probability that
the joint physical correction fails tends to zero. The sample space and the joint law may
vary with size, and both sector marginals must obey their local-stochastic bounds. -/
theorem prob_jointFailure_tendsto_zero {T : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (run : ∀ n, Ω n → PauliRun (n + 2) (T n)) {w : ∀ n, Ω n → ℝ}
    (hw : ∀ n ω, 0 ≤ w n ω) (starCut faceCut : ∀ n, Site (n + 2)) (zW xW : Weights)
    {pZ pX : ∀ n, Location (n + 2) (T n) → ℝ} {uZ uX A : ℝ} {a : ℕ}
    (zNoise : ∀ n, IsLocalStochastic (supportLaw (fun ω => (run n ω).sectorSupports.1) (w n))
      (pZ n))
    (xNoise : ∀ n, IsLocalStochastic (supportLaw (fun ω => (run n ω).sectorSupports.2) (w n))
      (pX n))
    (zRate : ∀ n, zW.BoundsRate (pZ n) uZ) (xRate : ∀ n, xW.BoundsRate (pX n) uX)
    (hz0 : 0 ≤ uZ) (hx0 : 0 ≤ uX)
    (hz : Real.exp 1 * 10 * uZ < 1) (hx : Real.exp 1 * 10 * uX < 1)
    (hT : ∀ n, (T n : ℝ) ≤ A * ((n + 2 : ℕ) : ℝ) ^ a) :
    Tendsto (fun n => ∑ ω with jointFailure (starCut n) (faceCut n) zW xW (run n ω), w n ω)
      atTop (nhds 0) := by
  apply squeeze_zero (fun n => sum_nonneg fun ω _ => hw n ω)
    (fun n => prob_jointFailure_le (run n) (hw n) (by omega) (starCut n) (faceCut n) zW xW
      (zNoise n) (xNoise n) (zRate n) (xRate n) hz0 hx0 hz hx)
  simpa only [add_zero] using (tendsto_clusterTail hT hz0 hz).add (tendsto_clusterTail hT hx0 hx)

end Toric.Spacetime.PauliRun
