/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Diamond.DecoderDiamond
import FTQCLean.Quantum.Channel.Recovery.Correction

/-!
# Randomized encoding and decoding branches

Mixtures may use unrelated Kraus indices. In particular the
decoder can mix deterministic recovery operations, and each
fault set can carry an arbitrary trace-preserving noise channel.
-/

open Matrix Finset Capacity IndependentNoise
open scoped ComplexOrder MatrixOrder

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] {p : I → ℝ}

namespace KrausFamily

/-- Mix quantum operations, hiding the branch index. -/
noncomputable def weightedSum (p : I → ℝ) (K : I → KrausFamily A B) : KrausFamily A B :=
  mixture (fun j : Σ i, (K i).Index => p j.1) (fun j => (K j.1).op j.2)

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem map_weightedSum (hp : ∀ i, 0 ≤ p i) (K : I → KrausFamily A B) :
    (weightedSum p K).map = ∑ i, (p i : ℂ) • (K i).map := by
  apply LinearMap.ext
  intro X
  rw [weightedSum, map_mixture (fun j : Σ i, (K i).Index => hp j.1),
    Fintype.sum_sigma, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by
    rw [LinearMap.smul_apply, KrausFamily.map_apply, Finset.smul_sum]

omit [DecidableEq B] [Fintype A] in
theorem isTP_weightedSum [Finite A] (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {K : I → KrausFamily A B} (hk : ∀ i, (K i).IsTP) :
    (weightedSum p K).IsTP := by
  let := Fintype.ofFinite A
  rw [isTP_iff_forall_trace_map, map_weightedSum hp]
  intro X
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, trace_sum, trace_smul,
    trace_map (hk _), ← Finset.sum_smul, ← Complex.ofReal_sum, ht, Complex.ofReal_one, one_smul]

omit [DecidableEq A] [DecidableEq B] in
theorem map_comp_weightedSum (hp : ∀ i, 0 ≤ p i)
    (D : KrausFamily A B) (K : I → KrausFamily B A) :
    (D.comp (weightedSum p K)).map = ∑ i, (p i : ℂ) • (D.comp (K i)).map := by
  apply LinearMap.ext
  intro X
  simp only [map_comp, map_weightedSum hp, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]

omit [DecidableEq A] [DecidableEq B] in
theorem map_weightedSum_comp (hp : ∀ i, 0 ≤ p i)
    (D : I → KrausFamily A B) (K : KrausFamily B A) :
    ((weightedSum p D).comp K).map = ∑ i, (p i : ℂ) • ((D i).comp K).map := by
  apply LinearMap.ext
  intro X
  simp only [map_comp, map_weightedSum hp, LinearMap.sum_apply, LinearMap.smul_apply]

omit [DecidableEq A] [DecidableEq B] in
theorem map_comp_mixture (hp : ∀ i, 0 ≤ p i) (D : KrausFamily A B) (U : I → Matrix A B ℂ) :
    (D.comp (mixture p U)).map =
      ∑ i, (p i : ℂ) • (D.comp (KrausFamily.single (U i))).map := by
  apply LinearMap.ext
  intro X
  simp only [map_comp, map_mixture hp, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, KrausFamily.map_single]

omit [DecidableEq A] in
theorem entFidelity_comp_mixture (hp : ∀ i, 0 ≤ p i) (D : KrausFamily A B)
    (U : I → Matrix A B ℂ) :
    entFidelity (D.comp (mixture p U)).map = ∑ i, p i * D.score (U i) := by
  rw [map_comp_mixture hp, entFidelity_sum_smul]
  rfl

end KrausFamily

open KrausFamily

variable {V : Matrix A B ℂ} {D : KrausFamily A B} {𝓔 : Set (Matrix A A ℂ)}

/-- Faults within a branch may be coherent. Only branches outside
the protected set contribute to the diamond-distance bound. -/
theorem IsQECCWith.half_diamondNorm_le (hd : IsQECCWith V D 𝓔) (hv : Vᴴ * V = 1)
    (G : I → Prop) [DecidablePred G]
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {K : I → KrausFamily A A} (hk : ∀ i, (K i).IsTP)
    (hg : ∀ i, G i → ∀ j, (K i).op j ∈ Submodule.span ℂ 𝓔) :
    diamondNorm (LinearMap.id -
      (D.comp (weightedSum p fun i => (K i).comp (KrausFamily.single V))).map) / 2 ≤
      ∑ i with ¬ G i, p i := by
  rw [map_comp_weightedSum hp, sum_filter]
  apply (half_diamondNorm_average_le hp ht _).trans
  refine sum_le_sum fun i _ => ?_
  by_cases hi : G i
  · have he : (D.comp ((K i).comp (KrausFamily.single V))).map = LinearMap.id := by
      apply LinearMap.ext
      intro X
      rw [map_comp, map_comp, KrausFamily.map_single, hd.map_map_eq hv (hk i) (hg i hi)]
      rfl
    simp [hi, he]
  · have hV : (KrausFamily.single V).IsTP :=
      isTP_iff_effect_eq_one.mpr ((effect_single _).trans hv)
    rw [ite_eq_left hi]
    exact mul_le_of_le_one_right (hp i)
      (half_diamondNorm_sub_le_one (hd.isTP.comp ((hk i).comp hV)))
