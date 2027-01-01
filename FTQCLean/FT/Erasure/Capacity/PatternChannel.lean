/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.ErasureFidelity

/-!
# Quantum channels with arbitrary flagged loss patterns

The random outcome can carry more information than the loss set.
Only the physical erasure flags are visible to the decoder. Distinct
outcomes yielding the same erasure pattern need no separate decoding.
-/

open Finset Matrix Capacity

namespace KrausFamily

variable {A B T : Type} [Fintype T] (K : T → KrausFamily A B)

/-- A random choice among channels with different Kraus index sets. -/
noncomputable def randomChoice (p : T → ℝ) : KrausFamily A B :=
  mixture (fun x : Σ i, (K i).Index => p x.1) (fun x => (K x.1).op x.2)

theorem randomChoice_isTP [DecidableEq A] [Fintype B] (hk : ∀ i, (K i).IsTP)
    {p : T → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (randomChoice K p).IsTP := by
  refine isTP_mixture_of_sum (fun x : Σ i, (K i).Index => hp x.1) ?_
  rw [Fintype.sum_sigma]
  simp only [← Finset.smul_sum]
  change ∑ i, (p i : ℂ) • (K i).effect = _
  simp_rw [fun i => isTP_iff_effect_eq_one.1 (hk i)]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]

theorem randomChoice_map [Fintype A] {p : T → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (randomChoice K p).map = ∑ i, (p i : ℂ) • (K i).map := by
  refine LinearMap.ext fun ρ => ?_
  rw [randomChoice, map_mixture (fun x : Σ i, (K i).Index => hp x.1), Fintype.sum_sigma]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_apply, smul_sum]

end KrausFamily

namespace PatternLoss

variable {ι Ω α k : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype α] [DecidableEq α]
  (loss : Ω → Finset ι)

/-- Choose the lost sites by an arbitrary law on a finite outcome space. -/
noncomputable def channel (w : Ω → ℝ) : KrausFamily (ι → α) (ι → Option α) :=
  KrausFamily.randomChoice (fun a => flaggedErasure (loss a)) w

theorem channel_isTP {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) :
    (channel (α := α) loss w).IsTP := by
  refine KrausFamily.randomChoice_isTP _ ?_ hw hm
  intro a
  refine KrausFamily.IsTP.comp ?_ (KrausFamily.isTP_traceOut _)
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
    conjTranspose_flagEmbed_mul_self]

theorem channel_map {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    (channel loss w).map = ∑ a, (w a : ℂ) • (flaggedErasure (α := α) (loss a)).map :=
  KrausFamily.randomChoice_map _ hw

variable [Fintype k] [DecidableEq k]

/-- Fidelity for arbitrary encoding and decoding channels. -/
noncomputable def fidelity (w : Ω → ℝ) (U : KrausFamily k (ι → α))
    (D : KrausFamily (ι → Option α) k) : ℝ :=
  entFidelity (D.map ∘ₗ (channel loss w).map ∘ₗ U.map)

theorem fidelity_eq {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (U : KrausFamily k (ι → α))
    (D : KrausFamily (ι → Option α) k) :
    fidelity loss w U D = ∑ a, w a *
      entFidelity (D.map ∘ₗ (flaggedErasure (loss a)).map ∘ₗ U.map) := by
  unfold fidelity
  rw [← entFidelity_sum_smul]
  congr 1
  refine LinearMap.ext fun ρ => ?_
  rw [channel_map loss hw]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]

/-- For stabilizer encoders, invisible logical classes bound fidelity
even when the erasure patterns are correlated. -/
theorem fidelity_le {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) {S : StabCode ι}
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity loss w (KrausFamily.single U.toMatrix) D ≤
      ∑ a, w a * ((2 : ℝ) ^ S.logicalCount (loss a))⁻¹ := by
  rw [fidelity_eq loss hw]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (S.entFidelity_flaggedErasure_le U (loss a) hD) (hw a)

end PatternLoss
